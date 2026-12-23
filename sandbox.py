"""Run a command with limited access to files and to the network, and end it with everything it started.

Two things in the benchmark run code that is not trusted.  A solution is Lean
source, and compiling Lean runs what the source holds.  A prover is someone's
agent: the benchmark requires it to work without network access and without the
reference proofs, which lie on the same disk.

macOS has `sandbox-exec`.  Linux needs `bwrap` (bubblewrap) and user namespaces.
"""

import ctypes
import functools
import os
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import threading
import time
import uuid
from pathlib import Path

# What a command may do under a directory.  The rule of the deepest directory that
# holds a path decides, so a directory can be opened inside a hidden one.  What has no
# rule is hidden.
HIDDEN, READ, WRITE = "hidden", "read", "write"
# What every program needs of the system, and what is installed for all users.  A command
# may read it.  No user's own work belongs there.
SYSTEM = (
    "/System", "/Library", "/Applications", "/usr", "/bin", "/sbin", "/opt", "/nix", "/etc",
    "/var/db", "/var/run", "/var/select",
    # In the directory _CS_DARWIN_USER_TEMP_DIR.  There `git` and `python3` of the system look
    # up where they are installed, and complain at each start if they cannot.
    f"{os.confstr(65537)}xcrun_db",
) if sys.platform == "darwin" else (
    "/usr", "/bin", "/sbin", "/lib", "/lib32", "/lib64", "/libx32", "/opt", "/nix", "/etc",
    # Often a link to a file elsewhere.
    "/etc/resolv.conf", "/run/current-system",
)
# `git`, which Lake calls, gives up on settings that it finds and may not read.
ENVIRONMENT = {"GIT_CONFIG_GLOBAL": os.devnull}
# How macOS does something for another program: it starts one, which then runs outside the
# sandbox of whoever asked, or it writes the settings of an application.
SERVED = ("lsopen", "appleevent-send", "job-creation", "user-preference-write")
# What the user of macOS has copied, which a program could read there or replace.
CLIPBOARD = "com.apple.pasteboard.1"
# How often a sandbox that does not start is tried.
STARTS = 3
# The seconds spent on ending what a command left running.
ENDING = 10
# Where macOS answers a program that asks for the address of a host.
NAMES = Path("/private/var/run/mDNSResponder")
# The commands that run now, {process: the mark of its sandbox}, and whether they are to end.
RUNNING, STARTING, STOPPING = {}, threading.Lock(), threading.Event()


class Stopped(BaseException):
    """This script is being stopped, and that is why a command ended or did not start."""


class NotStarted(OSError):
    """The sandbox did not start the command, so nothing can be said of the command."""


def tool():
    """The sandbox tool of this system, or None."""
    if sys.platform == "darwin":
        return shutil.which("sandbox-exec")
    return shutil.which("bwrap")


def rules(access):
    """[(path, what is allowed there)], a directory before what it holds.

    Paths are resolved, because the sandbox sees through symbolic links.  A rule
    for a path that does not exist is dropped: there is nothing to open or to hide.
    So is one that says what the directory above it says already.
    """
    resolved = {}
    for path, allowed in {**dict.fromkeys(SYSTEM, READ), **access}.items():
        real = Path(os.path.realpath(path))
        if real.exists():
            resolved[real] = allowed
    ordered = []
    for rule in sorted(resolved.items(), key=lambda rule: (len(rule[0].parts), str(rule[0]))):
        if decided(rule[0], ordered) != rule[1]:
            ordered.append(rule)
    return ordered


def links(access, ordered):
    """{symbolic link: where it points}, for the hidden ones on the way to what `access` opens."""
    found = {}
    waiting = [os.path.abspath(path) for path in (*SYSTEM, *access) if os.path.exists(path)]
    while waiting:
        path = Path(waiting.pop())
        for name in (*reversed(path.parents), path):
            if name.is_symlink():
                found[name] = os.readlink(name)
                waiting.append(os.path.normpath(name.parent / found[name] / path.relative_to(name)))
                break
    return {name: to for name, to in sorted(found.items()) if decided(name, ordered) == HIDDEN}


def allowed(path, access):
    """What `access` allows at a path."""
    return decided(Path(os.path.realpath(path)), rules(access))


def decided(real, ordered):
    """What these `rules` allow at a path that is resolved.

    To resolve them takes a while where there are many checkouts, so it is done once for
    all the paths of a command.
    """
    holding, found = {real, *real.parents}, HIDDEN
    for directory, what in ordered:
        if directory in holding:
            found = what
    return found


def services():
    """The sockets in the file system that programs of this machine listen on now.

    A service may start programs for whoever reaches its socket, as Docker, systemd and
    tmux do, and they would run outside the sandbox.
    """
    if sys.platform == "darwin":
        listed = subprocess.run(
            ["/usr/sbin/netstat", "-an", "-f", "unix"], check=False, text=True, capture_output=True
        ).stdout.splitlines()
        named = [line[line.index(" /") + 1:] for line in listed if " /" in line]
    else:
        table = Path("/proc/net/unix")
        listed = table.read_text(errors="replace").splitlines()[1:] if table.exists() else []
        named = [line.split(None, 7)[7] for line in listed if " /" in line]
    found = set()
    for name in named:
        real = Path(os.path.realpath(name))
        try:
            if stat.S_ISSOCK(real.stat().st_mode) and os.access(real, os.W_OK):
                found.add(real)
        except OSError:
            pass
    return sorted(found - {NAMES})


def terminals():
    """The terminals of macOS that are open now.  What is written to one is shown there or typed there."""
    return sorted(Path("/dev").glob("ttys[0-9][0-9][0-9]"))


def quote(path):
    return '"{}"'.format(str(path).replace("\\", "\\\\").replace('"', '\\"'))


def profile(access, network, mark=None):
    """A `sandbox-exec` profile.  A later rule overrides an earlier one.

    `mark` is a name that this sandbox alone refuses to look up, by which `marked`
    knows the processes in it.
    """
    lines = ["(version 1)", "(allow default)", *(f"(deny {how})" for how in SERVED)]
    # It may end what it started and nothing else.
    lines += ["(deny signal)", "(allow signal (target same-sandbox))"]
    lines += [f"(deny mach-lookup (global-name {quote(name)}))" for name in (CLIPBOARD, mark) if name]
    ordered = rules(access)
    linked = links(access, ordered)
    # Without network nothing is reached, and with it no service of this machine, also none
    # that starts later.
    lines.append("(deny network-outbound (remote unix-socket))" if network else "(deny network*)")
    # A socket that has a path is no network.
    for path, what in ordered:
        if what == WRITE:
            lines.append(f"(allow network* (subpath {quote(path)}))")
            lines.append(f"(allow network-outbound (remote unix-socket (subpath {quote(path)})))")
    if network:
        lines.append(f"(allow network-outbound (literal {quote(NAMES)}))")
    listening = services()
    lines += [f"(deny network-outbound (literal {quote(path)}))" for path in listening]
    lines += ['(deny file-read* file-write* (subpath "/"))', '(allow file-read* file-write* (subpath "/dev"))']
    lines += [f"(deny file-read* file-write* (literal {quote(path)}))" for path in terminals()]
    # No program starts without the names in the topmost directory.
    lines += [f"(allow file-read* (literal {quote(path)}))" for path in (Path("/"), *linked)]
    for path, what in ordered:
        under = f"(subpath {quote(path)})"
        if what == HIDDEN:
            lines.append(f"(deny file-read* file-write* {under})")
        elif what == READ:
            lines.append(f"(allow file-read* {under})")
            lines.append(f"(deny file-write* {under})")
        else:
            lines.append(f"(allow file-read* file-write* {under})")
    # These rules go by the path.  So what has one keeps its name, and so do the directories
    # above it, where the command could give them another.
    held = {
        name for path in (*listening, *(path for path, what in ordered if what != WRITE))
        for name in (path, *path.parents) if decided(name, ordered) == WRITE
    }
    lines += [f"(deny file-write-unlink (literal {quote(path)}))" for path in sorted(held)]
    # A path is resolved through the directories above it.  Those that are hidden say
    # that they exist and nothing of what they hold.
    above = sorted(
        {parent for path in (*linked, *(path for path, what in ordered if what != HIDDEN))
         for parent in path.parents if decided(parent, ordered) == HIDDEN}
    )
    if above:
        literals = " ".join(f"(literal {quote(path)})" for path in above)
        lines.append(f"(allow file-read-metadata {literals})")
    return "\n".join(lines)


def wrap(command, access, *, network=False, mark=None, status=None):
    """The command that runs `command` with this access: {path: HIDDEN, READ or WRITE}.

    Whatever has no rule is hidden, except for what SYSTEM names, which can be read.  The
    services of this machine are out of reach, those of the network too unless `network`
    is given.  On Linux `bwrap` reports to the file descriptor `status`.
    """
    found = tool()
    if not found:
        raise RuntimeError(
            "no sandbox on this system: macOS needs sandbox-exec, Linux needs bwrap"
        )
    if sys.platform == "darwin":
        return [found, "-p", profile(access, network, mark), *map(str, command)]
    # What the services of this user's session put there is hidden, whenever they do.
    session = os.environ.get("XDG_RUNTIME_DIR") or f"/run/user/{os.getuid()}"
    access = {session: HIDDEN, **access}
    bind = {READ: "--ro-bind", WRITE: "--bind"}
    args = [found, "--die-with-parent"]
    if status is not None:
        args += ["--json-status-fd", str(status)]
    ordered = rules(access)
    root = Path("/")
    # `bwrap` begins with an empty directory, so what has no rule is not there.
    if decided(root, ordered) != HIDDEN:
        args += [bind[decided(root, ordered)], "/", "/"]
    args += ["--dev", "/dev"]
    for path, what in ordered:
        if what == HIDDEN:
            args += ["--tmpfs", str(path)]
        elif path != root:
            args += [bind[what], str(path), str(path)]
    for name, to in links(access, ordered).items():
        args += ["--symlink", to, str(name)]
    for path in services():
        # A network namespace does not cover a socket that has a path.
        if decided(path, ordered) != HIDDEN:
            args += ["--ro-bind", "/dev/null", str(path)]
    # `/proc` can be mounted without privileges only in a process namespace of its own.
    # The namespace also ends every process in it when the command is over.
    # Neither does it share memory with a program outside.
    args += ["--unshare-pid", "--unshare-ipc", "--proc", "/proc"]
    if not network:
        args.append("--unshare-net")
    if decided(root, ordered) == HIDDEN:
        # Last, because the directories above what is opened are made in it.
        args += ["--remount-ro", "/"]
    return [*args, "--", *map(str, command)]


# Reads a file it may not read, writes where it may not and writes where it may.
PROBE = 'cat "$1/secret" && exit 3; echo x > "$1/open/kept/w" && exit 4; echo x > "$1/open/w" || exit 5'


def works():
    """Whether the sandbox of this system runs a command and holds it to its rules."""
    return fault() is None


@functools.cache
def fault():
    """Why the sandbox of this system cannot be used, or None if it can.

    The probe has the rules that the judge and run.py use: directories opened inside one
    that has no rule and is hidden.
    """
    if not tool():
        return "macOS needs sandbox-exec, Linux needs bwrap, and it is not installed"
    advice = "" if sys.platform == "darwin" else (
        ". This Linux may keep user namespaces from bwrap: see “Linux” in README.md"
    )
    broken = lambda why: f"{Path(tool()).name} does not hold a command to its rules here: {why}{advice}"
    with tempfile.TemporaryDirectory(prefix="qintegrability-sandbox-") as directory:
        base = Path(os.path.realpath(directory))
        (base / "open/kept").mkdir(parents=True)
        (base / "secret").write_text("secret")
        access = {base / "open": WRITE, base / "open/kept": READ}
        with (base / "log").open("w+") as log:
            try:
                status = run(
                    ["sh", "-c", PROBE, "sh", base], access, timeout=60,
                    cwd=base / "open", stdout=log, stderr=log,
                )
            except OSError as fault:
                status = fault
            log.seek(0)
            said = log.read().strip().splitlines()
        if status != 0 or not (base / "open/w").exists():
            return broken(said[-1] if said else f"the probe ended with {status}")
    return None


def marked(mark):
    """The processes of this user in the macOS sandbox with this mark, however they detached.

    A process cannot leave its sandbox, and what it starts is in the same one.  Another
    process looks up any name, or, in a sandbox of its own, neither of the two.
    """
    check = getattr(ctypes.CDLL(None), "sandbox_check", None)
    if check is None:
        return []
    check.argtypes, check.restype = [ctypes.c_int, ctypes.c_char_p, ctypes.c_int], ctypes.c_int
    by_global_name = 2
    refuses = lambda pid, name: check(
        pid, b"mach-lookup", by_global_name, ctypes.c_char_p(name.encode())
    ) == 1
    listed = subprocess.run(
        ["ps", "-axo", "pid=,uid="], check=False, text=True, capture_output=True
    ).stdout.split()
    mine = [int(pid) for pid, uid in zip(listed[::2], listed[1::2]) if int(uid) == os.getuid()]
    return [pid for pid in mine if refuses(pid, mark) and not refuses(pid, f"{mark}.not")]


def end(mark):
    """End what a command left running in a session of its own.

    Only macOS needs this.  On Linux the process namespace ends with the command.
    """
    if sys.platform != "darwin":
        return
    until = time.monotonic() + ENDING
    while (left := marked(mark)) and time.monotonic() < until:
        for pid in left:
            try:
                os.kill(pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass
        time.sleep(0.02)


def kill(process):
    """End the process group of a command that has not been waited for."""
    if process.returncode is None:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            # Nothing of it is left, or only processes that have already ended.
            pass


def stop():
    """End every command that `run` started, and start none any more: `run` raises `Stopped`."""
    with STARTING:
        STOPPING.set()
        for process in RUNNING:
            kill(process)


def end_with_this_script():
    """Have Ctrl-C, `kill` and a closed terminal end the commands of this script with it.

    They run in sessions of their own, so no signal of a terminal reaches them.  The
    first signal ends this script by SystemExit, on whose way they are ended.  Another
    one does not wait for that.
    """
    seen = []

    def leave(number, _):
        if seen:
            for process, mark in list(RUNNING.items()):
                kill(process)
                end(mark)
            os._exit(128 + number)
        seen.append(number)
        raise SystemExit(128 + number)

    for number in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        # One that is ignored, as under `nohup`, stays so.
        if signal.getsignal(number) != signal.SIG_IGN:
            signal.signal(number, leave)


def run(command, access=None, *, network=False, timeout=None, **options):
    """Run a command to its end or to its time limit, and end whatever it left running.

    With `access` it runs in the sandbox, as `wrap` says.  Without, a process that left
    its process group is not found and goes on.

    Returns its exit status, or None if its time was over.  Output goes to the files
    in `options`: a pipe would stay open as long as anything the command left behind.
    Raises `Stopped` once `stop` was called, and `NotStarted` if the sandbox failed.
    """
    if access is None or sys.platform == "darwin":
        return once(command, access, network, timeout, options)
    for _ in range(STARTS):
        # `bwrap` does not start if a socket that it is to cover has just gone.
        with tempfile.TemporaryFile() as told:
            status = once(command, access, network, timeout, options, told.fileno())
            told.seek(0)
            # It reports the status of a command that it started, and nobody else can.
            if status is None or status < 0 or b'"exit-code"' in told.read():
                return status
    raise NotStarted(f"bwrap started no command, {STARTS} times")


def once(command, access, network, timeout, options, report=None):
    """Run a command one time, as `run` says.  `bwrap` reports to the file descriptor `report`."""
    mark = f"qintegrability.{uuid.uuid4().hex}"
    if access is not None:
        command = wrap(command, access, network=network, mark=mark, status=report)
        options = {**options, "env": {**(options.get("env") or os.environ), **ENVIRONMENT}}
    if report is not None:
        options = {**options, "pass_fds": [report]}
    with STARTING:
        if STOPPING.is_set():
            raise Stopped
        process = subprocess.Popen(
            [str(arg) for arg in command], stdin=subprocess.DEVNULL, start_new_session=True, **options
        )
        RUNNING[process] = mark
    try:
        status = process.wait(timeout=timeout)
    except subprocess.TimeoutExpired:
        status = None
    finally:
        # The group outlives its leader if the leader left something behind.
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass
        process.wait()
        if access is not None:
            end(mark)
        del RUNNING[process]
    if STOPPING.is_set():
        raise Stopped
    return status
