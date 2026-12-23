import Lean

/-!
Which declarations of Lean4QIntegrability a statement is made of, and where they are written.

    lake env lean --run Statements.lean < statements

Each line of the input is a module and the constant in it that states a proposition.
The output is a JSON object. `declarations` has one entry `[module, first line, last line]`
for each declaration of the package that these modules import. `uses` has one list for each
line of the input: the places in `declarations` of what the statement is made of, itself
included. sources.py cuts the files of a problem by it.
-/

open Lean

/-- The module of a constant of this package. -/
def moduleOf (env : Environment) (n : Name) : Option Name := do
  let some i := env.getModuleIdxFor? n | none
  let m := env.header.moduleNames[i.toNat]!
  guard ((`Lean4QIntegrability).isPrefixOf m)
  return m

/-- The constants that must be there for this one to be. The proof of a lemma that a
definition calls is among them, because the definition does not compile without it. -/
def parts : ConstantInfo → Array Name
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors
  | .ctorInfo v => v.type.getUsedConstants.push v.induct
  | .recInfo v => v.type.getUsedConstants.push v.getMajorInduct
  | c => c.type.getUsedConstants ++
      ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]

partial def reach (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n || (moduleOf env n).isNone then reach env rest seen
    else match env.find? n with
      | none => reach env rest seen
      | some c => reach env ((parts c).toList ++ rest) (seen.insert n)

/-- Where a constant is written. What Lean makes by itself, such as `T.rec` or a proof
inside a definition, is written where the declaration that it belongs to is. -/
partial def written (env : Environment) (n : Name) : Option (Name × Nat × Nat) :=
  let rec up : Name → Option (Name × Nat × Nat)
    | .anonymous => none
    | n@(.str p _) | n@(.num p _) =>
      match declRangeExt.find? (level := .server) env n, moduleOf env n with
      | some r, some m => some (m, r.range.pos.line, r.range.endPos.line)
      | _, _ => up p
  -- Such a proof is private, also where its declaration is not.
  up n <|> (privateToUserName? n).bind up

def main : IO Unit := do
  let mut asked : Array (Name × Name) := #[]
  for line in (← (← IO.getStdin).readToEnd).splitOn "\n" do
    match line.splitOn " " with
    | [module, statement] => asked := asked.push (module.toName, statement.toName)
    | _ => pure ()
  initSearchPath (← findSysroot)
  let modules := asked.foldl (fun found (m, _) => if found.contains m then found else found.push m) #[]
  let env ← importModules (modules.map fun m => { module := m }) {}
  let mut place : Std.HashMap (Name × Nat × Nat) Nat := {}
  for (n, _) in env.constants.map₁.toList do
    if (moduleOf env n).isSome then
      if let some at_ := written env n then
        unless place.contains at_ do place := place.insert at_ place.size
  let mut uses : Array Json := #[]
  for (_, statement) in asked do
    unless env.contains statement do
      throw <| IO.userError s!"there is no {statement}"
    let mut used : Std.HashSet Nat := {}
    for n in reach env [statement] {} do
      match (written env n).bind (place[·]?) with
      | some i => used := used.insert i
      -- To leave something out unnoticed would break the problem later.
      | none => throw <| IO.userError s!"{statement} uses {n}, which is written nowhere"
    uses := uses.push <| toJson used.toArray
  let mut declarations : Array Json := Array.replicate place.size .null
  for ((m, first, last), i) in place do
    declarations := declarations.set! i <| .arr #[toJson m, first, last]
  IO.println (Json.mkObj [("declarations", .arr declarations), ("uses", .arr uses)]).compress
