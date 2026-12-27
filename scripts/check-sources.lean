/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6 (Anthropic)
-/
import Lean

/-!
# Checks of the Lean sources against the compiled declarations

The blueprint shows a declaration by its source text, so a hypothesis that comes from a `variable`
is missing beside the statement. After a build of `RokickiConstant`, `RokickiConstantPNT`,
`Comparator` and `PrimeSeriesSolution`, run

    lake env lean --run scripts/check-sources.lean

It checks that

* every binder in the type of a declaration of the project, and of the vendored `WeakPNT_AP` that
  the blueprint links, is written in the signature of that declaration;
* the libraries declare names in the namespaces `RokickiConstant`, `Real` and `Function` only;
* every Lean file of the project starts with the same header, a licence line and an authors line,
  and the files of the libraries and of `Comparator` have a module docstring after their imports;
* `README.md` names every script and every file of the two libraries, and `blueprint/README.md`
  names every module of the blueprint that is not a chapter.
-/

open Lean Meta

/-- Whether `c` can be a part of an identifier. -/
def isWordChar (c : Char) : Bool := isIdRest c || c == '.'

/-- The identifiers and numerals of `s`, in order. -/
def words (s : String) : List String :=
  s.split (fun c : Char ↦ !isWordChar c) |>.toStringList.filter (· ≠ "")

/-- The signature at the start of `s`, the source after the name of a declaration: the binders
before the colon and the type after it, up to the body. -/
def splitSignature (s : String) : String × String := Id.run do
  let mut binders := ""
  let mut type := ""
  let mut depth : Int := 0
  let mut inType := false
  let mut rest := s.toList
  while !rest.isEmpty do
    let c := rest.headD ' '
    let next := (rest.drop 1).headD ' '
    if depth == 0 && c == ':' then
      if next == '=' then break
      if !inType then
        inType := true
        rest := rest.drop 1
        continue
    if "([{⦃".contains c then depth := depth + 1
    if ")]}⦄".contains c then depth := depth - 1
    if inType then type := type.push c else binders := binders.push c
    rest := rest.drop 1
  return (binders, type)

/-- The contents of the outermost brackets of `s`. -/
def groups (s : String) : List String := Id.run do
  let mut found := []
  let mut group := ""
  let mut depth := 0
  for c in s.toList do
    if ")]}⦄".contains c then
      depth := depth - 1
      if depth == 0 then
        found := group :: found
        group := ""
    if depth > 0 then group := group.push c
    if "([{⦃".contains c then depth := depth + 1
  return found.reverse

/-- The names bound in the quantifiers `∀ …,` of `type`. -/
def quantified (type : String) : List String :=
  (type.splitOn "∀").drop 1 |>.flatMap fun s ↦ words ((s.splitOn ",").headD "")

/-- The binders of `type` that the signature `source` does not show. -/
def hiddenBinders (type : Expr) (source : String) : MetaM (Array Name) := do
  let (binders, result) := splitSignature source
  -- a name counts only where it is bound: before the colon of its group, or after `∀`
  let bound := (groups binders).flatMap (fun g ↦ words ((g.splitOn ":").headD "")) ++ quantified result
  let shown := words source
  forallTelescope type fun xs _ ↦ do
    let mut hidden := #[]
    for x in xs do
      let decl ← x.fvarId!.getDecl
      if decl.userName.hasMacroScopes || decl.userName.isInaccessibleUserName then
        -- an anonymous instance is shown by its class, an anonymous hypothesis by its arrow
        if decl.binderInfo.isInstImplicit then
          if let some cls := decl.type.getAppFn.constName? then
            unless shown.contains cls.getString! do hidden := hidden.push cls
      else unless bound.contains decl.userName.toString do
        hidden := hidden.push decl.userName
    return hidden

/-- The source folder of the module `m`, if it is a module of the project. -/
def sourceFolder? (m : Name) : Option System.FilePath :=
  if m.getRoot ∈ [`RokickiConstant, `RokickiConstantPNT, `Comparator] then some "."
  else if m == `PrimeNumberTheoremAnd.Wiener then some "vendor"
  else none

/-- What is wrong with the declaration `c` of the module `m`. -/
def declarationProblems (m c : Name) : MetaM (Array String) := do
  let some folder := sourceFolder? m | return #[]
  if folder == "vendor" && c != `WeakPNT_AP then return #[]
  if isPrivateName c || c.isInternalDetail then return #[]
  let some ranges ← findDeclarationRanges? c | return #[]
  let mut problems := #[]
  if folder == "." && m.getRoot != `Comparator then
    unless c.getRoot ∈ [`RokickiConstant, `Real, `Function] do
      problems := problems.push s!"{c}: outside the namespaces of the project"
  let source ← IO.FS.readFile (modToFilePath folder m "lean")
  let map := source.toFileMap
  let start := map.ofPosition ranges.selectionRange.endPos
  let stop := map.ofPosition ranges.range.endPos
  let text := String.Pos.Raw.extract source start stop
  let hidden ← hiddenBinders (← getConstInfo c).type text
  unless hidden.isEmpty do
    problems := problems.push s!"{c}: the signature does not show {hidden.toList}"
  return problems

/-- The Lean files at or below `path`, without those of `vendor` and of Lake. -/
partial def leanFiles (path : System.FilePath) : IO (Array System.FilePath) := do
  if ← path.isDir then
    let entries ← path.readDir
    return (← entries.mapM (leanFiles ·.path)).flatten
  return if path.extension == some "lean" then #[path] else #[]

/-- Whether `source` starts with the header of the project. -/
def hasHeader (source : String) : Bool :=
  match source.splitOn "\n" with
  | "/-" :: licence :: authors :: "-/" :: _ =>
    licence == "Released under Apache 2.0 license as described in the file LICENSE." &&
      authors.startsWith "Authors: Eric Vergo"
  | _ => false

/-- Whether the first command of `source` after the header and the imports is a module docstring. -/
def hasModuleDoc (source : String) : Bool :=
  let lines := (source.splitOn "\n").drop 4 |>.filter fun line ↦
    line != "" && line != "module" && !line.startsWith "import " &&
      !line.startsWith "public import "
  lines.all (· == "") || (lines.headD "").startsWith "/-!"

/-- The files that the two documents should name and do not. -/
def unnamedFiles : IO (Array String) := do
  let mut problems := #[]
  let readme ← IO.FS.readFile "README.md"
  for folder in ["scripts", "RokickiConstant", "RokickiConstantPNT"] do
    for entry in ← System.FilePath.readDir folder do
      if ← entry.path.isDir then continue
      unless (readme.splitOn s!"| `{entry.path}` |").length == 2 do
        problems := problems.push s!"README.md: no row for {entry.path}"
  let guide ← IO.FS.readFile "blueprint/README.md"
  let book ← IO.FS.readFile "blueprint/RokickiBlueprint.lean"
  for entry in ← System.FilePath.readDir "blueprint/RokickiBlueprint" do
    let some module := entry.path.fileStem | continue
    let included := (book.splitOn s!"\{include 0 RokickiBlueprint.{module}}").length == 2
    unless included || (guide.splitOn s!"`{entry.fileName}`").length > 1 do
      problems := problems.push s!"blueprint/README.md: no row for {entry.fileName}"
  return problems

/-- Run every check and print what is wrong. -/
def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mut problems ← unnamedFiles
  let roots := ["RokickiConstant", "RokickiConstantPNT", "Comparator", "blueprint", "scripts",
    "RokickiConstant.lean", "RokickiConstantPNT.lean", "BlueprintMain.lean"]
  for path in roots do
    for file in ← leanFiles path do
      unless hasHeader (← IO.FS.readFile file) do
        problems := problems.push s!"{file}: not the header of the project"
  for path in roots.take 3 do
    for file in ← leanFiles path do
      unless hasModuleDoc (← IO.FS.readFile file) do
        problems := problems.push s!"{file}: no module docstring after the imports"
  let mut count := 0
  -- the solutions define names of their own challenge, so each is imported by itself
  for root in [`RokickiConstantPNT, `Comparator.PrimeSeries.Solution] do
    let env ← importModules #[{ module := root }] {}
    let run : MetaM (Nat × Array String) := do
      let mut found := #[]
      let mut n := 0
      for (m, data) in env.header.moduleNames.zip env.header.moduleData do
        if (sourceFolder? m).isNone then continue
        for c in data.constNames do
          found := found ++ (← declarationProblems m c)
          n := n + 1
      return (n, found)
    let ((n, found), _) ← (run.run').toIO { fileName := "", fileMap := default } { env }
    count := count + n
    problems := problems ++ found.filter (!problems.contains ·)
  if count == 0 then problems := problems.push "no declaration was checked"
  for p in problems do IO.eprintln p
  IO.println s!"{count} constants checked, {problems.size} problems"
  return if problems.isEmpty then 0 else 1
