import LeanLint

/-!
# LeanLint's command line

Run from the repository root (`python/formal_core/leanlint.py run` does):

    lake -d tools/leanlint env lean --run tools/leanlint/Main.lean --groups FILE…
    lake -d tools/leanlint env lean --run tools/leanlint/Main.lean --out FACTS [--load MODS] FILE…

`--groups` reads each file's header only and prints one line per file, `{"file", "imports",
"load"}`: its explicit imports in header order, and the toolchain modules its own header names
(`LeanLint.loadSet`). A file also needs the toolchain modules that its project imports reach, and
only their headers give those, so the caller works out each file's full load set from these lines.
`--out` writes one facts line per file (`LeanLint.Facts`), in argument order. It loads `MODS`
(comma-separated toolchain modules), which must hold every file's own load set; without `--load`,
every file's own load set must be the same, and that is loaded. One set per process: a process
imports one environment and never frees it, since freeing environments crashed at exit and five
at once peaked at 7.5 GB. Exit 0 when every file was read, even with parse errors (they are
facts); 1 on an internal error (an unreadable file, a failed import, a file whose own load set the
loaded one does not hold); 2 on a usage error. A one-line summary goes to stderr.
-/

open Lean

def usage : String :=
  "usage: lean --run tools/leanlint/Main.lean " ++
    "(--groups FILE... | --out FACTS [--load MODS] FILE...)"

structure Input where
  file : String
  ictx : Lean.Parser.InputContext
  header : LeanLint.Header
  size : Nat

def readInput (file : String) : IO Input := do
  let text ← IO.FS.readFile file
  let ictx := Lean.Parser.mkInputContext text file
  return { file, ictx, header := ← LeanLint.parseHeader ictx, size := text.utf8ByteSize }

def groups (files : List String) : IO UInt32 := do
  for f in files do
    let i ← readInput f
    let imports := i.header.imports.map (toString ·.1)
    let load := (LeanLint.loadSet i.header).map toString
    IO.println (Json.mkObj [("file", toJson f), ("imports", toJson imports),
      ("load", toJson load)]).compress
  return 0

def facts (out : String) (given : Option (Array Name)) (files : List String) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let inputs ← files.toArray.mapM readInput
  let some first := inputs[0]? | return 2
  let load := given.getD (LeanLint.loadSet first.header)
  for i in inputs do
    let l := LeanLint.loadSet i.header
    if given.isNone && l != load || l.any (!load.contains ·) then
      IO.eprintln s!"LEANLINT: {i.file} loads {l}, not within {load}; one load set per run"
      return 1
  unsafe enableInitializersExecution
  let env ← LeanLint.importToolchain load
  let mut lines : Array String := #[]
  for i in inputs do
    let p ← LeanLint.parseFile {} i.ictx i.header env
    lines := lines.push (LeanLint.fileFacts i.file i.size load i.ictx p).compress
  IO.FS.writeFile out (String.join (lines.toList.map (· ++ "\n")))
  IO.eprintln s!"LEANLINT: {inputs.size} files, load {load}, {(← IO.monoMsNow) - t0} ms"
  return 0

def main (args : List String) : IO UInt32 := do
  try
    initSearchPath (← findSysroot)
    match args with
    | "--groups" :: f :: fs => groups (f :: fs)
    | "--out" :: out :: "--load" :: mods :: f :: fs =>
      facts out (some (((mods.splitOn ",").filter (· != "")).toArray.map String.toName)) (f :: fs)
    | "--out" :: out :: f :: fs => facts out none (f :: fs)
    | _ =>
      IO.eprintln usage
      return 2
  catch e =>
    IO.eprintln s!"LEANLINT: internal error: {e}"
    return 1
