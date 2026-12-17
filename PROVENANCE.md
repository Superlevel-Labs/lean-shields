# Where this tree comes from

This tree is made by a script from one commit of a private repository. `PROVENANCE.json` lists
every file here except itself, with its kind and its sha256. No history was carried over. The
script is not in this tree, and neither file names the commit. `tools/check_provenance.py`, which
the checks run, fails if a file here is not the one listed or is not listed. It passes over
`.git`, every folder that has one of the four names `.gitignore` gives (build output, a virtual
environment, two caches), wherever it lies and whatever it holds, and files named `.env` or
`.DS_Store`. The other checks use what those folders hold (Python loads a `__pycache__` file in
place of the source beside it), so a pass says nothing about them; a fresh checkout has none. It
cannot check a kind.

## The five kinds of file

A kind says how a file got from the private commit to this tree. It does not say how the file was
made there: many copied and sanitized files are themselves written by a tool (`emit.py`,
`cert_to_lean.py`, `metrics.py`, `mutate.py`) and compared with its output by the checks.

| Kind | Meaning |
| :--- | :--- |
| copied | Byte for byte the commit's file, at the same path. This is every accepted variant, every variant's receipt, every file under `tools/variants/prompts/` and `tools/variants/calibration/`, and every rendering. It is not the attempt logs, the renderings' receipts or the two result files, and it is not every file a prompt showed: `FormalInstances/Fusion01.lean` is sanitized. See below |
| derived | Made from the commit's file of the same path by a fixed rule, which removes or replaces parts of it. Each says so in its first lines |
| sanitized | The commit's file (copied or derived) with text rewritten. What changes, and what is left, is the next section |
| authored | Written for this tree. `lakefile.toml` and `.gitignore` are shorter versions of the private ones. The CI workflow started as one; it now installs its tools in its own way and runs `tools/public_check.sh` |
| generated | Written by a tool in this tree when the tree was made; the checks fail if one is out of date. One of the three is only partly rewritten, as below |

`PROVENANCE.json` gives a sanitized file's kind before sanitizing as `source_kind`, and in
`rewrites` the number of replacements made in it. A derived file's `rule` is the name of the rule
in the script that made it. Six of the nine derived files were also sanitized
(`docs/adr/0002-formal-core-shield.md`, `docs/headlines.toml`, `tools/DiffExport.lean`,
`tools/DiffExportGsaiFusion.lean`, `tools/gen_axiom_report.py` and `tools/gen_metrics.py`), and
`PROVENANCE.json` counts them as sanitized, which is why its count of derived files is 3.

## What sanitizing changed

The script fails if the tree matches any of a fixed list of patterns, with six listed exceptions:
a made-up home directory in a test; the word "portfolio" in `FormalCore/Shield.lean`; the
identifier `MONOREPO_ROOT` in `python/formal_core/validate.py` and in
`python/formal_core/leanlint.py`; and those two words where this file names them. Among the
patterns: the name of the
person who directed the work, the name of an internal machine, home-directory paths of the
machines the work was done on, private network addresses, numbered plan, phase and pull-request
labels of the private repository, pointers by section sign into internal documents, names of
the private repository's other cases, libraries and tools, and anything
shaped like an e-mail address or a key. The rewrites are what it took to pass, removals of detail
about the private repository, and corrections of sentences that were not true of this tree. Passing is not the same as holding no internal label;
"What sanitizing left", below, says what remains.

- **Comments, docstrings and prose.** In the Lean files nothing else changes.
- **Strings in code**, in five files: a stop message and a command description in
  `tools/variants/generate.py`, a refusal message in `tools/variants/render.py`, a command
  description in `tools/variants/metrics.py`, the package description in `pyproject.toml`, and two
  strings in `python/tests/test_variants.py`: the words a test looks for in the stop message, and
  the default folder a test expects under a made-up home directory.
- **One expression**, the same in `generate.py` and `render.py`: the default folder for
  transcripts, which named a folder of the machine the runs were made on.
- **Test data**, in two files. Four values in `python/tests/test_variants.py` named a case or a
  module that is not in this tree, each as "a case that is not this one"; they now name fusion-01
  or its module. The admission fixture `tools/variants/fixtures/admit/import_extra.lean.txt`
  imported such a module as its one import outside the whitelist; it now imports
  `FormalInstances.Fusion01`.
- **Code removed**, in two files. Four tests of `python/tests/test_variants.py` that could not
  run here: three asserted on the text of the private CI workflow, and one loaded a private
  file. And the one entry of `LEANLINT_PINS` in `python/formal_core/leanlint.py`, an exception
  for a file that is not in this tree.
- **Recorded hashes** in 17 record files: both attempt logs, the 13 renderings' receipts,
  `tools/variants/metrics.json` and `tools/variants/h3.json`. Only sha256 values change in them,
  as the next paragraph says.

**Five pinned files were re-pinned.** The pilot's logs and receipts record the sha256 of
`tools/variants/DiffExportVariants.lean`, `DiffExportVariantsFusion01.lean`, `H1Export.lean`,
`H1ExportFusion01.lean` and `FormalInstances/Fusion01.lean`. Comment text of each was rewritten
for this tree: in each, one line that named internal documents or, in `Fusion01.lean`, an
internal benchmark; and in `DiffExportVariants.lean`, `H1Export.lean` and `H1ExportFusion01.lean`
also one sentence of the opening comment that the pilot's README had since corrected
(`DISCLOSURE.md` says which). In `DiffExportVariants.lean` three more clauses changed: one named
a private tool, one said what a grid was first built for, and one said that grid holds proposals
far outside the actuator box, which it does not. Every recorded sha256 of those files was
replaced with the sha256 of the bytes published here. No code changed, so no recorded answer,
grid or verdict depends on the edit. No other file whose sha256 a record here states is sanitized.

`FormalInstances/Fusion01.lean` was shown to the model as part of its prompt: the model saw the
original comment, in which an internal benchmark stood where this file says "an earlier
benchmark". The 12 fusion-01 lines of `tools/variants/attempts.jsonl` keep their `prompt_sha256`
and `transcript_sha256` as logged. The first is of the prompt with the original line and the
second of a transcript that holds that prompt, so for that case `prompt_sha256` cannot be
recomputed from this tree. No gsai-01 prompt and no rendering prompt
shows a re-pinned file.

**What sanitizing left.** Files that a record pins are not rewritten, apart from the five above,
and the rewrites do not reach every label. `FormalCore/Shield.lean`, which the records pin and
the model was shown, still speaks of "the portfolio's cases" and of an induction "every case used
to repeat": the private repository holds more cases than the two here. Comments in copied and sanitized files still carry ids
of findings from the private repository's reviews (`M1`, `M3`, `m1`, `m7`, `m10` and `N-m1` to
`N-m6` in `legacy/formal-fusion/FormalFusion/ToraxCbfShield.lean`; `F2`, `N3`, `A3-2`, `G1` and
others in `python/formal_core/cert_lean.py`, `python/formal_core/leanlint.py` and
`python/tests/test_cert_lean.py`). The reports they point to are not in this tree. Other pointers
left: "the CI threat model"
(`tools/CertTerms.lean`, `docs/adr/0006-trajectory-certificates-decided-in-lean.md`), the item
labels `R2`, `R3` and `S1` of the pilot's design (`tools/variants/metrics.py`,
`tools/variants/common.py`, `python/tests/test_variants.py`; `S1` also in
`FormalVariants/README.md`), and the decision records ADR 0003 and 0004 by number in a few
comments. None of those documents is in this tree.

Ten Lean files under `tools/` are not copied: `AxiomReport.lean` is generated, `DiffExport.lean`
and `DiffExportGsaiFusion.lean` are derived, and seven are sanitized: `tools/CertTerms.lean`,
`tools/leanlint/LeanLint/Parse.lean` and five under `tools/variants/` (the four re-pinned
exporters and `MonitorExport.lean`).

## The derived files, and what was changed

| File | Change |
| :--- | :--- |
| `docs/headlines.toml` | Only the two cases' blocks are kept; each kept block is unchanged. The sanitizer also rewrote one sentence of the comment above them, which named cases that are not here |
| `tools/DiffExport.lean` | The section of a case that is not in this tree is removed. The code of the fusion-01 section is unchanged; comments are rewritten |
| `tools/DiffExportGsaiFusion.lean` | The sections of cases that are not in this tree are removed, and one helper that only they used. The code of the gsai-01 section is unchanged; comments are rewritten |
| `tools/gen_axiom_report.py` | A list of cases that this tree does not hold is emptied |
| `tools/gen_metrics.py` | Two sentences of the page it writes, which named files and cases this tree does not hold. The set of libraries the page shows apart as spikes, which named a library this tree does not hold, is empty, and a sentence the page would print for such a library is shorter |
| `python/formal_core/validate.py` | Only the pinned toolchain, the repository root, the decided axioms and the trajectory-order probes are kept, with shorter docstrings; an empty harness table stands in for the private one |
| `docs/adr/0002-formal-core-shield.md` | Its amendments are left out. Most are about the private repository's cases; the first of them also records two changes to the core that this tree holds (a weaker `CertSound`, and the induction stated for any controller that outputs certified actions at safe states). Two record additions to the core: finite traces (`FormalCore/Trace.lean`) and the sensor-reading extension (`FormalCore/Bridge.lean`). The note under the record's title says which of its sentences predate them, and that its Consequences section is cut down to what holds of this tree's CI. The sanitizer also removed one sentence of the private repository's theorem totals and a count of its cases |
| The two `manifest.toml` files | Reduced to the case's id, title and module. Removed, everything else: the status, the evidence tiers, the model that led each stage, the expected counts (theorems, replayed constants, negative controls), the allowed imports, the validator's input lists, the audit table, and the results table (29 and 31 entries, each marked verified) |

Two decision records are sanitized and not derived, but lose passages too:
`docs/adr/0006-trajectory-certificates-decided-in-lean.md` and
`docs/adr/0007-model-consistency-monitor.md` had sentences about cases that are not in this tree
removed or reworded. Each says so under its title. ADR 0006 still names two rules of the
private repository's validator.

For this tree, each cut-down exporter's code was compared with the private file's, comments
aside: it is the private code with lines removed and none added or changed. On 2026-11-11, for an
earlier export, the records the two cut-down exporters print were compared with the private
exporters' on one machine and were byte-identical for each case. That second comparison was not
repeated for this tree, and nothing in this tree repeats either.

## The authored files

`README.md`, `DISCLOSURE.md`, this file, `LICENSE` (the Apache License 2.0, unmodified), `NOTICE`,
`lakefile.toml`, `pytest.ini`, `.gitignore`, `tools/public_check.sh`, the two checks it runs that
the private repository does not have (`tools/check_provenance.py` and
`tools/check_library_syntax.py`) and `.github/workflows/ci.yml`.

## The generated files

`tools/AxiomReport.lean`, its output `python/tests/fixtures/metrics/axiom_report.out`, and
`docs/metrics.md`.

For `tools/AxiomReport.lean` the generator rewrites four regions: the import list, the report
libraries, the headlines and the citations. The rest of the file, the gate included, is the
private file's text with three comment lines rewritten by the sanitizer; no code outside the four
regions differs. No check in this tree compares that text with the private file. In
`PROVENANCE.json`, `seeded_from_commit` says that the generator started from that text,
`seed_sha256` is the sha256 of the text it started from (the private file after sanitizing, which
is not published as such), and `seed_sanitized` counts the replacements made in it.

## What is left out, and what that costs

- **Cases and libraries of the private repository that are not in this tree**, and the root
  modules that import them.
- **Uses of the sensor-reading extension by cases that are not in this tree.** gsai-01's is here.
- **Both cases' audit harnesses and audit reports** from the private repository, and the steps
  of its CI that run them, scan every module with LeanLint, and check Python code that is not in
  this tree. Of LeanLint's scan, `tools/check_library_syntax.py` runs three rules here, over the
  library modules and LeanLint's own files.
- **Private tests of tools that are here.** Between them they test the metrics and axiom-report
  generators, LeanLint, `python/formal_core/workflow_log.py` and the validator, of which this
  tree holds a cut-down file.
- **The private Python code that the two exporters' grids were written to test, and that test.**
  In this tree those grids feed one thing: part of the grid on which the pilot's Python
  renderings are compared with Lean.
- **The private validator.** `python/formal_core/validate.py` here is cut down to what this tree's
  tools and tests load from it (the table above says what); the validator itself is not here.
  ADR 0006 still names two of its rules, `cert-literal-regeneration` and `cert-lean-decided`,
  and the first also stands in the comment the emitter writes at the top of each generated
  certificate module. Nothing here runs either rule. The byte comparison of the generated
  certificates that does run here is `tools/cert_to_lean.py --check`.
- **Each case's Python certificate checker is here but not run.** `check_certificate.py` and
  `certificate.py` are copied with the case; `tools/public_check.sh` does not call them.
- **Four tests of `python/tests/test_variants.py`** that asserted on the text of the private CI
  workflow or loaded a private file. They are removed, as "What sanitizing changed" says.
- **The private tree's local runner.** It calls files that are not in this tree, so it is left
  out. Use `tools/public_check.sh`.
- **The model's raw replies.** The attempt logs carry each transcript's hash; the transcripts are
  not in this tree.
- **The pilot's design document and build plan.** `FormalVariants/README.md` says what they asked
  for where it relies on them.
- **Some links.** Copied files keep their text, and sanitizing did not remove every pointer, so a
  number of copied and sanitized files name files, modules or cases that are not here.
  Among them: a CI workflow, tools, tests, and a `Formal.lean` that each case's `spec.md` names.
  `python/formal_core/leanlint.py` reads a
  folder of fixtures, `python/tests/fixtures/lean_probes`, that is not here. Its `run` command
  works in this tree, and `tools/check_library_syntax.py` calls it; its `check` command fails
  here, because it expects those fixtures.
