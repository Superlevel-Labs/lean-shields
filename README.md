# lean-shields

A shield core in Lean 4, two small cases, and a pilot in which a language model writes variants of a runtime check.

This tree is a subset of a private repository. It holds three things:

1. **A shield core in Lean 4** (`FormalCore/`). One proof of the Simplex runtime-shield argument,
   stated over an abstract plant, with extensions for trajectory certificates, sensor readings and
   a runtime monitor.
2. **Two small cases**: gsai-01, a one-dimensional barrier shield, and fusion-01, a shield over a
   four-part tokamak state abstraction. Each has its own Lean module under `legacy/`, which
   imports only `Std`, and a module under `FormalInstances/` that states the case as an instance
   of the core. gsai-01 also has a module that uses the sensor-reading extension
   (`FormalInstances/Bridge/Gsai01.lean`); fusion-01 has none.
3. **A pilot** (`FormalVariants/`, `tools/variants/`). A language model writes variants of each
   case's runtime check in Lean, and the Lean kernel plus fixed checks accept or reject each one.
   The model also writes each accepted variant again in Python, and those renderings are admitted
   on their syntax and compared with Lean on a grid.

## What is proved

A case supplies a plant step, a safe set, an admissibility predicate, a disturbance envelope, a
runtime check and a fallback, and proves four obligations about them: the check is sound, the
fallback is viable, the check is not vacuous, and the disturbance envelope is not empty. As the
third is now defined it implies the fourth, which is kept as its own field. The two cases here
prove the four together at their default parameters only (`certified_standard`,
`certified_default`). Soundness by itself is proved for every parameter record of fusion-01 and,
under two side conditions, of gsai-01 (`spec_sound` in `FormalInstances/Fusion01.lean` and
`FormalInstances/Gsai01.lean`).

From soundness, `FormalCore.Shield` gives safety and admissibility at every step, from a safe
initial state and while every disturbance stays in the envelope, for every controller that outputs
certified actions at safe states. Viability makes the gate with the case's fallback such a
controller. The module's opening comment states each obligation; read it before relying on this
summary.

- `docs/metrics.md` counts the theorems per module and lists the hypotheses of each case's
  headline theorems. It is generated from the output of `tools/AxiomReport.lean`, and the checks
  fail if it is out of date. fusion-01's `certified_default` is a headline; gsai-01's
  `certified_standard` is not, so it has no record there. The axiom report and the kernel replay
  cover it like every other theorem.
- Lean 4.34.1, `Init` and `Std` only. The axiom report fails on `sorry`, on `native_decide` and on
  any custom axiom, and `leanchecker` replays every library module in the kernel. The axiom
  report reads the library modules with their syntax in scope, so `tools/check_library_syntax.py`
  fails if one of them declares a notation or a macro, or holds another command that LeanLint
  counts as able to change the parser's state. It is a check of syntax; the script says what it
  leaves trusted.

## What is measured

The pilot's results are in `FormalVariants/README.md`, sections 7 and 8. Every number there is
written by `tools/variants/metrics.py` from `tools/variants/metrics.json`, and the checks recompute
them from Lean's exports, the attempt logs, the receipts and the committed renderings.

## What this is not

- It is a prototype on two cases at their default parameters. The models are integer
  abstractions. Nothing here is a claim about a real tokamak or a deployed AI system.
- fusion-01's identifiers carry the name `torax` from the private repository. This tree holds no
  code, equations, data or output of the TORAX simulator, and nothing here was run against it.
- The pilot's measures are measurements, not theorems. `FormalVariants/README.md`, section 11,
  lists the limits and what is not claimed.
- The two cases are not judged by the same stages: fusion-01's acceptance has one stage that
  gsai-01's does not (`FormalVariants/README.md`, section 1).
- The only Python compared with Lean here is the pilot's renderings
  (`FormalVariants/README.md`, section 12): a comparison on a grid, not a proof. The
  sensor-reading module proves the Lean side only; no code that reads a sensor is in this tree.
- Each case folder holds a Python certificate checker (`check_certificate.py`). The check script
  does not run it.
- Of this tree's 298 files, 282 are the private commit's, copied, rewritten or cut down. 199 are
  byte-for-byte copies. In 80, text was rewritten: comments and prose, a few strings, one
  expression and a few values of test data in code, and some recorded sha256 values in the
  pilot's logs, receipts and result files. In two of the 80, code was also removed: four tests
  that could not run here, and one table entry about a file that is not here. Nine are derived
  from the private ones by a fixed rule; six of those are among the 80. Twelve files were
  written for this tree; three of them started as shorter versions of private ones. Three are
  written by tools in this tree, one of them only in part (`PROVENANCE.md`, "The generated
  files"), and the last is `PROVENANCE.json`.
  `PROVENANCE.json` gives each file's kind. `PROVENANCE.md` says what the rewriting changed and
  lists the derived files and the three shorter ones; for the derived files it says what was
  changed. It also lists what of the private repository is left out, and its checks that are
  not run here. The check script fails if
  a file is not the one `PROVENANCE.json` lists; it cannot check the kind that is stated there.
- The check script does not run the pilot's pipeline self-test
  (`python3 -I -B tools/variants/generate.py selftest`; `FormalVariants/README.md`, section 9).

## Check it

On Linux, with Lean 4.34.1 (`lean` and `lake` on `PATH`), a `python3` of 3.12 or 3.13 (later
versions are allowed by `pyproject.toml` and untried), and pytest 8 or later (the lock file has
9.2.0). The Lean job's steps call `python3`; the Python job's five steps (the comparison with
`PROVENANCE.json`, three checks of generated files and the tests) use the interpreter that `PYTHON`
names, which is `python3` unless you set it. With `uv`, as the CI workflow's python job does (it
also sets `UV_PYTHON` to 3.13):

```bash
uv sync --locked
```

```bash
PYTHON="uv run python" bash tools/public_check.sh
```

Without `uv`, make a virtual environment in the tree, install pytest in it, and set
`PYTHON=.venv/bin/python`. The environment must be named `.venv`: `tools/check_provenance.py`
fails on every file of a folder it does not pass over, and `tools/gen_axiom_report.py --check`
refuses the symlinks of one.

The script runs a scan of the library modules for declared syntax, the build, the pilot's checks,
the certificate emitter's checks, the axiom report, the kernel replay, a comparison of every
file with `PROVENANCE.json` and the tests, and ends with `JOB RESULT: success`. On 2026-12-16 a
run from a fresh copy took about two and a half minutes on a 24-core machine. On GitHub's hosted
runners, a run of the workflow before its last change took about eleven minutes for the Lean job
and a minute and a half for the Python job. The checks that
run a Python rendering need Linux: they cap the child's memory with a call that macOS refuses.

The CI workflow (`.github/workflows/ci.yml`) runs the same script on a runner image named by
version. It compares the Lean release archive and the uv release archive with a sha256 written
in the workflow before it uses them, pins its two actions by commit, caches nothing and gives
its token read access only. Its opening comment says what is still downloaded without a hash.

## Layout

| Path | What it holds |
| :--- | :--- |
| `FormalCore/` | The shield core: `Shield`, `Trace`, `CertCheck`, `Bridge`, `Monitor` |
| `legacy/formal-safeguarded-ai/`, `legacy/formal-fusion/` | Each case's own Lean module, its specification and its certificate files |
| `FormalInstances/` | Each case as an instance of the core and its decided certificate; for gsai-01 also the monitor pilot and the sensor-reading module |
| `FormalVariants/` | The accepted variants and the small authored base they are judged against |
| `tools/variants/` | The pilot's tools, prompts, attempt logs, receipts, renderings and results |
| `tools/`, `python/` | The check script and the two checks written for it (`check_provenance.py`, `check_library_syntax.py`), the certificate emitter, the axiom-report and metrics generators, the two cut-down exporters, LeanLint (a fact extractor built on Lean's parser, which the pilot's admission check uses), the tests |
| `docs/` | Three decision records, the headline list and the generated metrics. The pilot's design document is left out; `FormalVariants/README.md` says what it asked for where that matters |

The paths are the private repository's, kept so that the paths the pilot's logs and receipts
record still name files here. That is why two libraries sit under `legacy/`. The package name in
`lakefile.toml` and `pyproject.toml`, `formal`, is the private one too.

## How this was made

AI coding agents wrote most of this tree, under one person's direction. "Authored" here means
written outside the pilot's generation loop; it does not mean written by a person. An "authored
theorem" in `docs/metrics.md` is a different sense. `DISCLOSURE.md` gives both, and says how the
work was produced and reviewed. `PROVENANCE.md` and `PROVENANCE.json`
say how each file got here from one commit of the private repository. They do not name that
commit.

## Owner and license

Copyright 2026 Superlevel Labs, Inc. Licensed under the Apache License, Version 2.0; see `LICENSE`
and `NOTICE`.
