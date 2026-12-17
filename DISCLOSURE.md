# How this work was produced

This tree has no history, so it cannot itself show who wrote what or when a file was committed.
Both rest on the owner's word and on the private repository's history. That covers every "fixed
before" and "committed before" in the pilot's README: the only traces of order in this tree are
the timestamps in the logs and the receipts and the hashes they record, some of which were replaced
when this tree was made (`PROVENANCE.md` says which). The logs' times are UTC. A date in the pilot's
README that is not marked UTC is not on that clock, and can be a day earlier than the log line it
speaks of.

Where this tree says "hand-written", "hand-made", "by hand" or "authored", of a file, a number or
a step, it means done outside the generation loop: not returned by the model under test and not
produced by a tool. It does not mean done by a person. Like the rest of the tree, that work was
done by AI coding agents unless a record here says otherwise. An "authored theorem",
wherever this tree counts them (`docs/metrics.md`, ADR 0002, the axiom report, the two cases'
`spec.md`), is something else: a theorem written in a source file, as against a lemma Lean
generates, whatever wrote the file. The kind `authored` in `PROVENANCE.json` is a third sense: a
file written for this tree (`PROVENANCE.md`).

**AI agents wrote most of what is here.** The Lean proofs of the core, of the two cases and of the
pilot's authored base, the Python tools, the tests and the drafts of the prose were written by AI
coding agents. One person directed the work and decided what was built, what was merged and what
is claimed.

**The two case modules come from an earlier process.** The private repository's manifests record
which model led each stage of it (`gemini` for the specification, `codex` for the proof, `claude`
for the audit) and an audit verdict. This tree does not carry those records and does not rely on
them: the kernel replays both modules here.

**A language model wrote the variants and the renderings.** `tools/variants/attempts.jsonl` (22
lines) and `tools/variants/render_attempts.jsonl` (13 lines) record every attempt, accepted or
rejected, with the model's name, the prompt's hash and the token counts.

- Each of the 22 lines of `attempts.jsonl` says who wrote the module (`assist`), and each says
  `none`: the model's reply was taken as returned.
- The rendering log has no such key. Its 13 lines are API calls, and each rendering's receipt
  gives its provenance as `llm`.
- A Lean variant was accepted only by the Lean kernel and the fixed checks. A Python rendering was
  accepted by an admission check on its syntax and a comparison with Lean on a grid, with no
  kernel involved. Neither was accepted by a reader's judgment.
- The model's raw replies are not in this tree, so the tree cannot show that a module is the
  reply as returned. The logs carry each transcript's hash.

**The pilot was built with several agents and reviewed by a second vendor's model.** One model
proposed, a build agent ran the loop, a reviewing agent read the changes, a second vendor's model
did one adversarial round at the private commit `93b3bcd`, and one person decided what was built,
what was merged and what is claimed. The reviewing agent also decided two things that the pilot's
README records: it allowed one exception to the build's rules (build note 40) and it released the
calls for the renderings (section 12). The tree calls
that round "the review at `93b3bcd`"; its report is not in this tree. The report says its verdict
holds for that commit only. This tree comes from a later commit, and that model has not seen the
corrections made in answer to it.

The round's verdict was "request changes". It found no wrong number in `metrics.json`, in
`h3.json` or in the generated results of the pilot README's section 7, and it did not find that
any committed Lean variant has a false safety theorem. It made eight numbered findings, all
accepted:

| # | Finding | What was done |
| :--- | :--- | :--- |
| 1 | A certificate that repeats the reference's check passes the duplicate rule | Stated as a limit in the pilot README, section 11. The rule is unchanged |
| 2 | The rendering admission allowed recursion through a parameter named like a function | `tools/variants/pyadmit.py` now refuses such a parameter. No committed rendering used the gap |
| 3 | The monitor theorem does not pin every cell of an exported log to the run | Section 4 and build note 19 now say what it does show |
| 4 | Section 11 said the fusion-01 grid holds 1,225 commands of the box; 525 of its 1,225 commands are in the box | Corrected |
| 5 | Section 11 said no Tier P mutant transfers; for gsai-01 four do, so H3 there is 93 of 97 | Corrected |
| 6 | The rendering loop's token reserve is an estimate, not a bound | Section 12 now says so. So do the docstring of the test `test_no_call_is_made_that_could_pass_a_budget_or_a_ceiling`, corrected later in the private repository, and the opening comment of `tools/variants/render.py`, corrected when this tree was made |
| 7 | The design said a dead-on-arrival mutant transfers "by construction"; it does not | Section 13 now says the design's reason is not true. The design, which is not in this tree, keeps its sentence and gains a dated correction |
| 8 | Section 5 said the order-insensitive distance was added after every variant had been accepted; it was added after gsai-01's variants and before fusion-01's first attempt | Corrected |

The report also gives four further corrections outside the eight, and a sentence ledger of
sections 1, 6 to 8 and 10 to 13 that marks 9 sentences wrong and 19 overstated. Four of the eight
findings are among those. The text that no tool generates was corrected in two private commits,
and three lines of the generated text of sections 7 and 8 in a third. Not every marked sentence
has been matched to its correction. Besides the opening comment of `tools/variants/render.py`
(row 6), three corrected sentences that still stood in comments, and one more that section 12
contradicts, were rewritten when this tree was made. The opening comment of `tools/variants/DiffExportVariants.lean`
said of a copied grid that "a wrong copy is found"; it now says, as section 12 does, that the
points' coordinates are not compared. The same comment said that the case's existing grid holds
"proposals far outside the box", which that grid does not; it now says, as section 12 does, that
the grid leaves the safe set. The opening comments of `tools/variants/H1Export.lean` and
`H1ExportFusion01.lean` said that "at an unsafe state two sound certificates may answer
anything"; they now say, as section 11 does, that soundness still asks that a certified action
is admissible. The pilot's records pin those three files by sha256, so the records were
re-pinned (`PROVENANCE.md`). The comments of the two `floor_min_pass` fixtures (under
`tools/variants/fixtures/`) said the certificate "passes as little as the obligations allow";
they now say, as section 11 does, that this holds at safe states. The second vendor's model
also wrote the proof of the theorem in `FormalVariants/Fusion01/Subset.lean`.

**What stands behind a theorem or a recomputed number here is the kernel and the committed files,
not the review.** The kernel replays every theorem of the library modules. The acceptance harnesses state each
variant's obligations as `example`s, which Lean elaborates and the kernel replay does not cover.
Every number in sections 7 and 8 of the pilot's README and every count in `docs/metrics.md` is
recomputed by the checks from files in this tree. The notes in `docs/metrics.md` are hand-written
text from `docs/headlines.toml`; the checks confirm only that each theorem a note cites exists.
Numbers in the prose elsewhere are written by hand, and no check recomputes them.
Where a statement is a measurement and not a theorem, the pilot's README says so.

**Corrections are kept.** `FormalVariants/README.md` keeps its limits, its build notes and the
places where the design and the code disagreed. Settings of the fusion-01 runs were raised after
results were visible; that README's section 10 says which, when and on whose word.
