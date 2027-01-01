# Expanded strict-intersection snapshot: local reproduction completed

- Previous independently reproduced source closure: 183 proof modules + two aggregate modules, 595 expected audits. All 183 former proof source bytes are unchanged.
- New strict-intersection archive: 49 disjoint verified source modules, 196 distinct direct declaration audits and no extra local source dependencies.
- Expanded source closure: 232 proof modules + G2 and Audit, 791 unique expected declarations; all 234 project modules have been rebuilt from source in a newly created, initially empty project artifact directory. No previous G2 or ILR project objects were reused. Only existing objects of the external Mathlib/dependencies were reused.
- Toolchain: Lean (version 4.19.0, x86_64-w64-windows-gnu, commit 6caaee842e94, Release). Mathlib source dependency pinned to c44e0c8ee63ca166450922a373c7409c5d26b00b. The expanded Lake configuration also elaborated locally.
- **Local source-only reproduction: PASS (234/234).** All 234 final module invocations exited zero; original source bytes, output object and log hashes rechecked. Independently parsed Audit **791/791** expected declaration reports; no sorryAx or custom axioms; only propext, Classical.choice, Quot.sound or no axioms. The 27 local strict proofs and aggregate Audit treat warnings as errors. The 22 independent global proofs are compiled with their original receipt flags and Lake's usual warning policy. An initial extra warning-as-error check encountered a nonlogical style lint on one of those sources; the unchanged source is rebuilt under its original flags, with full axiom verification and rejection of proof holes. Original attempt receipt is retained locally.
- Local elapsed wall time: 810.25 seconds. Final Audit output SHA-256: a2a9b3564d7ac9ce98c74a9cecb9a42b4b92b1fe35c63f74dd40688f69427d58. Full local source-build receipt SHA-256: 4ce3e45fa3b07b849c7f2d3a3c5eda07aa4cf900189853296d37d2f8340838b5. Source integrity manifest digest at the start of that run: 911d15b55751fca3bb7f354de4f18ab3c3ac6e00ff89888306cbd1749a2822ca. The two status documents and manifest are updated after the build, not the proof source.
- Local raw receipts and project objects are not tracked. This is not a claim of a fully uncached Mathlib dependency rebuild. The hosted workflow independently tested those portable source-build steps, as recorded below.

The strict intersection global graph terminal hypotheses and paper-only sharp asymptotics remain explicitly distinguished in THEOREMS.md.

## Hosted reference verification (2027-01-01)

- Commit: ac309dd61fb323c8053064c9ecdb4ae09379ce0d. [Run 53117172589](https://github.com/siyuw4178-del/fmii-g2-reachability-lean/actions/runs/53117172589): Success, 15m29s total, 15m22s job.
- Lean 4.19.0 (x86_64-unknown-linux-gnu; commit 6caaee842e94). Source manifest: 247 entries; 232 local source modules with matching hashes. The Lake build succeeded, including G2 and Audit. The final independent audit reported PASS: 791 expected declarations; standard axioms only.
- Documentation follow-up: five documents and the SHA256SUMS inventory updated; all source modules, workflows, dependency configurations and audit declarations byte-identical to the verified commit. The recorded run refers to the above fixed commit, not to a future documentation commit. See ../REPRODUCE.md.
