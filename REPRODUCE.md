# Reproduction guide for reviewers

## Verified reference

- Repository: https://github.com/siyuw4178-del/fmii-g2-reachability-lean
- Reference commit: **ac309dd61fb323c8053064c9ecdb4ae09379ce0d**.
- Hosted run: [53117172589](https://github.com/siyuw4178-del/fmii-g2-reachability-lean/actions/runs/53117172589), manual workflow dispatch on main, conclusion **Success** (1 January 2027).
- Total elapsed: 15m29s; verify job: 15m22s. Local source-only rebuild also passed (810.25 s).
- Lean 4.19.0, commit 6caaee842e94, release; mathlib pinned to c44e0c8ee63ca166450922a373c7409c5d26b00b.
- The reference is a finite proof artifact, not a complete mechanization of every argument in the research manuscript.

All source validation, toolchain installation, complete Lake build, and final axiom audit succeeded. The GitHub annotation about actions/checkout@v4 and Node.js 20 is a tooling deprecation warning, not a failed Lean obligation. The reference run's job log is linked on the Actions page.

## Linux/macOS from a fresh clone

Install Git, Python 3 and [elan](https://github.com/leanprover/elan) first. The repository's lean-toolchain file chooses the Lean release; do not run lake update, which may alter pinned dependencies.

```sh
git clone https://github.com/siyuw4178-del/fmii-g2-reachability-lean.git
cd fmii-g2-reachability-lean
git checkout ac309dd61fb323c8053064c9ecdb4ae09379ce0d
python3 scripts/verify_source.py
lean --version
lake exe cache get
lake build G2Project
lake env lean -DwarningAsError=true Audit.lean > audit.log 2>&1
python3 scripts/check_audit.py audit.log
```

Check the command's exit status at each step. The source-closure verification must print 247 manifest entries and 232 local source modules for this exact reference. The final audit must print exactly 791 expected declarations and standard axioms only. The project build must succeed, including G2.lean and Audit.lean. The number of Lake tasks includes external dependencies and does not equal the number of project modules.

The local source count is 232 plus the two aggregate entry files, for a total of 234 project Lean modules. No previous project olean objects are reused. Retrieving the cached external Mathlib objects is normal and explicitly allowed by the workflow. This is an independent source rebuild of the project, not a claim that Mathlib itself was rebuilt from zero.

## Windows PowerShell

With Git, Python 3 and elan installed and on PATH, the same checkout and Lake commands apply. Use python if python3 is unavailable. Run:

```powershell
python scripts/verify_source.py
lean --version
lake exe cache get
lake build G2Project
lake env lean -DwarningAsError=true Audit.lean 2>&1 | Tee-Object -FilePath audit.log
if ($LASTEXITCODE -ne 0) { throw "Lean audit failed" }
python scripts/check_audit.py audit.log
```

The Python checker accepts UTF-8 and UTF-16 PowerShell audit output. The instructions do not alter the proof sources.

## Inspecting a particular theorem

1. Find its statement and exact identifier in [THEOREMS.md](THEOREMS.md).
2. Open the linked Lean source. The declared types are authoritative; prose summaries cannot discharge hypotheses.
3. Inspect [Audit.lean](Audit.lean) and locate the relevant #print axioms command.
4. After the full build, inspect the corresponding audit.log line. A listing of propext, Classical.choice and/or Quot.sound is accepted; unsupported axioms and sorryAx are rejected by scripts/check_audit.py.

## Documentation revisions

The linked Actions result is for the exact reference commit above. Subsequent wording and citation-only revisions preserve all proof-source bytes, the toolchain, dependency manifest, workflow and audit lists. A fresh checkout of a documentation revision has a different SHA and manifest entry count; the source count and expected audit count stay 232 and 791. Cite the checked reference if referring specifically to the verified result.

## What is not established by CI

The ordinary prime-number theorem, prime selection and real-log asymptotics, global strict-group scheduling, auxiliary state isolation and global topological gluing are separate paper proof steps where they are not supplied as unconditional terminal declarations. The explicit finite assumptions in the strict product theorem remain indispensable. The source build is not a proof of novelty or a substitute for reviewing the manuscript.
