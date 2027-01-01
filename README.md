# Local reachability of restricted positive 2-D systems (G2)

**Author:** Siyu Wang (王思宇) · Lean 4 companion source for the G2 research manuscript.

**Verified proof snapshot:** [ac309dd](https://github.com/siyuw4178-del/fmii-g2-reachability-lean/commit/ac309dd61fb323c8053064c9ecdb4ae09379ce0d) · **[GitHub Actions: PASS](https://github.com/siyuw4178-del/fmii-g2-reachability-lean/actions/runs/53117172589)** (Linux, 1 January 2027, 15 min 29 s).

## Start here

| Your goal | Where to start |
|---|---|
| Understand the mathematical claims and their assumptions | [Theorem map](THEOREMS.md) |
| Independently reproduce the formal checks | [Reproduction guide](REPRODUCE.md) |
| Inspect the exact audited declarations | [Audit.lean](Audit.lean) and [declaration list](checks/audited-declarations.txt) |
| Cite the checked source snapshot | [CITATION.cff](CITATION.cff) |
| Check provenance and integrity | [Source closure](checks/source-closure.csv), [SHA-256 manifest](SHA256SUMS), [build status](checks/BUILD_STATUS.md) |

## Mathematical setting and principal results

We study the local reachability index of nonnegative two-dimensional Fornasini–Marchesini II systems, with a zero initial separation line and triangular horizon i+j ≤ N. State graph edges have two colors. Input edges count as one step, and all same-channel, same-coordinate contributions must be combined. An isolated state is the entire support of an actual input response column. The dimension n counts physical states, not a virtual input origin.

Let ν be the maximum number of vertex-disjoint directed simple cycles and fvs the minimum size of a directed feedback vertex set. Class A imposes a directional antichain condition on rank-one strongly connected components; rank here is the rank of the cycle-count lattice. The strict class B is Class A with a literal single red input, weak connectivity, maximum total directed degree three, incoming and outgoing determinism in each color, outerplanarity of the physical state graph, and treewidth at most two **on the same graph**.

| Result | Evidence |
|---|---|
| Packing or feedback budget ≤ 1: index ≤ n; a red chain realizes n. | Finite original-graph Lean theorem. |
| Packing or feedback budget ≤ 2: index ≤ 200 n³, without Class A. | Finite original-graph Lean theorem. |
| Class A fixed-height support compression with an explicit parameter-dependent bound. | Finite original-graph Lean theorem under stated hypotheses. |
| Long-clock and strict pinned/sparse constructions, including a same-budget strict real-matrix product lower bound. | Finite Lean theorems; strict global assembly has explicit hypotheses. |
| Class A and strict B: log F(n) = (2^(-2/3) + o(1)) (n log n)^(2/3); fixed and growing parameter windows. | Paper-level asymptotic conclusions, supported by finite Lean results and separate mathematical proofs. **Not end-to-end kernel-checked.** |

See [THEOREMS.md](THEOREMS.md) for exact declaration names, file links, hypotheses, and the boundary of verified claims. The repository is an artifact for independent verification, not a claim of journal acceptance, and does not contain a final numbered journal manuscript.

## Quick reproducibility check

Requirements: Git, Python 3, elan, network access for the pinned public Lean/mathlib dependencies. Lean **4.19.0**, mathlib commit **c44e0c8ee63ca166450922a373c7409c5d26b00b**.

```sh
git clone https://github.com/siyuw4178-del/fmii-g2-reachability-lean.git
cd fmii-g2-reachability-lean
git checkout ac309dd61fb323c8053064c9ecdb4ae09379ce0d
python3 scripts/verify_source.py
lake exe cache get
lake build G2Project
lake env lean -DwarningAsError=true Audit.lean > audit.log 2>&1
python3 scripts/check_audit.py audit.log
```

Expected verified-snapshot output:

```text
PASS: 247 files; 232 local source modules with matching hashes
Build completed successfully.
PASS: 791 expected declarations; standard axioms only
```

234 project modules (232 proof sources plus G2 and Audit) were built from source. External Mathlib cache objects may be retrieved; no prebuilt project object files are tracked. The audit permits only propext, Classical.choice, Quot.sound, or no axioms. It rejects sorryAx and unlisted axioms. The documentation-only follow-up retains every proof source, configuration, and audit entry unchanged; its own manifest includes the added documentation files.

The mathematical scope is separate from CI status: the successful build verifies the actual finite declarations and their dependencies. It does not establish statements omitted from Lean, such as the prime-window asymptotics, all-group strict schedule, or unconditionally assembled sharp-limit theorem.

For exact commands on Linux and Windows and the checked run details, see [REPRODUCE.md](REPRODUCE.md).
