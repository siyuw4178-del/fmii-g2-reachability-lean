# Local reachability of restricted positive 2-D systems (G2)

Lean 4 companion source for the second FM-II manuscript. The G2 line concerns packing-constrained graphs, the rank-one SCC antichain condition (Class A), strict one-entry input constructions, sparse topology constructions, and their strict intersection. This repository is a proof-artifact snapshot, not a claim of journal acceptance or that every paper argument has a machine-checked counterpart.

## Build and independently check

Requirements: Git, a network connection for the pinned public Lean/mathlib dependencies, Python 3, and elan (the Lean toolchain manager). The `lean-toolchain` is Lean **4.19.0** (commit `6caaee842e94`); the dependency manifest pins mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and its transitive package revisions.

From the root of a fresh checkout:

```sh
python3 scripts/verify_source.py
lake exe cache get
lake build G2Project
lake env lean Audit.lean > audit.log 2>&1
python3 scripts/check_audit.py audit.log
```

On Windows PowerShell, `python` may be the Python 3 command. Capture the audit output with `lake env lean Audit.lean 2>&1 | Tee-Object audit.log`, then run `python scripts/check_audit.py audit.log`. The checker accepts UTF-8 and UTF-16 PowerShell output. A successful build is not sufficient by itself: the final audit must report every declaration in `checks/audited-declarations.txt`, with no axioms beyond the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. `sorryAx` and unlisted axioms are rejected.

The included GitHub Actions workflow checks the same entry point on a clean Linux runner when dispatched. External mathlib caches may be fetched; **this project's source modules** are still built locally. No project `.olean` files, compiler cache, or private local-machine logs are tracked in this source closure.

## Layout and scope

- `G2.lean`: aggregate of verified G2 modules, with transitive local dependencies.
- `Audit.lean`: explicit `#print axioms` statements for the audited declarations in the closure.
- `G2Jan01*.lean`: new G2 finite, original-graph results; exact source bytes from the independent local verification archive.
- `G2W2*.lean`, `G2Gate.lean`: necessary historical verified G2 source results.
- `ILR/`, `ILRMathlib/`, and a few shared auxiliary graph modules: direct source dependency closure only.
- `checks/source-closure.csv`: module names, relative paths, source SHA-256, role, local imports, and the independently recorded receipt digest for each new module. Raw receipts are deliberately excluded because they contain absolute workstation paths.
- `checks/external-imports.txt`: the directly imported external Lean and mathlib module names; their repositories and revisions are defined by the toolchain and lockfile.
- [THEOREMS.md](THEOREMS.md): exact model assumptions and principal declaration names, together with the boundary between machine-checked finite statements and paper-only asymptotic steps.
- `SHA256SUMS`: source and documentation integrity manifest, checked by the script.

The original semantics are nonnegative 2-D FM-II support graphs: input edges count as one step, red/blue inputs at the same channel and coordinate are combined, and a target is reachable in isolation only if it is the entire support of that actual input column. `ILRMathlib.RealMatrixBridge` connects the support criterion to the literal nonnegative matrix model. The theorem table distinguishes direct original-graph results from the finite construction, real-matrix bridge, integer-to-real asymptotic, and topological claims.

## Verification status

This expanded snapshot contains 232 dependency-closed proof source modules, plus the G2 aggregate and Audit (234 Lean modules in all). The previous 183 proof modules retain their exact source bytes. The 49 strict-intersection additions correspond to genuine local exit-zero receipts and 196 direct declaration audits; Audit now covers 791 distinct declarations. The expanded snapshot passed a fresh local source-only reproduction: **234/234** Lean invocations and **791/791** independent Audit declaration checks, reusing only external Mathlib/dependency objects. No previously compiled project object was reused. The fresh Audit log SHA-256 is a2a9b3564d7ac9ce98c74a9cecb9a42b4b92b1fe35c63f74dd40688f69427d58. No new GitHub Actions outcome is asserted until the hosted run is checked. See checks/BUILD_STATUS.md.

The strict-intersection additions certify actual local graph components, separate noncrossing convex-order and explicit width-two certificates, and conditional exact-n finite product lower bounds for the original real matrix model. The full numerical sharp constant, global shared selector schedule and unconditional all-state isolation are still paper-level steps; the finite Lean build must not be represented as an end-to-end mechanization of that asymptotic statement.
