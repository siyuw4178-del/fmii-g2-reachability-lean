# G2: structural local reachability bounds for positive 2D FM-II systems

Private working repository for Siyu Wang's second paper. This repository is separate from the [first-paper artifact](https://github.com/siyuw4178-del/fmii-reachability-lean).

## Scope

- Cycle-packing and feedback-vertex-set restrictions, including the cubic bound for packing or feedback vertex set at most two, without a rank-one antichain assumption.
- The restricted class A: sharp growth and the small-parameter and critical packing regimes.
- Separate sharp lower-bound constructions for strict single-red input and sparse physical state graphs. No assertion about their intersection is made.

## Reproducibility status (2027-01-01)

Local Lean 4.19.0 verification has passed the finite global cubic upper bound (200 n³, n > 0), the general class-A finite upper bound, and finite construction interfaces. Independent red-team checks of the general-k paper proof and a standalone dependency closure are in progress. The analytic asymptotics (including prime selection and prime number theorem estimates) and the geometric outerplanarity argument are paper proofs, not claims of end-to-end Lean formalization. The augmented input graph must not be conflated with the physical state graph.

The verified source closure, version-pinned build configuration, and declaration/axiom audit will be committed after dependency and scope checks. No clean build of this newly created repository has been asserted yet. This is an unpublished working artifact, not a public release.
