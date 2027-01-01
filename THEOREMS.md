# G2 theorem-to-declaration correspondence

This table documents principal verified results, not the complete list of declarations. A single module may audit several declarations; module and audit counts are not counts of independent mathematical discoveries. All graph results are in the original `ILR.Graph n` and `ILR.Inputs n m` support semantics unless the row explicitly says otherwise.

## Reviewer index (stable artifact labels, not manuscript theorem numbers)

The final manuscript has not yet been numbered. The labels below are stable reviewer navigation identifiers, not invented paper numbering. Use the exact Lean declaration types for verification; the longer tables below give the hypotheses and boundary.

| Artifact label | Claim or subproblem | Lean entry / file | Status |
|---|---|---|---|
| G2-R1 | Packing ≤1, same-channel witness ≤n | [PackingOne.lean](G2Jan01PackingOne.lean), `ILR.G2Jan01.packing_one_same_channel_n` | Verified finite universal bound |
| G2-R2 | Explicit sharp red-chain example | [PackingOneSharp.lean](G2Jan01PackingOneSharp.lean), `ILR.G2Jan01.red_chain_reachable_iff` | Verified finite example |
| G2-R3 | Arbitrary packing ≤2 cubic upper | [K2FinalGlobal.lean](G2Jan01K2FinalGlobal.lean), `ILR.G2Jan01.packing_two_locally_reachable_cubic` | Verified finite universal bound |
| G2-R4 | Arbitrary feedback ≤2 cubic upper | [K2FinalFVS.lean](G2Jan01K2FinalFVS.lean), `ILR.G2Jan01.fvs_two_locally_reachable_cubic` | Verified finite universal bound |
| G2-R5 | Class A uniform full-support upper | [W1FinalModel.lean](G2Jan01W1FinalModel.lean), `ILR.G2Jan01.W1.classA_locally_reachable_upper` | Verified finite bound, stated parameter conditions |
| G2-R6 | Long-clock same graph class and fixed budget | [W1SharedParameters.lean](G2Jan01W1SharedParameters.lean), `ILR.G2Jan01.W1.odd_prime_long_clock_shared_parameters` | Verified finite lower construction |
| G2-R7 | Strict single-red input and finite real matrix | [PinnedRealMatrix.lean](G2Jan01PinnedRealMatrix.lean), `ILR.G2Pinned.Design.Routing.matrixSystem_lri` | Verified finite construction |
| G2-R8 | Sparse physical graph, width-two certificate | [SparseTopologyFinal.lean](G2Jan01SparseTopologyFinal.lean), `ILR.G2Jan01.Sparse.connected_same_n_width_two` | Verified finite graph construction; topological paper gluing distinguished |
| G2-R9 | Strict joint restrictions, exact-n finite product lower | [StrictLongCentralPadMatrix.lean](G2Jan01StrictLongCentralPadMatrix.lean), `ILR.G2Jan01.Strict.LongCentral.exact_n_finite_product_lower` | Verified finite **conditional** assembly |
| G2-P1 | Sharp logarithmic constant and complete parameter-window conclusions | Finite results above plus prime selection, global schedule, and separate asymptotic paper proofs | Paper-level, not end-to-end formalized |

[Exact verified reference commit](https://github.com/siyuw4178-del/fmii-g2-reachability-lean/commit/ac309dd61fb323c8053064c9ecdb4ae09379ce0d) · [CI run](https://github.com/siyuw4178-del/fmii-g2-reachability-lean/actions/runs/53117172589) · [Reproduction commands](REPRODUCE.md).

## Uniform finite model and small packing

| Paper statement / model | Lean declarations | Scope |
|---|---|---|
| $n\ge1$; any original graph and input system with cycle packing at most one: every locally reachable state has an isolated witness of length at most $n$. | `ILR.G2Jan01.packing_one_same_channel_n`, `packing_one_locally_reachable_n`, `one_feedback_locally_reachable_n` | End-to-end same input channel, target and dimension; no Class A assumption. |
| Sharp lower example for $k=0,1$. | `ILR.G2Jan01.red_chain_reachable_iff`, `red_chain_packing` | Actual $n$-vertex pure-red chain, exact threshold; paper's extremal-function notation is not the theorem name. |
| $\nu\le2$ or $\mathrm{fvs}\le2$, arbitrary original graph: the local reachability index is at most $200n^3$. | `ILR.G2Jan01.cubic_packing_two_trace`, `packing_two_same_channel_cubic`, `packing_two_locally_reachable_cubic`, `fvs_two_same_channel_cubic`, `fvs_two_locally_reachable_cubic`, `deleted_acyclic_two_locally_reachable_cubic` | End-to-end: no Class A, SCC order, rank-two assumption, single-clock assumption, or restriction on the opponent paths. |
| W1 directional budget, $2k-1\le 2n/e$. | `ILR.G2Jan01.W1.canonical_direction_uniform` | On a primitive actual direction with eligible zero component and original packing bound, $\ell(u)T(u)\le (2n/(2k-1))^{2k-1}$. |
| W1 fixed-height support stability. | `ILR.G2Jan01.W1.actual_route_input_band_stable` | Real fixed route; both face signs; preserved input colour and two original coordinates, equal height and residues; explicit additive threshold $n(M+n+2n^2+1)+4n^2+1$. |
| W1 finite Class A upper bound, for $k\ge1$, $2k-1\le2n/e$, $n>0$. | `ILR.G2Jan01.W1.classA_support_upper`, `classA_locally_reachable_upper`, `classA_fvs_locally_reachable_upper`, `classA_deleted_acyclic_upper` | End-to-end uniform original full-support compression. Both coordinates do not increase and all input-column supports are preserved; bound $\lceil18n^5+2(2n/(2k-1))^{2k-1}\rceil$, using actual ClassA and packing/feedback definitions. These are finite theorems, not the paper's real asymptotic limit. |

Class A in the formal model is defined by `ILR.G2Jan01.W1.ClassA`: on an actual trace between distinct SCCs which are not rank two, when internal SCCs are acyclic, the simple-cycle vectors of the endpoint SCCs are parallel. The input graph does not treat the virtual input origin as a physical state or count virtual input edges as state cycles.

## Long-clock lower construction

`ILR.G2Jan01.LongClock.odd_prime_long_clock_same_n` in `G2Jan01LongClockSameN.lean` is a finite exact lower construction with:
- $m$ pairwise distinct odd prime moduli $p$; $d=2^e\ge2$, $D=d+1$; explicit historical bouquet `Shape` and `ClockBudget` constraints and $T<d$.
- Original graph, original inputs, and exact state budget $2d+1+2D+2+A+\sum(a+b+r)\le n$, with isolated one-step padding to **exactly n states**.
- For every natural horizon $N$, `IsReachableIn` if and only if $2(D+d\prod p)\le N$. True $\nu=\mathrm{fvs}=m+1$ and at most one cyclic rank-at-most-one SCC in the closed-walk formulation `RankOneScc`. In addition, `ILR.G2Jan01.W1.odd_prime_long_clock_shared_classA` in `G2Jan01W1LongClockClassA.lean` proves the same lower construction in the *identical* W1.ClassA predicate used by the finite upper theorem. `rankOne_closed_walk` and `same_rank_one_implies_classA` bridge the two definitions using actual closed walks and simple-cycle vectors.

The final shared-parameter theorem `ILR.G2Jan01.W1.odd_prime_long_clock_shared_parameters` (in `G2Jan01W1SharedParameters.lean`) retains the exact first-index equivalence and uses the very same `ClassA`, `PackingBound`, and `FeedbackBound` predicates as the upper bound, including minimal packing and feedback thresholds exactly $m+1$. The finite upper and lower theorems now use the same graph class and parameter definitions.

The theorem uses actual red/blue vertices, edges, inputs, masks and petal deletion. Selecting parameters from prime windows for all sufficiently large $n$, turning the finite construction into the lower extremal estimate, and the asymptotic comparison of the upper and lower bounds are paper arguments not claimed as complete Lean terminals.

## Strict pinned entry and sparse graph construction

| Paper line | Lean declarations | Scope |
|---|---|---|
| Exact strict single-red-entry construction $B_1=e_1$, $B_2=0$, real nonnegative matrices. | `ILR.G2Pinned.Design.Routing.matrixSystem_B1`, `matrixSystem_B2`, `matrixSystem_graph`, `matrixSystem_inputs`, `matrixSystem_cone_threshold`, `matrixSystem_lri`; `finite_prime_same_n` | Finite parameters and routing/safe private coverage; exact threshold $6+2P(\lfloor T/P\rfloor+1)$, actual one input and exact dimension after padding. |
| Deterministic offset choice and full physical graph after dropping unsuitable moduli. | `ILR.G2Pinned.Offsets.weighted_selection`; declarations in `G2Jan01PinnedChooseGraph`, `G2Jan01PinnedPrunedRouting`, `G2Jan01PinnedGraphClass`, `G2Jan01PinnedLogRetention` | Finite weighted loss bound, graph restriction without reindexing absolute spine depths, and genuine one-entry construction. |
| Simultaneous weak connectivity, state total degree at most three, and colour-determinism; width at most two. | `ILR.G2Jan01.Sparse.connected_same_n_width_two` in `G2Jan01SparseTopologyFinal` | Explicit finite graph of exactly $n$ states with `Restrained`, `WeaklyConnected`, `WidthTwoCertified` and genuine `IsReachableIn` upper/lower horizons. A tree of explicit bags of size at most three is certified, along with theta/fan edge-order certificates. Not a claim of arbitrary-input augmented graph treewidth two. |

The separate sparse and strict-pinned constructions do not imply their simultaneous intersection. The sparse paper's physical outerplanarity uses the explicit order/edge/bag certificates together with a paper topological gluing argument. Augmented input-source planarity is distinguished from physical state-graph outerplanarity. The formal sparse same-size theorem itself is not a theorem of an external topological embedding library.

## Asymptotic and publication boundary

The paper statements of sharpness for fixed (k\ge2), the growing subcritical (k) regime, and the W2 phase transition and sharp logarithmic constants depend on finite graph theorems plus prime supply, prime-window selection, asymptotic estimates, and optimization. The ordinary PNT/Abel steps, full real logarithmic extremal statements, and all simultaneous topology/input variants are not represented as completed end-to-end Lean declarations merely because the finite code builds. The independently rebuilt reference is commit ac309dd61fb323c8053064c9ecdb4ae09379ce0d (see REPRODUCE.md); it is not a substitute for peer review.
 
## Strict intersection (2027-01-01 additions)

The strict class simultaneously imposes Class A, a literal unique red entry (B1=e1, B2=0), weak connectivity of the physical state graph, physical in/out degree sum at most three, both incoming and outgoing uniqueness in each colour, and separate outer-boundary and treewidth certificates. This model is represented by ILR.G2Jan01.Strict.StrictSystemCertified.

| Verified finite result | Lean module / declaration | Precise scope |
|---|---|---|
| Original strict system inherited packing and feedback upper bounds | G2Jan01StrictCore, G2Jan01StrictChain | Real input column, graph support correspondence, k=0,1 exact chain and k=2 inherited cubic upper. |
| Actual serial diamond rails, exact physical word spectra, isolation, and topology | G2Jan01StrictDiamondWords, DiamondRail, DiamondPrefix, RailIsolation, RailProps, BridgeTrace, BridgeProps, OuterBridge | Every relevant true physical trace and explicit graph certificates, local prefix assumptions retained. |
| Revised actual shared-first-edge theta | G2Jan01StrictInjectThetaLabels, InjectThetaPhase, InjectThetaRoutes, InjectThetaLate, InjectThetaProps, InjectThetaBluePort, InjectThetaPrivateGuard | Actual vertex label injection, exact late balanced-window iff, actual laps and endpoint routes, physical degree/colour and independent polygon/width certificates, packing/FVS threshold one, private port and true V-height exclusion. |
| True shared I/O ladder and paid theta endpoint | G2Jan01StrictSharedLadderTrace, SharedLadderTopology, SharedLadderDegree, PaidSelectorTarget | Every actual I/O cross trace chooses one earlier real blue rung; noncrossing ordering from monotone rungs; vacant blue-slot physical matching. Paid-selector target iff nonzero residue under explicit true covering, safety, and residual cone premises. |
| Short clock and mask global finite threshold | ILR.G2Jan01.Strict.ClockMask.exact_whole_threshold | Actual original whole graph, all horizons, under explicit right-branch prefix, early witness and target residue predicates. |
| Exact-n real matrix strict product lower | ILR.G2Jan01.Strict.LongCentral.exact_n_finite_product_lower (G2Jan01StrictLongCentralPadMatrix) | Same n actual real nonnegative FM-II system, one red input, guaranteed local reachability and strict-class certificates, with LRI at least 2(d+1+d product(qs)). Explicit premises: finite budget, true central extension and permissible blue attachments, pairwise coprime positive moduli and invertible slopes/d, OwnedPhase, RightAllIsolated, OutsideRankTwo, Restrained, OuterPolygonCertified, WidthTwoCertified. The private red padding tail and central state witnesses are genuine, not added to the right-side assumption. |

The prior separate pinned and sparse constructions alone do not imply their simultaneous intersection. The new strict intersection paper proofs supply the specific shared-a selector schedule, all-group auxiliary and module-state isolation, actual global attachment certificates, and same-budget prime selection. The Lean modules cover rigorous finite components and conditional original-matrix assembly. The concrete global right attachment premises and ordinary prime-number/Abel/Hall/asymptotic optimization have not been discharged by an unconditional Lean terminal for the sharp asymptotic constant. This distinction applies to both independent sharp-constant paper constructions.
