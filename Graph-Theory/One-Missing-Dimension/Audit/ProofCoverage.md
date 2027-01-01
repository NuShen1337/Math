# Paper proof coverage

The [paper](../paper.pdf) answers the two questions on [page 28 of *Quantum Homomorphisms*](https://arxiv.org/pdf/1212.1724#page=28). The original graph in [C.3](../paper.pdf#page=15) has irrational projective rank, so no finite representation attains its value. The second graph there has a rational unattained value. The separate question in [Section 16 of Ganz's preprint](https://hexagonmath.org/pdf/2612.09426v1#page=51) is the subject of [F.1](../paper.pdf#page=18). The proof finishes in [Appendix H](../paper.pdf#page=27).

The 32 numbered results in Appendices A to H have Lean counterparts. The transfer of Turing degree in [E.2](../paper.pdf#page=18) is unconditional. Only [E.3](../paper.pdf#page=18) has the two explicit external hypotheses from Boundary Domains II. The [proof guide](../paper.pdf#page=27) summarizes the checks.

## A. Projective packing at fixed rank

| Paper result | Scope of the formal result | Lean counterparts |
| --- | --- | --- |
| [A.1](../paper.pdf#page=4), [Figure 1](../paper.pdf#page=5) | Finite optima and bounds, with zero ranks allowed in a packing. The pentagon, its added chord and the tilted line are tested in [CheckNonvacuity](CheckNonvacuity.lean). | [`PackingToRank.dim_le_packingRank`](../Theoretical/Packing.lean#L635)<br>[`PackingToRank.packingRank_le`](../Theoretical/Packing.lean#L551)<br>[`PackingToRank.rankDimension_spec`](../Theoretical/Packing.lean#L588)<br>[`PackingToRank.xiF_eq_sInf`](../Theoretical/Packing.lean#L611)<br>[`PackingToRank.attained_iff_minimum`](../Theoretical/Packing.lean#L623) |
| [A.2](../paper.pdf#page=4) | Integer feasibility allows r = m = 0. A positive rank forces a positive residual dimension. The recovery includes the unused orthogonal complement. | [`PackingToRank.add_unused`](../Theoretical/Packing.lean#L476)<br>[`PackingToRank.packing_of_representation`](../Theoretical/Packing.lean#L508)<br>[`PackingToRank.representation_of_packing`](../Theoretical/Packing.lean#L369)<br>[`PackingToRank.transfer_iff_packing`](../Paper/PackingToRank.lean#L25)<br>[`PackingToRank.rankDimension_transfer`](../Paper/PackingToRank.lean#L52) |
| [A.3](../paper.pdf#page=5) | The value is the number of input vertices plus the reciprocal of the packing supremum. Finite attainment is equivalent in both directions. | [`PackingToRank.xiF_transfer`](../Paper/PackingToRank.lean#L76)<br>[`PackingToRank.attained_transfer_iff`](../Paper/PackingToRank.lean#L95)<br>[`PackingToRank.irrational_transfer_iff`](../Paper/PackingToRank.lean#L109) |

## B. The eleven-axis construction and its matrix costs

| Paper result | Scope of the formal result | Lean counterparts |
| --- | --- | --- |
| [B.1](../paper.pdf#page=6) | At zero tolerance the graph from Boundary Domains II has 11Q vertices. Repetition gives the inequality at all dimensions. | [`PackingToRank.compile_packing`](../Theoretical/Packing.lean#L681)<br>[`PackingToRank.packingRank_multiple`](../Theoretical/Packing.lean#L840)<br>[`PackingToRank.compile_numerator`](../Theoretical/Packing.lean#L862) |
| [B.2](../paper.pdf#page=6) | Five positive contractions attain the rounded trace bound. Each can be written as a unitary defect. | [`PackingToRank.effect_as_defect`](../Theoretical/Packing.lean#L731)<br>[`PackingToRank.five_defects`](../Theoretical/Packing.lean#L758) |
| [B.3](../paper.pdf#page=7) | The spectral argument only needs negativity below the smaller root. The second root also lies in the interval. The seven-matrix cost is checked including dimension zero. | [`PackingToRank.quadratic_lower`](../Theoretical/Packing.lean#L978)<br>[`PackingToRank.quadratic_witness`](../Theoretical/Packing.lean#L996)<br>[`PackingToRank.seven_charge`](../Theoretical/Packing.lean#L1078)<br>[`PackingToRank.seven_minimum`](../Paper/PackingToRank.lean#L124) |
| [B.4](../paper.pdf#page=7) | Exact packing on multiples of eleven, an upper bound at every positive dimension and the packing supremum. | [`PackingToRank.quadratic_packing`](../Paper/PackingToRank.lean#L143)<br>[`PackingToRank.irrational_profile`](../Paper/PackingToRank.lean#L152) |
| [B.5](../paper.pdf#page=8) | The projective rank is irrational. Every finite representation costs strictly more and some representation comes within each positive error. | [`PackingToRank.irrational_example`](../Paper/PackingToRank.lean#L236)<br>[`PackingToRank.approximate`](../Paper/PackingToRank.lean#L229)<br>[`PackingToRank.counterexample`](../Paper/PackingToRank.lean#L248) |
| [B.6](../paper.pdf#page=8) | For a real algebraic input in [2,3) one obtains the exact ceiling profile. The conclusion for arbitrary nonnegative algebraic inputs in E.1 concerns the endpoint. | [`PackingToRank.shared_price_exact`](../Theoretical/Packing.lean#L817)<br>[`PackingToRank.compile_ceiling`](../Theoretical/Packing.lean#L887)<br>[`PackingToRank.algebraic_ceiling`](../Theoretical/Packing.lean#L904) |
| [B.7](../paper.pdf#page=8) | The determinant obstruction and the cyclic shift give exactly one lost rank in every positive dimension. | [`PackingToRank.no_torsion_half`](../Theoretical/Packing.lean#L1094)<br>[`PackingToRank.twist_obstruction`](../Theoretical/Packing.lean#L1128)<br>[`PackingToRank.twist_witness`](../Theoretical/Packing.lean#L1251)<br>[`PackingToRank.twist_minimum`](../Theoretical/Packing.lean#L1319) |
| [B.8](../paper.pdf#page=9) | The packing endpoint is an integer and no positive order realizes it. Rational nonattainment transfers to the graph on 22R+1 vertices. | [`PackingToRank.rational_packing`](../Paper/PackingToRank.lean#L498)<br>[`PackingToRank.rational_unattained`](../Paper/PackingToRank.lean#L509) |

## C. Two graphs specified by fifteen axes

| Paper result | Scope of the formal result | Lean counterparts |
| --- | --- | --- |
| [Axes](../paper.pdf#page=9), [Wiring](../paper.pdf#page=10) | The record and sign supports, directed copies, reference pairs and separate identity paths are fixed in the statement layer. A control occurrence and a vertex of the weighted graph are different objects. | [`Fifteen.Formula.dst_inj`](../Statement/Wiring.lean#L55)<br>[`Fifteen.Formula.src_lt`](../Statement/Wiring.lean#L65)<br>[`Fifteen.DeckEdge.ne`](../Statement/Fifteen.lean#L28)<br>[`Fifteen.Edge.ne`](../Statement/Fifteen.lean#L38) |
| [Multiplicities](../paper.pdf#page=10) | Independent copies of a label collapse to their span. Adjacent spans stay orthogonal. Weight multiplicities give the exact size of the simple graph. | [`Fifteen.Assignment.collapse`](../Theoretical/Clones.lean#L70)<br>[`Fifteen.weighted_iff`](../Theoretical/Clones.lean#L132)<br>[`Fifteen.labels_card`](../Theoretical/Clones.lean#L145)<br>[`Fifteen.stubs_card`](../Theoretical/Clones.lean#L151)<br>[`Fifteen.vertex_card`](../Theoretical/Clones.lean#L156) |
| [C.1](../paper.pdf#page=11) | For every dimension d ≥ 0 and every strict penalty B > 15 times the total weight times 114179, one graph satisfies the exact packing equation. A minimizing tuple exists. | [`Fifteen.minimum`](../Theoretical/Scoring.lean#L19)<br>[`Fifteen.weighted_lower`](../Theoretical/Scoring.lean#L82)<br>[`Fifteen.ceiling_of_valid`](../Theoretical/Scoring.lean#L89)<br>[`Fifteen.compile`](../Theoretical/Scoring.lean#L105)<br>[`Fifteen.exact_profile`](../Paper/SpecifiedGraphs.lean#L14) |
| [Reader vectors](../paper.pdf#page=11) | Every reader can be installed with the prescribed unitary. The integer columns serve all dimensions. | [`Fifteen.col_nonzero`](../Theoretical/Vectors.lean#L44)<br>[`Fifteen.col_pair`](../Theoretical/Vectors.lean#L47)<br>[`Fifteen.col_cross`](../Theoretical/Vectors.lean#L51)<br>[`Fifteen.Frame.install_output`](../Theoretical/Vectors.lean#L146)<br>[`Fifteen.Frame.compatible`](../Theoretical/Vectors.lean#L155) |
| [C.2](../paper.pdf#page=11) | Signs vanish outside the four answer spaces. The two paths use five and three changes, then one final change. The coefficients 2, 18, 4 and 30 also imply the original 4, 36, 8 and 44. | [`Fifteen.Reader.swap`](../Theoretical/Panel.lean#L190)<br>[`Fifteen.Reader.anti`](../Theoretical/Reader.lean#L20)<br>[`Fifteen.Reader.comm`](../Theoretical/Reader.lean#L38)<br>[`Fifteen.Reader.projector`](../Theoretical/ReaderBounds.lean#L63)<br>[`Fifteen.Reader.original_bounds`](../Theoretical/ReaderBounds.lean#L79) |
| [Common domain](../paper.pdf#page=12) | A single domain of codimension at most 24δ works for both signs. A full reader gives equality of both graphs. The proof allows 46δ for comparing axes. | [`Fifteen.Reader.good`](../Theoretical/Reader.lean#L96)<br>[`Fifteen.Reader.axis_bound`](../Theoretical/Reader.lean#L113)<br>[`Fifteen.Reader.exact_reader`](../Theoretical/ReaderBounds.lean#L145) |
| [Repair](../paper.pdf#page=12) | The simultaneous repair costs 93δ per axis. Extending the surviving isometry gives one unitary for both output signs with directed loss at most 235δ. | [`Fifteen.Compatible.balanced`](../Theoretical/Deck.lean#L121)<br>[`Fifteen.repair`](../Theoretical/Coordinates.lean#L191)<br>[`Fifteen.Frame.extend`](../Theoretical/Outputs.lean#L119)<br>[`Fifteen.Reader.read`](../Theoretical/Outputs.lean#L144)<br>[`Fifteen.Compatible.decode`](../Theoretical/Deck.lean#L134) |
| [References and copies](../paper.pdf#page=13) | A private test loses at most 1488δ before its equations. References and copies are compared in their installation directions. Reversal uses the inverse of the same unitary. | [`Fifteen.Readings.start`](../Theoretical/Calibration.lean#L107)<br>[`Fifteen.Readings.triangle`](../Theoretical/Calibration.lean#L121)<br>[`Fifteen.Readings.reference`](../Theoretical/Calibration.lean#L171)<br>[`Fifteen.Readings.copy`](../Theoretical/Calibration.lean#L188)<br>[`Fifteen.Readings.replica`](../Theoretical/Calibration.lean#L225) |
| [The upper bound](../paper.pdf#page=13) | The sign space uses selected endpoints. The record uses all steps. A single tuple works simultaneously in the data inequality for every expression. | [`Fifteen.Formula.kernel_iff`](../Theoretical/Trajectories.lean#L155)<br>[`Fifteen.Formula.into_records`](../Theoretical/Trajectories.lean#L167)<br>[`Fifteen.Readings.sign`](../Theoretical/Charges.lean#L55)<br>[`Fifteen.Readings.data`](../Theoretical/Charges.lean#L86)<br>[`Fifteen.common_tuple`](../Theoretical/Charges.lean#L109) |
| [Proof of C.1](../paper.pdf#page=14) | A positive control deficit has a strict penalty. Conversely each exact tuple gives the required private frames and data dimensions. | [`Fifteen.Assignment.penalized`](../Theoretical/Scoring.lean#L49)<br>[`Fifteen.strict_charge`](../Theoretical/Scoring.lean#L98)<br>[`Fifteen.Frame.realize`](../Theoretical/TestSpaces.lean#L164)<br>[`Fifteen.Assignment.saturated`](../Theoretical/Scoring.lean#L71) |
| [Counts](../paper.pdf#page=14) | The word evaluations give the two original matrix costs. The formal counts include directed copies, control occurrences, penalty bounds and graph orders. | [`Fifteen.seven_equivalence`](../Theoretical/Objectives.lean#L37)<br>[`Fifteen.twist_equivalence`](../Theoretical/Objectives.lean#L52)<br>[`Fifteen.constants`](../Paper/SpecifiedGraphs.lean#L19)<br>[`Fifteen.order_G`](../Theoretical/Counts.lean#L67)<br>[`Fifteen.order_C`](../Theoretical/Counts.lean#L70) |
| [C.3](../paper.pdf#page=15) | Both graphs are specified before optimization. The identities at multiples of fifteen imply all-dimension inequalities, the endpoint values and nonattainment. | [`Fifteen.specified_graph`](../Paper/SpecifiedGraphs.lean#L123)<br>[`Fifteen.specified_twist`](../Paper/SpecifiedGraphs.lean#L141) |

## D. The rank and dimension needed for approximation

| Paper result | Scope of the formal result | Lean counterparts |
| --- | --- | --- |
| [D.1](../paper.pdf#page=15) | The least rank and least dimension are separate minima. For an approximation of positive rank with error at most one, the residual dimension is at most twice the rank. | [`PackingToRank.rankBudget_spec`](../Paper/PackingToRank.lean#L288)<br>[`PackingToRank.dimBudget_spec`](../Paper/PackingToRank.lean#L295)<br>[`PackingToRank.rankBudget_le_dimBudget`](../Paper/PackingToRank.lean#L304)<br>[`PackingToRank.transfer_gap`](../Paper/PackingToRank.lean#L310)<br>[`PackingToRank.transfer_residual_le`](../Paper/PackingToRank.lean#L327)<br>[`PackingToRank.dimBudget_of_loss`](../Paper/PackingToRank.lean#L350) |
| [D.2](../paper.pdf#page=16) | A persistent loss of at least one and a loss of at most 2w at multiples of w give reciprocal bounds with upper coefficient 4w. | [`PackingToRank.reciprocal_scale_at`](../Paper/PackingToRank.lean#L402)<br>[`PackingToRank.reciprocal_scale`](../Paper/PackingToRank.lean#L424) |
| [D.3](../paper.pdf#page=16) | The quadratic irrationality estimate applies to every feasible rank, independently of the graph construction. | [`PackingToRank.quadratic_separation`](../Theoretical/Packing.lean#L1365) |
| [D.4](../paper.pdf#page=16) | The negative Pell equation supplies denominators between N and 7N with a one-sided ceiling estimate. | [`PackingToRank.pell_window`](../Theoretical/Packing.lean#L1382)<br>[`PackingToRank.ceiling_window`](../Theoretical/Packing.lean#L1395) |
| [D.5](../paper.pdf#page=16) | For the quadratic ceiling at multiples of w the upper coefficient is 56w. All the displayed estimates hold on the full interval 0 < ε ≤ 1. | [`PackingToRank.quadratic_scale_at`](../Paper/PackingToRank.lean#L433)<br>[`PackingToRank.quadratic_scale`](../Paper/PackingToRank.lean#L483)<br>[`PackingToRank.quadratic_budgets`](../Paper/PackingToRank.lean#L548) |
| [D.2](../paper.pdf#page=16), [D.5](../paper.pdf#page=16) | Specializing w to 15 gives upper coefficients 60 and 840, each multiplied by the square of the corresponding input order plus one. | [`Fifteen.bounds_C`](../Paper/SpecifiedRates.lean#L51)<br>[`Fifteen.bounds_G`](../Paper/SpecifiedRates.lean#L45) |
| [D.6](../paper.pdf#page=17) | The packing profiles and the suprema add under disjoint union, by passing to common multiples of the two dimensions. | [`PackingToRank.packingRank_union`](../Theoretical/Packing.lean#L1443)<br>[`PackingToRank.packingNumber_union`](../Theoretical/Packing.lean#L1457) |
| [D.7](../paper.pdf#page=17) | Clique padding gives equal orders and equal irrational projective ranks with different approximation rates. Both widths have separate proofs. | [`PackingToRank.clique_padding`](../Theoretical/Packing.lean#L1470)<br>[`PackingToRank.two_speeds`](../Paper/PackingToRank.lean#L561)<br>[`Fifteen.padding_rank`](../Paper/SpecifiedRates.lean#L10)<br>[`Fifteen.same_size`](../Paper/SpecifiedRates.lean#L68)<br>[`Fifteen.fast_profile`](../Paper/SpecifiedRates.lean#L79)<br>[`Fifteen.different_budgets`](../Paper/SpecifiedRates.lean#L85) |

## E. Algebraic degrees and a noncomputable value

| Paper result | Scope of the formal result | Lean counterparts |
| --- | --- | --- |
| [E.1](../paper.pdf#page=17) | The fractional linear transform preserves the generated field. The degree example uses the positive real root of X^k − 2. The short proof takes the algebraic input √2 directly. | [`PackingToRank.algebraic_family`](../Paper/PackingToRank.lean#L184)<br>[`PackingToRank.algebraic_field`](../Paper/PackingToRank.lean#L611)<br>[`PackingToRank.every_degree`](../Paper/PackingToRank.lean#L624)<br>[`PackingToRank.prescribed_degree`](../Paper/PackingToRank.lean#L632)<br>[`PackingToRank.sqrt_two_example`](../Paper/PackingToRank.lean#L210) |
| [E.2](../paper.pdf#page=18) | At a positive real the two strict rational cuts of the reciprocal can be enumerated from those of the original value. Translation by the number of input vertices also preserves the computing oracles. | [`PackingToRank.reads_inv`](../Paper/Computability.lean#L18)<br>[`PackingToRank.reads_add_nat`](../Paper/Computability.lean#L43)<br>[`PackingToRank.transfer_degree`](../Paper/Computability.lean#L54) |
| [E.3](../paper.pdf#page=18) | Conditional on the two inputs below, one finite graph has projective rank of Turing degree 0′. Both conversions are explicit, both denominators have positive lower bounds, and computability without an oracle is ruled out. | [`PackingToRank.halting_rank`](../Paper/Computability.lean#L63)<br>[Discount.complementary_gaps](../../../Boundary-Domains/Paper/Inverse/ContestSeries/ComplementaryGaps.lean#L16) |

## F. One sequence of ranks in several models

| Paper result | Scope of the formal result | Lean counterparts |
| --- | --- | --- |
| [F.1](../paper.pdf#page=18) | A single witness with 6489 vertices and 5,257,050 edges. The result gives an example. It does not quantify over all rational unattained graphs. | [`TreeRank.section16`](../Paper/TreeRank.lean#L156)<br>[`TreeRank.same_ranks`](../Paper/TreeRank.lean#L166)<br>[`TreeRank.Binary.simultaneous`](../Paper/TreeRank.lean#L140) |
| [Selected ranks](../paper.pdf#page=18) | The first two pairs of ranks and dimensions are also checked in [CheckNonvacuity](CheckNonvacuity.lean). The general error is 8/(1118r) at the selected minima and at least 1/(1118r) everywhere. | [`TreeRank.common_grows`](../Paper/FiniteBounds.lean#L30)<br>[`TreeRank.rational_value`](../Paper/FiniteBounds.lean#L151)<br>[`TreeRank.inverse_loss`](../Paper/FiniteBounds.lean#L155)<br>[`TreeRank.limit`](../Paper/FiniteBounds.lean#L164)<br>[`TreeRank.gap`](../Paper/FiniteBounds.lean#L172) |
| [F.2](../paper.pdf#page=19), [Figure 2](../paper.pdf#page=19) | Factor a fitting matrix through its column space. In the reverse direction the rank can only decrease. Adding private blocks preserves self-adjointness. | [`TreeRank.Fit.algebraic`](../Theoretical/Models.lean#L324)<br>[`TreeRank.Algebraic.fit`](../Theoretical/Models.lean#L388)<br>[`TreeRank.Proj.algebraic`](../Theoretical/Models.lean#L276)<br>[`TreeRank.upper`](../Theoretical/Transfer.lean#L278) |
| [F.3](../paper.pdf#page=20) | Extract the residual subspace and bound the deficit of each clique. Only at equality do we restrict the vertex maps to a perfect packing. | [`TreeRank.extract`](../Theoretical/Transfer.lean#L124)<br>[`TreeRank.restrict_perfect`](../Theoretical/Transfer.lean#L67)<br>[`TreeRank.lower`](../Theoretical/Transfer.lean#L183)<br>[`TreeRank.Binary.minimal_budget`](../Paper/FiniteBounds.lean#L109) |

## G. A shift on a finite binary tree

| Paper result | Scope of the formal result | Lean counterparts |
| --- | --- | --- |
| [G.1](../paper.pdf#page=21) | The local commutation identity propagates to powers. Exact partition forces repeated halving of the dimension. | [`TreeRank.Shift.power`](../Theoretical/Shift.lean#L37)<br>[`TreeRank.Shift.halving`](../Theoretical/Shift.lean#L111)<br>[`TreeRank.no_halving`](../Theoretical/Shift.lean#L120)<br>[`TreeRank.Shift.impossible`](../Theoretical/Shift.lean#L128) |
| [Figure 3](../paper.pdf#page=22) | Trees include the empty word. Prefix extension, the two involutions and the missing root give the finite matrices, including depth zero. | [`TreeRank.Reflect.factors`](../Theoretical/Witness.lean#L275)<br>[`TreeRank.Tree.card`](../Theoretical/Witness.lean#L357)<br>[`TreeRank.Tree.loss`](../Theoretical/Witness.lean#L502)<br>[`TreeRank.Tree.good`](../Theoretical/Witness.lean#L529) |
| [Sign equations](../paper.pdf#page=22), [G.2](../paper.pdf#page=23) | The eight letters and the controlled comparison enforce the restricted commutation equation. The first doubling preserves the two branch images. | [`TreeRank.local_relation`](../Theoretical/Shift.lean#L279)<br>[`TreeRank.Binary.local_commute`](../Theoretical/Shift.lean#L344)<br>[`TreeRank.Binary.produces_shift`](../Theoretical/Shift.lean#L361)<br>[`TreeRank.Binary.Seed.Good.witness`](../Theoretical/Witness.lean#L211) |
| [Two doublings](../paper.pdf#page=24) | Conjugacy is recovered from six commuting products. The two further lifts work simultaneously for all equations. | [`TreeRank.System.recover`](../Theoretical/Conjugacy.lean#L108)<br>[`TreeRank.Split.witness`](../Theoretical/Conjugacy.lean#L169)<br>[`TreeRank.Six.witness`](../Theoretical/Conjugacy.lean#L247)<br>[`TreeRank.compile_witness`](../Theoretical/Conjugacy.lean#L256) |

## H. The graph of constraints and its exact minima

| Paper result | Scope of the formal result | Lean counterparts |
| --- | --- | --- |
| [H.1](../paper.pdf#page=25) | Conflict edges enforce the row truth tables. The three doublings give a deficit of eight over each field in which 2 is invertible. | [`TreeRank.Script.decode`](../Theoretical/Events.lean#L331)<br>[`TreeRank.Binary.obstructed`](../Theoretical/Shift.lean#L391)<br>[`TreeRank.assembled_rank`](../Theoretical/Events.lean#L463)<br>[`TreeRank.Binary.packing`](../Theoretical/Witness.lean#L584) |
| [Edge count](../paper.pdf#page=25) | Incidences count repeated inputs only once. The executable neighbor list is proved equivalent to adjacency. | [`TreeRank.Script.candidates_spec`](../Paper/EdgeCount.lean#L34)<br>[`TreeRank.Counts.tally`](../Paper/EdgeCount.lean#L170)<br>[`TreeRank.Binary.conflict_edges`](../Paper/EdgeCount.lean#L261)<br>[`TreeRank.Binary.graph_edges`](../Paper/EdgeCount.lean#L268) |
| [H.2](../paper.pdf#page=25) | Near-full cells suffice for the parity estimate. It holds even for nonsymmetric idempotents. The fraction 59/65961 is a lower bound on the excess over 3244 in characteristic two. | [`TreeRank.Script.incidence`](../Theoretical/Parity.lean#L132)<br>[`TreeRank.System.parity`](../Theoretical/Parity.lean#L295)<br>[`TreeRank.Binary.char_two_bound`](../Theoretical/Parity.lean#L313)<br>[`TreeRank.Binary.char_two_gap`](../Paper/FiniteBounds.lean#L267) |
| [H.3](../paper.pdf#page=26) | The complex calculation needs just a threshold crossing. It gives the exact residual minimum without asserting the exact packing maximum at that dimension. | [`TreeRank.Binary.bd_table`](../Paper/TreeRank.lean#L17)<br>[`TreeRank.Binary.bd_strict`](../Paper/TreeRank.lean#L43)<br>[`TreeRank.Binary.bd_endpoint`](../Paper/TreeRank.lean#L55)<br>[`TreeRank.Binary.bd_budget`](../Paper/TreeRank.lean#L82)<br>[`TreeRank.Binary.bd_gap`](../Paper/TreeRank.lean#L103) |
| [Proof of F.1](../paper.pdf#page=27) | Sharpness uses the least actual matrix rank. The fieldwise infimum includes characteristic two, while the fixed-field equality excludes it. | [`TreeRank.Binary.projective_at`](../Paper/FiniteBounds.lean#L115)<br>[`TreeRank.Binary.fitting_at`](../Paper/FiniteBounds.lean#L127)<br>[`TreeRank.Binary.all_sharp`](../Paper/FiniteBounds.lean#L243)<br>[`TreeRank.Binary.across_eq`](../Paper/FiniteBounds.lean#L258) |

## Models and external hypotheses

[Statement/ProjectiveRank.lean](../Statement/ProjectiveRank.lean) uses finite orthogonal projections and positive denominators. [Statement/CommonRanks.lean](../Statement/CommonRanks.lean) defines the fitting matrix by its diagonal blocks and its zero blocks on distinct nonadjacent pairs. In F.1 the fitting graph is the complement of the graph used for projections. The order of the graph and the rank sequence are fixed before the field is chosen. The fixed-field formula excludes characteristic two. The union over all fields includes it.

The [binary construction](../Statement/Binary.lean) fixes the conflict graph before the depth of the tree is chosen. The [fifteen-axis construction](../Statement/Fifteen.lean) takes expressions of at most twelve steps, with the identity steps counted separately. The equalities at multiples of eleven and fifteen need not specify the maximum at every other dimension.

Corollary E.3 invokes [Boundary Domains II, Theorem 28.1](../../../Boundary-Domains/II/paper.pdf#page=61). Its two input propositions occur as arguments of the theorem.

| Input | Use in the companion result |
| --- | --- |
| [Factor.SiegelFourSquares](../../../Boundary-Domains/Statement/Inverse/ScalarExtension/SquareCitation.lean#L15) | Siegel's four-square theorem over number fields, used in the graph construction. |
| [Effective.MIPHalting](../../../Boundary-Domains/Statement/Foundations/GameCoding/LiteratureGames.lean#L24) | The finite game associated with a halting question, from Ji, Natarajan, Vidick, Wright and Yuen, Theorem 12.6. |

Neither proposition is added as a Lean axiom. The proof of E.2 and the proof of F.1 are checked separately for independence from the construction in Theorem 28.1.

## Library dependencies and scope

The project builds the required modules of [Boundary Domains](../../../Boundary-Domains/) from the same checkout. For the matching statements in the companion volumes see [I](../../../Boundary-Domains/I/paper.pdf), [II](../../../Boundary-Domains/II/paper.pdf) and the [BD proof index](../../../Boundary-Domains/Audit/ProofCoverage.md).

- The zero-tolerance packing maximum is the complex specialization of `BoundaryDomains.peakRank`. The complex argument for Theorem F.1 uses `Fits.le_peakRank` and the transfer. Its proof does not invoke either irrational example or the eleven-axis compilation theorem.
- The eleven-axis construction uses [II, Corollary 17.4](../../../Boundary-Domains/II/paper.pdf#page=31) through `BoundaryDomains.Compiler.compiled_endpoints`. The five contractions come from [II, Lemma 30.1](../../../Boundary-Domains/II/paper.pdf#page=67). [II, Theorem 4.2](../../../Boundary-Domains/II/paper.pdf#page=7) supplies `BoundaryDomains.Program.shared_cost` for the algebraic family, including √2. The complex statement suffices here.
- The fifteen-axis result reuses the matrix costs, trace estimates and the transfer. It proves its own graph compilation, with no call to `compiled_endpoints` from either specified graph. The reader estimates use partial signs on the occupied answer spaces. They imply the looser constants used in the graph count.
- The comparison with Ganz and the attribution of the conjugacy constructions to Slofstra and Ganz are bibliographic statements. The required matrix identities, field arguments and graph reductions are proved locally. The formalization does not assume a theorem giving the answer to the open question.

## Reproduction and audit boundary

Follow the [build instructions](../README.md#lean-proof) in the project directory. The [independent question file](../Challenge.lean) and [solution](../Solution.lean) share [definitions](../Statement.lean). The [comparison](CompareStatements.lean) checks every question against a theorem of the same name in a separate environment. It normalizes the names of universe parameters, ignores binder names and metadata, inlines internal proof helpers and reduces their applications. It compares syntax including binder kinds, checks where shared constants were defined and checks kernel conversion. This verifies the formal statements. Matching the mathematical definitions to the text is a separate reading task.

The 248 questions consist of every one of the 140 named paper theorems and 108 additional lemmas. The [theorem index](TheoreticalRoots.lean) contains 552 named auxiliary lemmas and 10 named results from the definitions. [PaperRoots](PaperRoots.lean) lists the paper theorems and the additional questions. [PrintAxioms](PrintAxioms.lean) checks all 2,665 declarations in the mathematical modules, including definitions and private proofs. [CheckNanoda](CheckNanoda.lean) selects all 1,762 theorem declarations in those modules by default. This includes generated equation lemmas. The replay of this version checked 74,914 declarations including dependencies. Only `propext`, `Classical.choice` and `Quot.sound` are permitted.

The dependency tests inspect proof values inside the paper and theory modules and stop at library boundaries. [Nonvacuity checks](CheckNonvacuity.lean) cover the two-vertex inputs, dimensions zero and one, the tilted line, the ceiling jump, the first two selected ranks, fields of characteristics two and three, the two identity paths, and the first integer above the strict penalty threshold. Audit programs and their examples are outside the mathematical module count.

## Complete paper index

All named paper theorems below are also checked against the corresponding closed propositions in Challenge. Links point to the starts of the proofs.

### [Paper.PackingToRank](../Paper/PackingToRank.lean)

[`PackingToRank.transfer_iff_packing`](../Paper/PackingToRank.lean#L25) · [`PackingToRank.transfer_dimensions`](../Paper/PackingToRank.lean#L32) · [`PackingToRank.transfer_dim_lower`](../Paper/PackingToRank.lean#L45) · [`PackingToRank.rankDimension_transfer`](../Paper/PackingToRank.lean#L52)<br>
[`PackingToRank.transfer_ratio_lower`](../Paper/PackingToRank.lean#L66) · [`PackingToRank.xiF_transfer`](../Paper/PackingToRank.lean#L76) · [`PackingToRank.attained_transfer_iff`](../Paper/PackingToRank.lean#L95) · [`PackingToRank.irrational_transfer_iff`](../Paper/PackingToRank.lean#L109)<br>
[`PackingToRank.seven_minimum`](../Paper/PackingToRank.lean#L124) · [`PackingToRank.quadratic_packing`](../Paper/PackingToRank.lean#L143) · [`PackingToRank.irrational_profile`](../Paper/PackingToRank.lean#L152) · [`PackingToRank.algebraic_family`](../Paper/PackingToRank.lean#L184)<br>
[`PackingToRank.strict_of_irrational`](../Paper/PackingToRank.lean#L196) · [`PackingToRank.not_attained_of_irrational`](../Paper/PackingToRank.lean#L202) · [`PackingToRank.sqrt_two_example`](../Paper/PackingToRank.lean#L210) · [`PackingToRank.approximate`](../Paper/PackingToRank.lean#L229)<br>
[`PackingToRank.irrational_example`](../Paper/PackingToRank.lean#L236) · [`PackingToRank.counterexample`](../Paper/PackingToRank.lean#L248) · [`PackingToRank.not_always_rational`](../Paper/PackingToRank.lean#L254) · [`PackingToRank.not_always_attained`](../Paper/PackingToRank.lean#L262)<br>
[`PackingToRank.rankBudget_le`](../Paper/PackingToRank.lean#L276) · [`PackingToRank.dimBudget_le`](../Paper/PackingToRank.lean#L281) · [`PackingToRank.rankBudget_spec`](../Paper/PackingToRank.lean#L288) · [`PackingToRank.dimBudget_spec`](../Paper/PackingToRank.lean#L295)<br>
[`PackingToRank.rankBudget_le_dimBudget`](../Paper/PackingToRank.lean#L304) · [`PackingToRank.transfer_gap`](../Paper/PackingToRank.lean#L310) · [`PackingToRank.transfer_error_iff`](../Paper/PackingToRank.lean#L319) · [`PackingToRank.transfer_residual_le`](../Paper/PackingToRank.lean#L327)<br>
[`PackingToRank.rankBudget_residual`](../Paper/PackingToRank.lean#L339) · [`PackingToRank.dimBudget_of_loss`](../Paper/PackingToRank.lean#L350) · [`PackingToRank.reciprocal_scale_at`](../Paper/PackingToRank.lean#L402) · [`PackingToRank.reciprocal_scale`](../Paper/PackingToRank.lean#L424)<br>
[`PackingToRank.quadratic_scale_at`](../Paper/PackingToRank.lean#L433) · [`PackingToRank.quadratic_scale`](../Paper/PackingToRank.lean#L483) · [`PackingToRank.rational_packing`](../Paper/PackingToRank.lean#L498) · [`PackingToRank.rational_unattained`](../Paper/PackingToRank.lean#L509)<br>
[`PackingToRank.quadratic_budgets`](../Paper/PackingToRank.lean#L548) · [`PackingToRank.two_speeds`](../Paper/PackingToRank.lean#L561) · [`PackingToRank.algebraic_field`](../Paper/PackingToRank.lean#L611) · [`PackingToRank.every_degree`](../Paper/PackingToRank.lean#L624)<br>
[`PackingToRank.prescribed_degree`](../Paper/PackingToRank.lean#L632)<br>

### [Paper.SpecifiedGraphs](../Paper/SpecifiedGraphs.lean)

[`Fifteen.exact_profile`](../Paper/SpecifiedGraphs.lean#L14) · [`Fifteen.constants`](../Paper/SpecifiedGraphs.lean#L19) · [`Fifteen.charge_G`](../Paper/SpecifiedGraphs.lean#L27) · [`Fifteen.charge_C`](../Paper/SpecifiedGraphs.lean#L28)<br>
[`Fifteen.exact_G`](../Paper/SpecifiedGraphs.lean#L30) · [`Fifteen.exact_C`](../Paper/SpecifiedGraphs.lean#L34) · [`Fifteen.bound_G`](../Paper/SpecifiedGraphs.lean#L39) · [`Fifteen.bound_C`](../Paper/SpecifiedGraphs.lean#L44)<br>
[`Fifteen.endpoint`](../Paper/SpecifiedGraphs.lean#L51) · [`Fifteen.number_G`](../Paper/SpecifiedGraphs.lean#L68) · [`Fifteen.number_C`](../Paper/SpecifiedGraphs.lean#L80) · [`Fifteen.strict_G`](../Paper/SpecifiedGraphs.lean#L93)<br>
[`Fifteen.loss_G`](../Paper/SpecifiedGraphs.lean#L101) · [`Fifteen.specified_graph`](../Paper/SpecifiedGraphs.lean#L123) · [`Fifteen.specified_twist`](../Paper/SpecifiedGraphs.lean#L141)<br>

### [Paper.SpecifiedRates](../Paper/SpecifiedRates.lean)

[`Fifteen.padding_rank`](../Paper/SpecifiedRates.lean#L10) · [`Fifteen.padding_number`](../Paper/SpecifiedRates.lean#L38) · [`Fifteen.bounds_G`](../Paper/SpecifiedRates.lean#L45) · [`Fifteen.bounds_C`](../Paper/SpecifiedRates.lean#L51)<br>
[`Fifteen.same_size`](../Paper/SpecifiedRates.lean#L68) · [`Fifteen.fast_number`](../Paper/SpecifiedRates.lean#L74) · [`Fifteen.fast_profile`](../Paper/SpecifiedRates.lean#L79) · [`Fifteen.different_budgets`](../Paper/SpecifiedRates.lean#L85)<br>

### [Paper.Computability](../Paper/Computability.lean)

[`PackingToRank.reads_inv`](../Paper/Computability.lean#L18) · [`PackingToRank.reads_add_nat`](../Paper/Computability.lean#L43) · [`PackingToRank.transfer_degree`](../Paper/Computability.lean#L54) · [`PackingToRank.halting_rank`](../Paper/Computability.lean#L63)<br>

### [Paper.TreeRank](../Paper/TreeRank.lean)

[`TreeRank.Binary.bd_table`](../Paper/TreeRank.lean#L17) · [`TreeRank.Binary.bd_near`](../Paper/TreeRank.lean#L38) · [`TreeRank.Binary.bd_strict`](../Paper/TreeRank.lean#L43) · [`TreeRank.Binary.bd_endpoint`](../Paper/TreeRank.lean#L55)<br>
[`TreeRank.Binary.bd_nonattainment`](../Paper/TreeRank.lean#L75) · [`TreeRank.Binary.bd_budget`](../Paper/TreeRank.lean#L82) · [`TreeRank.Binary.bd_dimension`](../Paper/TreeRank.lean#L91) · [`TreeRank.Binary.bd_xi`](../Paper/TreeRank.lean#L95)<br>
[`TreeRank.Binary.bd_unattained`](../Paper/TreeRank.lean#L99) · [`TreeRank.Binary.bd_gap`](../Paper/TreeRank.lean#L103) · [`TreeRank.Binary.complex_sharp`](../Paper/TreeRank.lean#L112) · [`TreeRank.Binary.simultaneous`](../Paper/TreeRank.lean#L140)<br>
[`TreeRank.section16`](../Paper/TreeRank.lean#L156) · [`TreeRank.same_ranks`](../Paper/TreeRank.lean#L166)<br>

### [Paper.FiniteBounds](../Paper/FiniteBounds.lean)

[`TreeRank.order_grows`](../Paper/FiniteBounds.lean#L10) · [`TreeRank.order_ge`](../Paper/FiniteBounds.lean#L18) · [`TreeRank.common_pos`](../Paper/FiniteBounds.lean#L20) · [`TreeRank.common_spec`](../Paper/FiniteBounds.lean#L25)<br>
[`TreeRank.common_grows`](../Paper/FiniteBounds.lean#L30) · [`TreeRank.Binary.name_count`](../Paper/FiniteBounds.lean#L42) · [`TreeRank.Binary.law_count`](../Paper/FiniteBounds.lean#L43) · [`TreeRank.Binary.rel_count`](../Paper/FiniteBounds.lean#L44)<br>
[`TreeRank.Binary.signal_count`](../Paper/FiniteBounds.lean#L46) · [`TreeRank.Binary.gate_count`](../Paper/FiniteBounds.lean#L49) · [`TreeRank.Binary.group_count`](../Paper/FiniteBounds.lean#L52) · [`TreeRank.Binary.vertex_count`](../Paper/FiniteBounds.lean#L55)<br>
[`TreeRank.Binary.graph_order`](../Paper/FiniteBounds.lean#L65) · [`TreeRank.Binary.graph_compl`](../Paper/FiniteBounds.lean#L68) · [`TreeRank.Binary.card_ambient`](../Paper/FiniteBounds.lean#L70) · [`TreeRank.Binary.algebraic_bound`](../Paper/FiniteBounds.lean#L76)<br>
[`TreeRank.Binary.projective_bound`](../Paper/FiniteBounds.lean#L98) · [`TreeRank.Binary.fitting_bound`](../Paper/FiniteBounds.lean#L104) · [`TreeRank.Binary.minimal_budget`](../Paper/FiniteBounds.lean#L109) · [`TreeRank.Binary.projective_at`](../Paper/FiniteBounds.lean#L115)<br>
[`TreeRank.Binary.fitting_at`](../Paper/FiniteBounds.lean#L127) · [`TreeRank.rational_value`](../Paper/FiniteBounds.lean#L151) · [`TreeRank.inverse_loss`](../Paper/FiniteBounds.lean#L155) · [`TreeRank.limit`](../Paper/FiniteBounds.lean#L164)<br>
[`TreeRank.gap`](../Paper/FiniteBounds.lean#L172) · [`TreeRank.Sharp.at_rank`](../Paper/FiniteBounds.lean#L181) · [`TreeRank.sharp_of_bounds`](../Paper/FiniteBounds.lean#L186) · [`TreeRank.fit_nonempty`](../Paper/FiniteBounds.lean#L210)<br>
[`TreeRank.char_iff`](../Paper/FiniteBounds.lean#L219) · [`TreeRank.Binary.proj_sharp`](../Paper/FiniteBounds.lean#L229) · [`TreeRank.Binary.fit_sharp`](../Paper/FiniteBounds.lean#L233) · [`TreeRank.Binary.all_sharp`](../Paper/FiniteBounds.lean#L243)<br>
[`TreeRank.Binary.all_lower`](../Paper/FiniteBounds.lean#L252) · [`TreeRank.Binary.across_eq`](../Paper/FiniteBounds.lean#L258) · [`TreeRank.Binary.char_two_gap`](../Paper/FiniteBounds.lean#L267)<br>

### [Paper.EdgeCount](../Paper/EdgeCount.lean)

[`TreeRank.Script.peers_spec`](../Paper/EdgeCount.lean#L10) · [`TreeRank.Script.incompatible_spec`](../Paper/EdgeCount.lean#L15) · [`TreeRank.Script.candidates_spec`](../Paper/EdgeCount.lean#L34) · [`TreeRank.Counts.marks`](../Paper/EdgeCount.lean#L66)<br>
[`TreeRank.Counts.diff`](../Paper/EdgeCount.lean#L71) · [`TreeRank.Counts.oriented`](../Paper/EdgeCount.lean#L75) · [`TreeRank.Counts.complement`](../Paper/EdgeCount.lean#L83) · [`TreeRank.Counts.transfer_pairs`](../Paper/EdgeCount.lean#L94)<br>
[`TreeRank.Counts.graph_size`](../Paper/EdgeCount.lean#L107) · [`TreeRank.Counts.same_block`](../Paper/EdgeCount.lean#L118) · [`TreeRank.Counts.internal`](../Paper/EdgeCount.lean#L125) · [`TreeRank.Counts.contributions`](../Paper/EdgeCount.lean#L138)<br>
[`TreeRank.Counts.incidences`](../Paper/EdgeCount.lean#L153) · [`TreeRank.Counts.tally`](../Paper/EdgeCount.lean#L170) · [`TreeRank.Counts.three`](../Paper/EdgeCount.lean#L199) · [`TreeRank.Counts.pass`](../Paper/EdgeCount.lean#L208)<br>
[`TreeRank.Counts.opposite`](../Paper/EdgeCount.lean#L218) · [`TreeRank.Binary.initial_incidences`](../Paper/EdgeCount.lean#L228) · [`TreeRank.Binary.split_incidences`](../Paper/EdgeCount.lean#L242) · [`TreeRank.Binary.six_incidences`](../Paper/EdgeCount.lean#L246)<br>
[`TreeRank.Binary.gate_incidences`](../Paper/EdgeCount.lean#L251) · [`TreeRank.Binary.conflict_edges`](../Paper/EdgeCount.lean#L261) · [`TreeRank.Binary.graph_edges`](../Paper/EdgeCount.lean#L268)<br>

## Supporting modules

The detailed lists of named lemmas are in [TheoreticalRoots.lean](TheoreticalRoots.lean). The axiom check and the full replay also cover modules that contain only definitions or generated theorems.

| Module | Named lemmas |
| --- | ---: |
| [Statement.Binary](../Statement/Binary.lean) | 0 |
| [Statement.CommonRanks](../Statement/CommonRanks.lean) | 0 |
| [Statement.Costs](../Statement/Costs.lean) | 0 |
| [Statement.Fifteen](../Statement/Fifteen.lean) | 2 |
| [Statement.Lists](../Statement/Lists.lean) | 0 |
| [Statement.ProjectiveRank](../Statement/ProjectiveRank.lean) | 0 |
| [Statement.Reader](../Statement/Reader.lean) | 4 |
| [Statement.Wiring](../Statement/Wiring.lean) | 4 |
| [Theoretical.Calibration](../Theoretical/Calibration.lean) | 15 |
| [Theoretical.Charges](../Theoretical/Charges.lean) | 6 |
| [Theoretical.Clones](../Theoretical/Clones.lean) | 11 |
| [Theoretical.Conjugacy](../Theoretical/Conjugacy.lean) | 21 |
| [Theoretical.Coordinates](../Theoretical/Coordinates.lean) | 17 |
| [Theoretical.Counts](../Theoretical/Counts.lean) | 15 |
| [Theoretical.Deck](../Theoretical/Deck.lean) | 10 |
| [Theoretical.Deficit](../Theoretical/Deficit.lean) | 25 |
| [Theoretical.Events](../Theoretical/Events.lean) | 58 |
| [Theoretical.Matrices](../Theoretical/Matrices.lean) | 17 |
| [Theoretical.Models](../Theoretical/Models.lean) | 31 |
| [Theoretical.Objectives](../Theoretical/Objectives.lean) | 4 |
| [Theoretical.Outputs](../Theoretical/Outputs.lean) | 13 |
| [Theoretical.Packing](../Theoretical/Packing.lean) | 87 |
| [Theoretical.Panel](../Theoretical/Panel.lean) | 27 |
| [Theoretical.Parity](../Theoretical/Parity.lean) | 21 |
| [Theoretical.Reader](../Theoretical/Reader.lean) | 8 |
| [Theoretical.ReaderBounds](../Theoretical/ReaderBounds.lean) | 15 |
| [Theoretical.Scoring](../Theoretical/Scoring.lean) | 10 |
| [Theoretical.Shift](../Theoretical/Shift.lean) | 38 |
| [Theoretical.TestSpaces](../Theoretical/TestSpaces.lean) | 11 |
| [Theoretical.Trajectories](../Theoretical/Trajectories.lean) | 18 |
| [Theoretical.Transfer](../Theoretical/Transfer.lean) | 8 |
| [Theoretical.Vectors](../Theoretical/Vectors.lean) | 16 |
| [Theoretical.Witness](../Theoretical/Witness.lean) | 50 |
