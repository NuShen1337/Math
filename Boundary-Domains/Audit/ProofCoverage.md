# Paper proof coverage

The three [papers](../README.md) share the namespace `BoundaryDomains`. Each paper starts its own numbering. Use the volume and number together, for example **II 32.4**. The [exercises](../Challenge.lean) and [solutions](../Solution.lean) have the same 12,173 theorem statements.

[Paper statements](#paper-statements) · [Arguments in the text](#arguments-in-the-text) · [References and assumptions](#references-and-assumptions) · [Declaration index](#declaration-by-declaration-crosswalk) · [Reproduction](#reproduction)

| Volume | No cited input | With cited inputs | Numbered results | Arguments in the text |
| --- | ---: | ---: | ---: | ---: |
| [I](../I/paper.pdf) | 40 | 12 | 52 | 206 |
| [II](../II/paper.pdf) | 57 | 14 | 71 | 195 |
| [III](../III/paper.pdf) | 49 | 3 | 52 | 136 |
| **Total** | **146** | **29** | **175** | **537** |

## Paper statements

The result number opens the PDF at the first page of the statement. Each row links to a proof and to the [full list of conclusions and auxiliary steps](PaperCoverage.lean). The last column names the registered hypotheses on those conclusions. Other hypotheses, such as positivity or a bound on the order, remain in the individual Lean types.

<details>
<summary>Volume I · 52 numbered results</summary>

| Result | Scope of the formal result | Lean proofs | Registered inputs |
| --- | --- | --- | --- |
| [I 1.1](../I/paper.pdf#page=4) · Pairing formula | Pairwise compatibility characterizes the lists realized by increasing local systems. Compressing constant runs gives the upper bound. An ordered independent set attains it, including the XOR of the two endpoint values. | [`Flips.pairing`](../Paper/Foundations/Chains/Pairing.lean#L28)<br>[All steps](PaperCoverage.lean#L1366-L1369) | None |
| [I 2.1](../I/paper.pdf#page=5) · A clock and two lists of bits | The same recognizer uses 2n + ⌈log₂ n⌉ + 2 coordinates, has size at most n(9n+8)+1 and vanishes at both extremes. The section and opening-record map preserve the order, total rank and coefficient field. Row completeness and equal-vertex exclusion are both enforced in the quantum transfer. | [`Flips.exact_embedding`](../Paper/Foundations/Alternation/GraphEmbedding.lean#L16)<br>[All steps](PaperCoverage.lean#L1370-L1373) | None |
| [I 3.1](../I/paper.pdf#page=9) · The first jump on an odd cycle | The cycle is encoded by alternating the vertices of Fin (k+1) and Fin k and adding the closing edge. For positive d the first threshold is sin(π/(2(2k+1))). The middle rank is natural division of (2k+1)d by two, with the jump included and one excluded, for both real and complex fields. The adjacent pentagon example evaluates the stated strategy and gives a lower bound. The square earlier in Section 3 is a separate example. The six contexts give a graph on 24 local assignments. The Pauli calculation gives six complete measurements and a rational packing of rank 24 in order four. The clock for this graph has 55 bits and values 10 and 12. The diagonal game admits the exact classical optimum for any positive number of slots. The five-cycle bound comes from a finite bipartite strategy, including the inactive outcome and any number of unused slots. The result is a strict lower bound against the packing formula, without any claim of optimality for the quantum strategy. | [`Cycle.odd_cycle`](../Paper/Foundations/Packing/OddCycle.lean#L86)<br>[All steps](PaperCoverage.lean#L1374-L1377) | None |
| [I 4.1](../I/paper.pdf#page=10) · Increasing the price of a conflict | A single orientation charges each unordered edge exactly once. Reversing a product takes its adjoint, so the orientation preserves every operator window. The commuting maximum, both limiting quantities, and the finite upper bound at the square root of 1/λ all use this convention. | [`commuting_beta`](../Paper/Foundations/Packing/Commuting.lean#L89)<br>[All steps](PaperCoverage.lean#L1378-L1381) | None |
| [I 5.1](../I/paper.pdf#page=12) · Attained projective alternation | The fixed-target reduction uses non-oracular row measurements and threshold 2\|X\| in the same order. Two natural numbers encode an integer target by their difference. Each of the three masks uses at most (3\|X\|\|Y\|+2)² bits. The enumeration needs real feasibility. Hardness for KG(5,2) and undecidability for the five-cycle are the two cited inputs. The two citations need only partial-recursive domains and total computable functions on ordinary row-major relation matrices. The proof reads both target relations literally, derives row orthogonality, symmetrizes directional inputs, sends loops to an impossible clique, and constructs bounded canonical codes in the other direction. These reductions give the signed target and the five-cycle subfamily. The separate edge-context construction proves the oracular version at the same order in all four fields. Its singleton marginals determine each edge measurement uniquely. The two hardness inputs concern the non-oracular version. | [`HomInput.standard_attained`](../Paper/Foundations/HomInput/StandardAttainment.lean#L17)<br>[All steps](PaperCoverage.lean#L1382-L1385) | [`RealInput.Ordinary`](../Statement/Foundations/RealInput/BinaryDecision.lean#L23)<br>[`HomInput.OrdinaryOdd`](../Statement/Foundations/HomInput/RawTargets.lean#L24)<br>[`HomInput.OrdinaryCycle`](../Statement/Foundations/HomInput/RawTargets.lean#L28) |
| [I 6.1](../I/paper.pdf#page=15) · Uniform comparison for a bounded monotone family | Family specifies only uniform upper and lower bounds and monotonicity in each variable on nonnegative windows. gain subtracts the reference at the same cap. Two applications of the limit formula give the second local-discrepancy term and the first plain difference. | [`Family.gain_limit`](../Paper/Foundations/Resources/FamilyUniform.lean#L36)<br>[All steps](PaperCoverage.lean#L1386-L1389) | None |
| [I 6.2](../I/paper.pdf#page=15) · Escape criterion | The IsLUB hypothesis relates positive-window scores to actual realizations of cost at most d+1. The interval inclusions, metric diameter, two-target criterion and uniform-budget characterization use no attainment hypothesis. The escape test also equals divergence of the least actual costs on the feasible windows. | [`Family.escape_interval`](../Paper/Foundations/Resources/FamilyEscape.lean#L21)<br>[All steps](PaperCoverage.lean#L1390-L1393) | None |
| [I 8.1](../I/paper.pdf#page=17) · Order, grid and amplification | The construction gives a maximizing table together with an integer numerator at most nd. The grid lock applies to every integer target and nonnegative slack with dε&lt;1. Amplification uses a positive multiple in the original coefficient field. | [`optimum_attained`](../Theoretical/Foundations/Tables/Optimality.lean#L76)<br>[All steps](PaperCoverage.lean#L1394-L1397) | None |
| [I 8.2](../I/paper.pdf#page=17) · Three domains | Realification acts across orders, while rational density and compactness identify the right limit at a fixed order with the real optimum in that order. The rational and Gaussian strict readings agree after taking the supremum. The limiting readings agree for all four fields. | [`rational_eq_gaussian`](../Theoretical/Foundations/Coefficients/Realification.lean#L92)<br>[All steps](PaperCoverage.lean#L1398-L1401) | None |
| [I 8.3](../I/paper.pdf#page=18) · Quantifiers at the middle endpoint | `rational_middle` chooses a single positive order before all positive tolerances. `rational_soft_iff` permits a new order after the independent tolerance and score slack are given. The order of these quantifiers matters for the same table predicate. | [`rational_middle`](../Paper/Foundations/Resources/Experiment.lean#L47)<br>[All steps](PaperCoverage.lean#L1402-L1405) | None |
| [I 9.1](../I/paper.pdf#page=19) · Integral product | The clearing product is `b_P` `b_T`. Both inequalities hold for arbitrary positive clearing integers and hence for the least ones. The matrix denominator construction includes both Gaussian coordinates. Positive rank supplies the nonzero-product premise. | [`integral_product`](../Theoretical/Foundations/RankObstruction/Integral.lean#L104)<br>[All steps](PaperCoverage.lean#L1406-L1409) | None |
| [I 9.2](../I/paper.pdf#page=19) · A simultaneous denominator | The grid is ceil(8d/η) and the common bound is (2N)^(2nd). The rounded witness preserves every vertex rank simultaneously, with one clearing denominator bounded by B. The capped comparison applies the same estimate with D and allows all smaller positive orders. | [`GridCost.simultaneous_grid`](../Theoretical/Foundations/Denominators/CommonBudget.lean#L28)<br>[All steps](PaperCoverage.lean#L1410-L1413) | None |
| [I 9.3](../I/paper.pdf#page=20) · Height at a fixed order | The strict rational shortfall and real feasibility apply to the same d and target. `threshold_cost` gives the actual minimum and the stated ceilings through z=1. `least_bits` identifies the minimum bit count, and `bit_length` proves two-sided growth at zero. | [`GridCost.threshold_cost`](../Paper/Foundations/Denominators/FixedCost.lean#L16)<br>[All steps](PaperCoverage.lean#L1414-L1417) | None |
| [I 9.4](../I/paper.pdf#page=20) · A denominator budget | Each nested limit is justified by convergence before using limUnder. Closing the window while the denominator remains fixed gives the rational endpoint in three orders, while releasing only the denominator before closure gives the complex endpoint. The two remaining permutations give the common limiting value. | [`six_limits`](../Paper/Foundations/Resources/Limits.lean#L71)<br>[All steps](PaperCoverage.lean#L1418-L1421) | None |
| [I 10.1](../I/paper.pdf#page=21) · Simultaneous rank repair | The repair acts in the original space and gives `P_v` `Q_v` = `Q_v` simultaneously. Only the selected edge corrections are charged. The spectral threshold counts singular values strictly above z. The maximum is over unrestricted tables and the zero-window version respects every coefficient field. | [`repair`](../Theoretical/Foundations/Tables/Repair.lean#L86)<br>[All steps](PaperCoverage.lean#L1422-L1425) | None |
| [I 10.2](../I/paper.pdf#page=21) · Two costs of an edge | For complex tables `trace_to_window` retains the order and loses at most the normalized trace cost divided by z². The exact rational bound uses product ranks and one least clearing denominator for each vertex, with no extra dimension factor. | [`trace_to_window`](../Theoretical/Foundations/Costs/Penalty.lean#L64)<br>[All steps](PaperCoverage.lean#L1426-L1429) | None |
| [I 10.3](../I/paper.pdf#page=22) · Repair at the original dimension | For the vertex residual I−U the minimum equals n minus the graph optimum at every nonnegative window. At zero this holds over all four fields. The scaled residual (I−U)/2 has the same minimum up to 1/2, but gives zero instead of one on a single edge at 9/10. | [`Residual.unitary_cost`](../Paper/Foundations/Costs/UnitaryCost.lean#L48)<br>[All steps](PaperCoverage.lean#L1430-L1433) | None |
| [I 11.1](../I/paper.pdf#page=23) · The two open intervals | The bound below A is chosen before the field and the window. At intermediate targets every positive window is feasible and the costs diverge in each field. Above a single small interval is infeasible in all fields. The point-cost laws distinguish equality cases. | [`two_intervals`](../Paper/Foundations/Quantifiers/ResourceLaw.lean#L23)<br>[All steps](PaperCoverage.lean#L1434-L1437) | None |
| [I 11.2](../I/paper.pdf#page=24) · Uniform stability | Both limits compare scores at the same positive order or cap, respectively. `stable_iff` chooses one upper tolerance before all orders and all smaller positive windows. | [`uniform_stability`](../Paper/Foundations/Resources/Stability.lean#L155)<br>[All steps](PaperCoverage.lean#L1438-L1441) | None |
| [I 11.3](../I/paper.pdf#page=24) · Which scores require unbounded dimension? | mixedScores uses one positive order with independent optimizers at z and zero. A nonempty loopless graph supplies a vertex of strict value at least one, so both reconstructed readings are positive and both divisions are valid. | [`mixed_supremum`](../Paper/Foundations/Resources/Interior.lean#L48)<br>[All steps](PaperCoverage.lean#L1442-L1445) | None |
| [I 12.1](../I/paper.pdf#page=25) · Finite tests | Tarski supplies a Boolean decision on elementary existential equalities. The signed polynomial is written with two unsigned parts and a positive denominator. This computable translation carries no polynomial-time claim. The size estimate applies to the original binary system. Algebraic witnesses and the denominator search are separate proofs. | [`FiniteTest.real_reductions`](../Paper/Foundations/FiniteTest/PolynomialLength.lean#L15)<br>[All steps](PaperCoverage.lean#L1446-L1449) | [`RealInput.Ordinary`](../Statement/Foundations/RealInput/BinaryDecision.lean#L23) |
| [I 12.2](../I/paper.pdf#page=26) · Exact eleven-axis compilation | One binary machine handles every list over a fixed finite family of equation types. An extra wire and zero rows remove the assumptions of positive row count and full wire coverage. The encoding is injective with an explicit quadratic bound. Finite models correspond at the same order and over the same field, and quotient models correspond for every free ultrafilter. The graph has 11q vertices, the closed window bound through 1/32768, the order 11m lift and the same-field readout. | [`Bounded.bounded_machine`](../Paper/Foundations/FiniteTestPatterns/BoundedMachine.lean#L22)<br>[All steps](PaperCoverage.lean#L1450-L1453) | None |
| [I 12.3](../I/paper.pdf#page=27) · Decision problems at finite resources | The same graph realizes all perfect multiples of order 11 over the complex field and order 22 over the reals on yes instances. On no instances even the approximate value falls below the quota. Only the hardness direction uses the external ETR-INV reduction. The input and output names there are binary. The proof renumbers them by first occurrence in the list of argument positions. Each direction has one polynomial-time TM2 with finite control and finite stack alphabets. The output stack of a stage becomes the input stack of the next. The two runs take exactly the sum of their step counts. A bound on the number of pushes in one transition gives the polynomial bound on intermediate length. | [`EtrInput.single_complete`](../Paper/Foundations/TapeComposition/EtrSingleMachine.lean#L11)<br>[All steps](PaperCoverage.lean#L1454-L1457) | [`EtrInput.OrdinaryInversion`](../Statement/Foundations/EtrInput/EtrHardness.lean#L17) |
| [I 13.1](../I/paper.pdf#page=28) · Diagonal threshold formulas | Each comparison uses all dyadic tolerances and a positive finite order at each tolerance. The gap test compares all strict orders against positive-window supremum witnesses. The arithmetical classification uses real closed field decision for the finite queries. | [`envelope_ge_dyadic`](../Paper/Foundations/Resources/Queries.lean#L34)<br>[All steps](PaperCoverage.lean#L1458-L1461) | [`RealInput.Ordinary`](../Statement/Foundations/RealInput/BinaryDecision.lean#L23) |
| [I 14.1](../I/paper.pdf#page=29) · Addition and truncation | The strict and soft values add under disjoint union and take the maximum under join. The shrinking join estimate works before the limit, while block amplification synchronizes orders for sums. At a positive target tolerance w the two orthogonal corners have complementary orders, which may include zero. Each original vertex retains its rank. The input tolerance is min(1/2,w/4) cubed divided by one plus the size of the first side. | [`strict_sum`](../Paper/Inverse/Assembly/Sum.lean#L83)<br>[All steps](PaperCoverage.lean#L1462-L1465) | None |
| [I 14.2](../I/paper.pdf#page=30) · Fixed positive rational threshold | For every fixed positive rational threshold, real decision gives membership and effective compression supplies the hardness family. The graph-valued reduction is computable, connected and accompanied by a computable integer strict value in every order. The unit gadget itself is unconditional. | [`Clip.threshold_graph`](../Paper/Foundations/Clipping/FixedThreshold.lean#L16)<br>[All steps](PaperCoverage.lean#L1466-L1469) | [`RealInput.Ordinary`](../Statement/Foundations/RealInput/BinaryDecision.lean#L23)<br>[`Effective.MNYCompression`](../Statement/Foundations/GameCoding/LiteratureGames.lean#L60) |
| [I 16.1](../I/paper.pdf#page=32) · The four roots | The polynomial is X⁴−X³−X²−X+1 over ℚ. The aroots set in ℂ has cardinal four, consists of the nonreal conjugate unit pair and a positive reciprocal pair with larger root above 3/2. The orbit argument proves irreducibility. | [`RankCost.four_roots`](../Paper/Foundations/Quartic/FourRoots.lean#L11)<br>[All steps](PaperCoverage.lean#L1470-L1473) | None |
| [I 17.1](../I/paper.pdf#page=34) · Triangle inequality for the forms | The trace-energy estimate has denominator 23040. Conjugation by the inverse positive square root identifies both terms of each cyclic trace and all three Frobenius norms with the displayed tangents. The cutoff proof also bounds the trace of the ordered square by nine times the unweighted square trace plus eighteen times the spectral variance. | [`Forms.triangle`](../Theoretical/Foundations/HermitianForms/ThreeForms.lean#L62)<br>[All steps](PaperCoverage.lean#L1474-L1477) | None |
| [I 18.1](../I/paper.pdf#page=37) · A uniform correction for a full multiplication table | For a finite subgroup-generating set of size at most ν and N≥2, the result gives a single homomorphism into the same `GL_d` with simultaneous distance at most (6ν+2)R/N. No identity normalization is needed for this repair. | [`LocalRepair.uniform_matrix`](../Theoretical/Foundations/GroupTables/UniformRepair.lean#L59)<br>[All steps](PaperCoverage.lean#L1478-L1481) | None |
| [I 18.2](../I/paper.pdf#page=38) · Angle between fixed spaces | CentralPair asks for generation, centrality, a swap identity and distributivity. These are proved from the tensor-centre group. The unitary representation estimate is valid even if only the first vector is perpendicular to the full fixed space. | [`RootTable.characteristic_angle`](../Paper/Foundations/ConcreteWord/CharacteristicAngle.lean#L16)<br>[All steps](PaperCoverage.lean#L1482-L1485) | None |
| [I 19.1](../I/paper.pdf#page=39) · Comparing three local invariant metrics | At an arbitrary admissible triple within η/2 of the infimum of the midpoint log-determinant loss, the three group averages of the conjugated tangents have squared Frobenius norm at most 16η simultaneously. | [`Forms.nearAt_stationary`](../Theoretical/Foundations/GroupActions/Stationary.lean#L59)<br>[All steps](PaperCoverage.lean#L1486-L1489) | None |
| [I 19.2](../I/paper.pdf#page=40) · Comparing three local invariant metrics | The same arbitrary triple near the midpoint-loss infimum obeys the energy inequality with 2^42 and every nonnegative δ satisfying the three common-label rank bounds. Both repairs supply these bounds. No minimizing triple is assumed to exist. For either cost R or 242 R/N, repairs of all three linked tables can be fixed before the accuracy parameter. At every positive accuracy the near-minimizers exist and every eligible triple satisfies the energy bound. | [`RootTable.chosen_repair_energy`](../Paper/Foundations/LocalEnergy/RepairCosts.lean#L33)<br>[All steps](PaperCoverage.lean#L1490-L1493) | None |
| [I 19.3](../I/paper.pdf#page=40) · Geometric multiplicity of an expanding eigenvalue | For all nonempty words and every \|μ\|≥3/2, the kernel dimension satisfies both bounds on one common assignment. The coefficient is l(1+2^51 l²). ExpansionBound is derived uniformly under field automorphisms, then specialized at the identity to get the stated eigenspace. The common subspace is obtained by pulling every good letter space back through the preceding partial word. Its dimension estimate and the norm bound exp(1/4) hold on the same subspace. For every admissible prime the uniform repair alone gives the minimum of the two bounds since the table has at least 242 entries. This version permits an arbitrary invertible identity label. | [`RootTable.geometric_multiplicity`](../Paper/Foundations/ConcreteWord/GeometricMultiplicity.lean#L33)<br>[All steps](PaperCoverage.lean#L1494-L1497) | None |
| [I 20.1](../I/paper.pdf#page=41) · Rank charges | Both charges refer to one invertible labelled assignment with unitary Z. The short generating set gives 484J/N, with J computed at length 720. The positive floor now holds for the minimum over the original list on just the group labels and Z. At arbitrary admissible primes the signed word and the reverse word of inverses use the same alphabet and the same rank sum. | [`RootTable.two_charges`](../Paper/Foundations/GroupProgram/RankCharges.lean#L48)<br>[All steps](PaperCoverage.lean#L1498-L1501) | None |
| [I 21.1](../I/paper.pdf#page=43) · Short equations | One fixed graph works simultaneously at every order. Rows can be compiled directly, including an empty list. Five quadratic terms need up to ten steps. Recording their products separately preserves the original minimum and gives the same forward tolerance, including a zero sum. The all-order cap holds through 2⁻²⁷. | [`Compiler.short_equations`](../Paper/Inverse/Recovery/BothDirections.lean#L44)<br>[All steps](PaperCoverage.lean#L1502-L1505) | None |
| [I 21.2](../I/paper.pdf#page=44) · Exact reader | An exact table satisfies all row-column disagreement edges. The six full cliques alone admit unequal ranks in order one. With the edges imposed the two column-two outputs have the asserted signed graph ranges, and the converse keeps the original frame and specified isometry. | [`Reader.reader_read`](../Paper/Foundations/Reader/ReaderTables.lean#L33)<br>[All steps](PaperCoverage.lean#L1506-L1509) | None |
| [I 22.1](../I/paper.pdf#page=48) · Rank comparison | The low-rank part and small-norm part of the difference are bounded by hC and hz respectively. The proof uses the strict inequality hz&lt;1 and does not divide the rank charge by the order. | [`rank_comparison`](../Theoretical/Foundations/Costs/RankComparison.lean#L29)<br>[All steps](PaperCoverage.lean#L1510-L1513) | None |
| [I 24.1](../I/paper.pdf#page=51) · The first graph over four fields | The source and target Gram matrices are arbitrary positive definite matrices over the chosen field. The repeated isometry stays in that field and the defect is measured by the rank of A⁻¹X\*BX−I. The standard form comparison uses the same repeat factor. | [`Factor.completion_original`](../Paper/Foundations/Coefficients/FormDefect.lean#L20)<br>[All steps](PaperCoverage.lean#L1514-L1517) | None |
| [I 24.2](../I/paper.pdf#page=52) · Exact comparison in the original graph | The original undirected graph has the two order changes m to ma and 11m to 11ma. The strict identity uses the infimum over every positive m. All occurrences are read together from one tuple using a single coefficient extension. | [`Compiler.global_strict_comparison`](../Paper/Inverse/FieldCounts/StrictOptima.lean#L58)<br>[All steps](PaperCoverage.lean#L1518-L1521) | None |
| [I 24.3](../I/paper.pdf#page=53) · The first graph over four fields | The entry restriction and T\*T=3I imply divisibility by two for Gaussian rationals and four for rationals. The proof rules out a sum of two rational squares equal to three. Invertibility follows from the equation. | [`Factor.scale_order`](../Paper/Foundations/Scales/ScaleOrder.lean#L13)<br>[All steps](PaperCoverage.lean#L1522-L1525) | None |
| [I 24.4](../I/paper.pdf#page=53) · The three values and the rational orders | One graph and quota give all four soft maxima up to 2⁻²⁷. The rational and Gaussian strict order laws are equivalences for positive orders with divisors 44 and 22. A single positive common multiple works for both real and complex attainment. | [`RootTable.three_values`](../Paper/Foundations/GroupGraphs/FullComparison.lean#L48)<br>[All steps](PaperCoverage.lean#L1526-L1529) | None |
| [I 25.1](../I/paper.pdf#page=54) · One unit in every dimension | The row list has 2J copies of every product, two separate 718-register calculations of the same word, and one quartic. The very same H₁, with 11B vertices, satisfies the 11d identity, the arbitrary-order upper bound and positive-window attainment. | [`RootTable.weighted_graph`](../Paper/Foundations/GroupGraphs/WeightedGraph.lean#L22)<br>[All steps](PaperCoverage.lean#L1530-L1533) | None |
| [I 25.2](../I/paper.pdf#page=54) · An exact unit gap at a fixed graph | The independent side has B−1 vertices and is joined to the H₁ of the preceding proposition. This connected graph has 12B−1 vertices. Every positive order attains B−1 at zero in each field. All four maxima equal B through 2⁻²⁸. | [`RootTable.unit_example`](../Paper/Foundations/GroupGraphs/UnitExample.lean#L15)<br>[All steps](PaperCoverage.lean#L1534-L1537) | None |
| [I 27.1](../I/paper.pdf#page=61) · Saturation | The verifier and the single-step compression guarantee come from the construction of Mousavi, Nezhadi and Yuen. Their Theorem 6.2(2) gives only synchronous value one. The finite trace argument, the two branch masses and the simultaneous decrease of loss give the required commutation on nontrivial question pairs. The negative and nonattainment claims use Theorem 6.2(4,5). | [`Effective.MNYCompression.labelled`](../Paper/Foundations/GameCoding/UniformSaturation.lean#L34)<br>[All steps](PaperCoverage.lean#L1538-L1541) | [`Effective.MNYCompression`](../Statement/Foundations/GameCoding/LiteratureGames.lean#L60) |
| [I 28.1](../I/paper.pdf#page=62) · Rational correction | The graph uses l=4s, one shared frame, five new contexts per pair of width l and B=4(`K_l`+`e_l`)+5. Its vertex count plus four is `C_s` l. The Boolean edge test, rational projections in order 4s, and the score penalty 5c/D on a common positive interval establish both endpoints. | [`Correction.rational_correction`](../Paper/Foundations/Correction/CorrectedValues.lean#L26)<br>[All steps](PaperCoverage.lean#L1542-L1545) | None |
| [I 28.2](../I/paper.pdf#page=63) · A rational correction and the remaining comparisons | Checked the domains of StrictEqual, FullPartition, Equality, PositiveGap and Perfect. FullPartition includes the bounded code of an onto clique assignment. `other_cuts` proves the four complexity pairs by many-one reductions and explicit quantifier tests using the finite real decision and compression inputs. | [`Effective.other_cuts`](../Paper/Foundations/EffectiveCuts/CompleteLevels.lean#L31)<br>[All steps](PaperCoverage.lean#L1546-L1549) | [`RealInput.Ordinary`](../Statement/Foundations/RealInput/BinaryDecision.lean#L23)<br>[`Effective.MNYCompression`](../Statement/Foundations/GameCoding/LiteratureGames.lean#L60) |
| [I 28.3](../I/paper.pdf#page=64) · A rational correction and the remaining comparisons | The doubled halting graph has a deficit of at least one in the negative case. Two connected outputs reverse the promise values, excluding both enumerations by precomposition. A rational algorithm with error strictly below one half yields a separator even on this restricted promise. The halting input has two lists of measurements. Disjoint question labels, the trace witness and the conversion to graphs are proved here. | [`Effective.no_half`](../Paper/Foundations/EffectiveCuts/PromiseSignals.lean#L53)<br>[All steps](PaperCoverage.lean#L1550-L1553) | [`Effective.MIPHalting`](../Statement/Foundations/GameCoding/LiteratureGames.lean#L24) |
| [I 29.1](../I/paper.pdf#page=65) · A supplied window | SuppliesCaps takes two positive rationals. UnitCaps and SoftCaps use exactly 2 to the power minus ceil(log₂(4n)). Finite cap comparison on four copies uses 4m−3/2. The new estimate counts the actual retained vertices, including varying row sizes, and covers rz&lt;1. | [`Effective.supplied_window_degree`](../Paper/Foundations/Safe/WindowFinal.lean#L19)<br>[All steps](PaperCoverage.lean#L1554-L1557) | [`RealInput.Ordinary`](../Statement/Foundations/RealInput/BinaryDecision.lean#L23)<br>[`Effective.MIPHalting`](../Statement/Foundations/GameCoding/LiteratureGames.lean#L24) |
| [I 29.2](../I/paper.pdf#page=65) · Clipping a rational comparison | `prescribed_clip` computes the graph and integer simultaneously for given s and signed q with sq integral. Its decomposition of sq into two naturals covers negative q. The output satisfies the exact isomorphism-closed class inequality, every-order plateau and prescribed positive part, including η=0. | [`Clip.clipping`](../Paper/Foundations/Clipping/ClipGraph.lean#L18)<br>[All steps](PaperCoverage.lean#L1558-L1561) | None |
| [I 29.3](../I/paper.pdf#page=66) · Finding a dimension and choosing a window | With Run X jump and the finite real decision procedure, `safe_window` equates uniform 2⁻ᵏ evaluation separately to each complement enumeration and to a single size-dependent window on the class. The quantified UnitGraph is available from `unit_graph_exists`. Compression enters the auxiliary completeness criterion, not the equivalence itself. | [`Effective.safe_window`](../Paper/Foundations/Safe/WindowFinal.lean#L27)<br>[All steps](PaperCoverage.lean#L1562-L1565) | [`RealInput.Ordinary`](../Statement/Foundations/RealInput/BinaryDecision.lean#L23)<br>[`Effective.MNYCompression`](../Statement/Foundations/GameCoding/LiteratureGames.lean#L60) |
| [I 30.1](../I/paper.pdf#page=68) · A constant window | The two-player vector-game input yields separated tracial games with m questions. All answer pairs survive. The table has exactly m times the answer count vertices. Its padding has order n and threshold 8m or 8m−3 throughout the closed interval from zero to 1/(4n), with a strict finite hit in either case. On the unpadded graph the half-unit endpoint gap follows from soundness before any positive-window loss. | [`Effective.MIPHalting.constant_intervals`](../Paper/Foundations/GameCoding/ConstantIntervals.lean#L15)<br>[All steps](PaperCoverage.lean#L1566-L1569) | [`Effective.MIPHalting`](../Statement/Foundations/GameCoding/LiteratureGames.lean#L24) |
| [I 30.2](../I/paper.pdf#page=68) · Worst dimensions by graph size | With the finite real decision procedure and halting games as inputs, the same labelled padding is used inside the isomorphism-closed size family, the membership test, both exact minima and both maxima. Reflection and simulation yield the eventual strict lower and weak upper Busy Beaver bounds, both halting degrees and eventual domination. The clock change works for every Universal interpreter. The gap of (27.7), its halting witness, and all padded dimensions refer to the same printed family. | [`Effective.busy_family`](../Paper/Foundations/Busy/BusyFinal.lean#L25)<br>[All steps](PaperCoverage.lean#L1570-L1573) | [`RealInput.Ordinary`](../Statement/Foundations/RealInput/BinaryDecision.lean#L23)<br>[`Effective.MIPHalting`](../Statement/Foundations/GameCoding/LiteratureGames.lean#L24) |

</details>

<details>
<summary>Volume II · 71 numbered results</summary>

| Result | Scope of the formal result | Lean proofs | Registered inputs |
| --- | --- | --- | --- |
| [II 2.1](../II/paper.pdf#page=4) · Scores, attainment and the inverse problem | The fixed-order sum uses one positive order and one nonnegative window in both components. Multiples synchronize independent witnesses for the all-order supremum. Separate caps force both component scores to attain their targets at exactly the same order. | [`optimum_sum`](../Paper/Inverse/Assembly/Sum.lean#L55)<br>[All steps](PaperCoverage.lean#L1577-L1580) | None |
| [II 2.2](../II/paper.pdf#page=5) · Finite assembly | The three individual caps hold at every positive order. On the disjoint sum one minimum D now gives the attained maximum, both bounds involving lcm and both logarithmic bounds. Uniqueness identifies the two minima in the arithmetic and logarithmic estimates. | [`assemble_readings`](../Paper/Inverse/Assembly/Assembly.lean#L41)<br>[All steps](PaperCoverage.lean#L1581-L1584) | None |
| [II 2.3](../II/paper.pdf#page=5) · Window transfer | The two implications for every threshold are equivalent to inequalities between fixed-order maxima. The return window is Bz. All three caps and the neutral minimum apply there. Witnesses at a common w &lt; z give the upper bound after synchronization and rational approximation. The first threshold witness is the least maximizing order, between l and twice the three-way least common multiple, for every field. | [`WindowTransfer.readings`](../Paper/Inverse/Assembly/Transfer.lean#L61)<br>[All steps](PaperCoverage.lean#L1585-L1588) | [`WindowTransfer`](../Statement/Inverse/Construction/Definitions.lean#L59) |
| [II 3.1](../II/paper.pdf#page=6) · Cyclic division | The marked rows, orbit tests and letter crossings form a finite list. For every field, the read comparison preserves d and the write comparison uses md at twice the tolerance. Both infima divide by m. The executable scalar printer uses this division operation. | [`Program.cyclic_division`](../Paper/Inverse/Programs/CyclicDivision.lean#L51)<br>[All steps](PaperCoverage.lean#L1589-L1592) | None |
| [II 4.1](../II/paper.pdf#page=7) · Rational scalar block | The quaternion block has two four-dimensional summands. Both products with the transpose are identities over the rationals and the defect is exactly the prescribed scalar, including the endpoints zero and one. | [`rational_scalar_block`](../Theoretical/Inverse/Orders/Scalar.lean#L42)<br>[All steps](PaperCoverage.lean#L1593-L1596) | None |
| [II 4.2](../II/paper.pdf#page=7) · Shared cost | The input is a rational polynomial and a closed rational interval with exactly one real root there. Endpoint tests, a finite interpolation check for divisibility and the sign checks give a terminating search even for repeated roots. The printed rows have infimum x in every field. Actual rational tables achieve cost at most x + 1/n in order k times n for all sufficiently large n. | [`Program.shared_cost`](../Paper/Inverse/Shared/SharedCost.lean#L37)<br>[All steps](PaperCoverage.lean#L1597-L1600) | None |
| [II 5.1](../II/paper.pdf#page=9) · Putting a cost into one gap at a time | The quartic obstruction preserves the rational price at every fixed order. An explicit complex order-one table annihilates all rows, giving both complex endpoints zero. | [`Program.arithmetic_switch`](../Paper/Inverse/Switches/ArithmeticSwitch.lean#L31)<br>[All steps](PaperCoverage.lean#L1601-L1604) | None |
| [II 5.2](../II/paper.pdf#page=9) · Unit program | The same fixed list on the two-register construction gives rank sum at least d for every complex table of order d. The phase witnesses give a finite order at each sufficiently small positive t with the claimed logarithmic rate and all operator norms at most t. | [`Phase.unit_program`](../Paper/Inverse/PhaseRates/GateRate.lean#L16)<br>[All steps](PaperCoverage.lean#L1605-L1608) | None |
| [II 5.3](../II/paper.pdf#page=10) · Putting a cost into one gap at a time | The two strict prices follow from restricting to the active subspace and using the unit program on its complement. For each small t the theorem supplies a complex table at the stated order with every residual norm at most t and price zero. | [`Phase.limiting_switch`](../Paper/Inverse/PhaseRates/GateRate.lean#L28)<br>[All steps](PaperCoverage.lean#L1609-L1612) | None |
| [II 6.1](../II/paper.pdf#page=10) · Ordered spectral estimates | Both ordered eigenvalue lists come from one pair of positive contractions. Positivity gives their Hermitian certificates. The comparison uses separate increasing orderings without any commutation hypothesis and keeps both coefficients of the power term. | [`Clock.ordered_estimates`](../Theoretical/Inverse/Clocks/ClockSpectrum.lean#L35)<br>[All steps](PaperCoverage.lean#L1613-L1616) | None |
| [II 6.2](../II/paper.pdf#page=11) · A neutral clock over rational coordinates | For any positive powers and positive rational coefficients summing to one, the lift selects rational r in (0,1] and h in [0,1] with the exact prescribed reading. This includes y equal to one. | [`Clock.rational_lift`](../Theoretical/Inverse/Clocks/Clock.lean#L18)<br>[All steps](PaperCoverage.lean#L1617-L1620) | None |
| [II 6.3](../II/paper.pdf#page=11) · Spectral crossing | The obstruction excludes a zero block error at every positive dimension. Spectral crossing supplies a positive constant and an explicit cutoff b times (1/4) raised to gamma. The exponent is 1 minus the reciprocal of gamma. | [`Clock.clock_obstruction`](../Paper/Inverse/Realization/ClockPath.lean#L29)<br>[All steps](PaperCoverage.lean#L1621-L1624) | None |
| [II 6.4](../II/paper.pdf#page=13) · Neutral program | One trajectory supplies rational tables at orders 8 times 2^N for both thresholds. The complex zero-window cost stays positive at every finite order. Least positive-window orders in all four fields obey two bounds with common constants, and both unrestricted costs vanish. | [`Clock.neutral_program`](../Paper/Inverse/Neutral/NeutralProgram.lean#L44)<br>[All steps](PaperCoverage.lean#L1625-L1628) | None |
| [II 7.1](../II/paper.pdf#page=13) · Compilation estimates | The numbered graph has 11 times its quota in vertices. The complex comparisons hold at order 11m up to 2^(-102) with scale 2^107 times the shortening factor. The rational construction at order 88m uses the stated Siegel input. The same graph supplies all three readings and the physical-order tests. | [`Compiler.compiled_program`](../Paper/Inverse/FieldList/CompiledProgram.lean#L14)<br>[All steps](PaperCoverage.lean#L1629-L1632) | [`Factor.SiegelFourSquares`](../Statement/Inverse/ScalarExtension/SquareCitation.lean#L15) |
| [II 7.2](../II/paper.pdf#page=13) · Order accounting | The readings follow from the preceding complex and rational inequalities. The per-order cap and the reverse implication for every field use just the complex inequalities and field inclusion. A zero-cost input at m writes at 11m, while a full table at D reads a complex input at D. | [`Program.order_accounting`](../Paper/Inverse/Programs/CostEndpoints.lean#L52)<br>[All steps](PaperCoverage.lean#L1633-L1636) | None |
| [II 8.1](../II/paper.pdf#page=14) · Cubic conversion | The executable cubic conversion preserves connectedness of the output, degree three, the girth lower bound, the integer shift and the transfer at positive windows. Its exact order-by-order identity holds independently in each field. The implementation allows arbitrary natural girth bounds. The explicit order, additive shift, return factor and common window come from the implemented paths and odd-cycle ports. | [`Cubic.cubic_conversion`](../Paper/Inverse/Cubic/CubicConversion.lean#L33)<br>[All steps](PaperCoverage.lean#L1637-L1640) | None |
| [II 9.1](../II/paper.pdf#page=15) · Two gaps and a full-score law | From the two polynomial and interval inputs the graph algorithm prints one cubic graph and an integer quota. This same output has all four strict readings, the common soft endpoint, strict loss at least 1/d, matching reciprocal cost bounds and an attained positive-window maximum at logarithmic order comparable to z raised to minus alpha. Siegel enters the strict compiler. Every real algebraic number lies strictly inside a rational interval isolating it as the unique zero of a rational polynomial. A positive derivative gives an isolated zero via the slope, and a finite rational coefficient list represents the polynomial. Conversely, even data with a root on the boundary define an algebraic number. The algorithms consume the finite data as their inputs. Two connected graphs with identical endpoints and the same attained interval have different exponents, recovered from the double logarithm. | [`Joint.joint_realization`](../Paper/Inverse/OrderWindow/JointTheorem.lean#L18)<br>[All steps](PaperCoverage.lean#L1641-L1644) | [`Factor.SiegelFourSquares`](../Statement/Inverse/ScalarExtension/SquareCitation.lean#L15) |
| [II 10.1](../II/paper.pdf#page=17) · Two tolerances | The relaxed minimum is sandwiched for every signed integer target. A second table at the original window gives the improved upper bound. The equality case includes εd = 1. No cap assumption is used. | [`two_tolerance_lower`](../Paper/Inverse/Assembly/Tolerance.lean#L30)<br>[All steps](PaperCoverage.lean#L1645-L1648) | None |
| [II 10.2](../II/paper.pdf#page=17) · Edge error and score slack | The cubic conversion of the numbered neutral graph has the computed quota and rational witnesses at orders 704 times 2^n. Choosing the next dyadic level gives the constant 1408 for every positive z and all slack in (0,1]. The strict compiler uses Siegel. For the joint graph the proof also treats power and smaller slacks, the obstruction at zero window, and the shifted reciprocal estimate above a positive gap. | [`Joint.neutral_slack`](../Paper/Inverse/OrderWindow/NeutralSlack.lean#L19)<br>[All steps](PaperCoverage.lean#L1649-L1652) | [`Factor.SiegelFourSquares`](../Statement/Inverse/ScalarExtension/SquareCitation.lean#L15) |
| [II 11.1](../II/paper.pdf#page=18) · Exact eventual period | The universal divisibility property identifies the gcd of the full orders. The exact tail lists one nonnegative defect per residue, zero only at residue zero. Every eventual period is divisible by the gcd and the positive-order counting ratio tends to its reciprocal. | [`exact_period`](../Paper/Inverse/Assembly/FullDensity.lean#L81)<br>[All steps](PaperCoverage.lean#L1653-L1656) | None |
| [II 11.2](../II/paper.pdf#page=18) · Two-adic law | For the same numbered cubic graph and quota as in Section 9, the least eventual period is 11 times a power of two at every sufficiently small positive window. The exponent has both bounds with power alpha divided by 1 + alpha, uniformly in the field. The graph uses the strict compiler with Siegel. | [`Joint.joint_realization`](../Paper/Inverse/OrderWindow/JointTheorem.lean#L18)<br>[All steps](PaperCoverage.lean#L1657-L1660) | [`Factor.SiegelFourSquares`](../Statement/Inverse/ScalarExtension/SquareCitation.lean#L15) |
| [II 12.1](../II/paper.pdf#page=19) · Coupled squares | The construction uses 6r + 16 times the binomial coefficient of r choose 2 contexts and four vertices per context. In each field the full orders are exactly the positive multiples of 4^r. The same number divides every eventual defect period and is itself a period. | [`Coupled.coupled_squares`](../Paper/Inverse/CoupledSquares/StrictSquares.lean#L27)<br>[All steps](PaperCoverage.lean#L1661-L1664) | None |
| [II 14.1](../II/paper.pdf#page=21) · Cost at a fixed order | At a fixed complex order the threshold cost stabilizes near zero. Passing to varying orders uses the Hilbert–Schmidt estimates in both directions. The model condition is a sequence of feasible tables with actual residuals tending to zero. | [`Program.fixed_limit`](../Theoretical/Inverse/Programs/FixedProgram.lean#L31)<br>[All steps](PaperCoverage.lean#L1665-L1668) | None |
| [II 14.2](../II/paper.pdf#page=22) · Shortening | The row list is finite and nonempty. Each row uses at most eight charged letters. The same input-dependent factor controls reading in every field and writing over the complex numbers at the original order. Zero-window prices and both model equivalences follow for the entire list. | [`Short.shortening`](../Paper/Inverse/Shortening/Shortening.lean#L27)<br>[All steps](PaperCoverage.lean#L1669-L1672) | None |
| [II 15.1](../II/paper.pdf#page=24) · Exact reading | Full cliques give two equal-rank selected axes and one partial isometry between their ranges. The column identities recover both signed graph spaces. Conversely, any such map on the four prescribed equal-rank axes extends the given full frame. | [`Reader.reader_read`](../Paper/Foundations/Reader/ReaderTables.lean#L33)<br>[All steps](PaperCoverage.lean#L1673-L1676) | None |
| [II 15.2](../II/paper.pdf#page=26) · A direct construction | The first simple graph has eleven times its quota in vertices and quota at most 3161 times the number of rows. At each order the strict bound has factor 1/11. One Hilbert–Schmidt minimizer supplies the upper bound at every positive window and the reverse estimate up to 1/40. | [`Compiler.direct_construction`](../Paper/Inverse/GraphScore/SquarePrice.lean#L37)<br>[All steps](PaperCoverage.lean#L1677-L1680) | None |
| [II 16.1](../II/paper.pdf#page=26) · Rules for accumulating errors | The rules cover all three gauges. The denominator conversion has factor square root of eleven in the costly direction. Polar correction chooses one unitary valid for every gauge and the projection estimate imposes Lz &lt; 1 precisely for the separate-error case. | [`Gauge.Estimate.add`](../Theoretical/Inverse/Estimates/GaugeAlgebra.lean#L21)<br>[All steps](PaperCoverage.lean#L1681-L1684) | None |
| [II 17.1](../II/paper.pdf#page=29) · Recovering a whole column | Normalization uses the nonempty specified set of coordinates and the full column identity. One unitary works for every admissible gauge on each specified coordinate with coefficient 23 times L and normalization by the square root of the set size. | [`Gauge.whole_column`](../Paper/Inverse/Realization/WholeColumn.lean#L16)<br>[All steps](PaperCoverage.lean#L1685-L1688) | None |
| [II 17.2](../II/paper.pdf#page=30) · Two comparisons on the first graph | For the first graph the complex strict deficit is bounded below by the original price divided by 2^200 and above by that price divided by 11. The reverse square estimate uses the same order, list size and 1/40 cutoff. The endpoint equalities characterize the two different model conditions. | [`Compiler.first_graph`](../Paper/Inverse/Continuity/LightModels.lean#L42)<br>[All steps](PaperCoverage.lean#L1689-L1692) | None |
| [II 17.3](../II/paper.pdf#page=30) · Exact threshold comparison | At multiplicity 2^240 the short list has the stated two comparisons for every positive order and every window through 2^(-102). The lower price uses 2^107 times the window. Neither direction assumes a zero optimum. | [`Compiler.sharp_comparison`](../Paper/Inverse/Recovery/SharpRecovery.lean#L51)<br>[All steps](PaperCoverage.lean#L1693-L1696) | None |
| [II 17.4](../II/paper.pdf#page=31) · Reading the tests and charging each omission once | At zero threshold the two price bounds coincide for each order. Their envelope and limiting consequences give both endpoint formulas and the exact gap. The complex argument does not require a rational sum-of-squares hypothesis. | [`Compiler.compiled_endpoints`](../Paper/Inverse/Continuity/SharpEndpoints.lean#L48)<br>[All steps](PaperCoverage.lean#L1697-L1700) | None |
| [II 18.1](../II/paper.pdf#page=32) · The smallest universal multiplier for a two-unitary average | The scalar obstruction gives the lower bounds 8, 4, 2 and 1 for Q, Q(i), R and C. Every real embedding of the generated number field sends the nonzero spectral ratio to a positive value. Siegel supplies the four squares. Each resulting polynomial vanishes on the kernel, and the sum of squares equals the ratio on the whole spectrum. | [`Factor.minimum_mean`](../Paper/Inverse/ScalarExtension/FieldMean.lean#L30)<br>[All steps](PaperCoverage.lean#L1701-L1704) | [`Factor.SiegelFourSquares`](../Statement/Inverse/ScalarExtension/SquareCitation.lean#L15) |
| [II 18.2](../II/paper.pdf#page=32) · Completion with a rank estimate | The Gram forms of the two equal-dimensional spaces can differ. The resulting amplified matrix is invertible, preserves the two forms and lies over the original coefficient field. Multiplication by the invertible source Gram form leaves the defect rank unchanged. | [`Factor.completion`](../Paper/Inverse/Realization/FormCompletion.lean#L40)<br>[All steps](PaperCoverage.lean#L1705-L1708) | None |
| [II 18.3](../II/paper.pdf#page=34) · Strict transfer over the rational fields | One sharp graph supports the complex comparisons and all strict field transfers. Reading uses the completion multiplier `a_F`. Writing uses `b_F` for a general list and `a_F` for a short list. The Siegel input enters the rational averaging step for the general list. | [`Compiler.strict_graph`](../Paper/Inverse/FieldList/FieldEnd.lean#L34)<br>[All steps](PaperCoverage.lean#L1709-L1712) | [`Factor.SiegelFourSquares`](../Statement/Inverse/ScalarExtension/SquareCitation.lean#L15) |
| [II 19.1](../II/paper.pdf#page=35) · Same threshold and order | With one orientation per undirected edge the list has exactly one row per vertex and one per edge. The fixed-order complex identity includes the cutoff 1/2. At zero threshold the same list yields the exact identity in each field. | [`Program.return_price`](../Paper/Inverse/Programs/ReturnList.lean#L50)<br>[All steps](PaperCoverage.lean#L1713-L1716) | None |
| [II 19.2](../II/paper.pdf#page=36) · A graph with the same complex gap | Compiling that oriented list gives one simple sharp graph with its row identities, physical orders 11d and integer quota. The shift is exactly the quota minus the vertex count. The strict and limiting shifts agree, so the complex gap is unchanged. | [`Program.same_gap_graph`](../Paper/Inverse/CompilerEstimates/ReturnExistence.lean#L13)<br>[All steps](PaperCoverage.lean#L1717-L1720) | None |
| [II 19.3](../II/paper.pdf#page=36) · Placing a sequence at every order | The selected indices and copy counts tend to infinity. Both the original order and the leftover identity block have vanishing relative size. The exact direct-sum formula for every threshold and every test records the contribution of the remainder. | [`Program.slow_copy`](../Theoretical/Inverse/Orders/EveryOrder.lean#L29)<br>[All steps](PaperCoverage.lean#L1721-L1724) | None |
| [II 19.4](../II/paper.pdf#page=36) · Support formula | The minimum is over unitaries in the actual quotient. The annihilator criterion computes right supports. One sequence of representatives on the fixed sequence of matrix orders works for every free ultrafilter on those orders, with the support masses converging ordinarily. | [`Tracial.support_formula`](../Paper/Inverse/TraceAlgebra/SupportFormula.lean#L51)<br>[All steps](PaperCoverage.lean#L1725-L1728) | None |
| [II 20.1](../II/paper.pdf#page=38) · The fixed source | The fixed matrix quotient satisfies the intrinsic finite-factor conditions, including trace-metric completeness of the operator ball, faithful trace, scalar center and full projection trace range. The equations equivalence lifts every unitary and checks the actual rational polynomials. | [`Tracial.fixed_source`](../Paper/Inverse/FiniteTrace/SourceFactor.lean#L22)<br>[All steps](PaperCoverage.lean#L1729-L1732) | None |
| [II 20.2](../II/paper.pdf#page=38) · A star-ring map reads support | The quotient allows unbounded representatives. Arbitrarily small positive traces are equivalent to absence of minimal projections. Comparison and completeness give every trace in the unit interval. The proof constructs support projections and bounded inverse cuts. Passing from the normalized matrix trace to a rectangular corner recovers the sum on the diagonal. A support exists for every input and the image rank equals its trace without assuming injectivity or continuity. | [`RankRing.support_comparison`](../Paper/Inverse/Comparison/SupportComparison.lean#L23)<br>[All steps](PaperCoverage.lean#L1733-L1736) | None |
| [II 20.3](../II/paper.pdf#page=39) · Universal transfer | The equivalences are proved independently of the counterexample. Matrix representatives of a trace-preserving embedding may use any index set. A generated factor with separable operator ball in the trace metric gives the separable case. The fixed source from Section 20.1 and the first-volume obstruction refute all five assertions. Following II 20.3, the corner keeps at least half the order at every coordinate. One choice of conjugation fixes every complex algebraic scalar in rank. The same rank representation descends through bounded lifts to a complex-linear, trace-preserving matrix embedding. One finite unitary assignment approximates arbitrary complex moments and the support traces of algebraic rectangular polynomials. The predual criterion gives the exact trace norm and both estimates on the unit ball under a faithful normal tracial state. | [`RankRing.universal_transfer`](../Paper/Inverse/Transfer/TransferResult.lean#L13)<br>[All steps](PaperCoverage.lean#L1737-L1740) | None |
| [II 20.4](../II/paper.pdf#page=41) · What equality on every graph would imply | The spectral projection is characterized by the one-eigenspace of S. The two opposite comparisons charge the respective entry-rank sums divided by k times the physical order. Both include the normalized rank of the skew defect without division by k. The trace interval has witnesses in the source exactly on the stated range. The rectangular support test counts the residuals of the two support identities and of the comparison equations separately. | [`RankRing.interval_gate`](../Paper/Inverse/TraceGate/IntervalGate.lean#L13)<br>[All steps](PaperCoverage.lean#L1741-L1744) | None |
| [II 20.5](../II/paper.pdf#page=41) · A finite list from a gap | The list uses the prescribed integer quotas, denominator and graph. Any feasible source projections satisfying the trace lower bounds suffice. The finite price estimate first gives coefficient one and hence the required coefficient 1 + maximum degree. The lifted tuple gives a Hilbert–Schmidt model. A single imaginary unit serves every moment and every new witness. Restricting to one sign leaves at least half the order. Repair costs at most six times the largest relative centrality or square error per variable occurrence. The subsequent trace test works in any II₁ factor. A cyclic average of a refined spectral chain gives the two extra unitaries. The same polynomial controls the error in each finite dimension. | [`RankRing.finite_obstruction`](../Paper/Inverse/Obstruction/ObstructionList.lean#L17)<br>[All steps](PaperCoverage.lean#L1745-L1748) | None |
| [II 21.1](../II/paper.pdf#page=44) · Repair at every exposed vertex | The integer 107 + (2N + 1) times the recursive repair cost depends only on the axis count and the finite layout depth. The rooted tests include either reader orientation, triangles and four-coordinate copies. In matrix orders Nd and in a finite factor, the bound applies to each exposed projection. The tracial comparison and support cuts are proved internally. | [`Free.matrix_repair`](../Paper/Inverse/Calibration/ControlRepair.lean#L23)<br>[All steps](PaperCoverage.lean#L1749-L1752) | None |
| [II 21.2](../II/paper.pdf#page=45) · Reusing one system of coordinates | The copy count exceeds the layout cost times the sum of terminal weights multiplied by their exposed neighbor counts. One graph attains the terminal maximum at every positive order Nd and in the tracial limit. The comparison and support cuts used for the tracial repair are internal. The common-kernel application keeps all the tested equations on one terminal range. | [`Free.terminal_formula`](../Paper/Inverse/TerminalValues/RepairFormula.lean#L23)<br>[All steps](PaperCoverage.lean#L1753-L1756) | None |
| [II 21.3](../II/paper.pdf#page=46) · A nonzero kernel has a finite witness | The span of the orbit through the allowed word length contains the nonzero kernel vector. Completing the partial actions on this span preserves all the tested words and gives dimension at most the sum of the powers of twice the number of letters, including length zero. The two-dimensional example and the two-sided ideal criterion account for the distinction between a common kernel and a reducing subspace. The decision algorithm following the proposition is indexed separately since it invokes real decision. | [`Orbit.finite_witness`](../Paper/Inverse/FreeFrame/KernelWitness.lean#L15)<br>[All steps](PaperCoverage.lean#L1757-L1760) | None |
| [II 22.1](../II/paper.pdf#page=46) · Minimum on one graph | The numbered minimum graph has multiplier eleven and a computed nonnegative integer shift. It realizes the two strict order optima by their minimum, the two endpoint minima and the positive-window lower bound at the unchanged window. The printed compiler reserves cancelling constants before shortening. The preceding construction also realizes arbitrary simultaneous compressed tests, with repeated labels and loops permitted. The same graph realizes both the finite optimum and the trace maximum for every free ultrafilter. | [`Minimum.minimum_graph`](../Paper/Inverse/GraphMinimum/MinimumGraph.lean#L15)<br>[All steps](PaperCoverage.lean#L1761-L1764) | None |
| [II 22.2](../II/paper.pdf#page=47) · The minimum of two graph values | For every positive b the column uses 2b minus 1 letters. The first identity makes each evaluation an isometry. The reverse direction realizes every prescribed isometry in the same complex order, including the one-block case. | [`Column.universal`](../Paper/Inverse/FreeFrame/UniversalColumn.lean#L13)<br>[All steps](PaperCoverage.lean#L1765-L1768) | None |
| [II 22.3](../II/paper.pdf#page=49) · Truncation | The truncation algorithm takes a numbered graph and a nonnegative rational t. Dividing a list of constant unit tests realizes numerator minus t in both costs. Adding isolated vertices gives the constant graph, and the minimum printer gives the two truncated endpoints with the returned integer shift. | [`Minimum.truncate_graph`](../Paper/Inverse/GraphMinimum/TruncateGraph.lean#L17)<br>[All steps](PaperCoverage.lean#L1769-L1772) | None |
| [II 23.1](../II/paper.pdf#page=49) · Orders for the unit program | The order is the product of the prescribed line-representation orders. All group and word equations hold before the quartic is evaluated. The estimate 10 times pi divided by the product and the logarithmic rate use this same construction. For the two floor graphs the edge widths are 30 and 8. Both graphs and the join share the inverse budget scale. The single cutoff argument gives the factor 24 in the logarithmic estimate. The proof for all large orders later in the paper uses a larger common budget. | [`Phase.composite_phase`](../Paper/Inverse/Phases/CompositePhase.lean#L16)<br>[All steps](PaperCoverage.lean#L1773-L1776) | None |
| [II 23.2](../II/paper.pdf#page=51) · Slope at an operator-norm plateau | Each unordered edge contributes exactly once. Its trace overlap equals the normalized squared Hilbert–Schmidt norm of the product. Both charges have the stated slope bounds and strict improvement. The right limit is q, while the value at zero is the strict endpoint. The slope measures a right derivative at zero exactly when these values coincide. For the two floor graphs and their join, near-optimal scores within gamma times the window retain the logarithmic order estimate for each fixed positive gamma. Rounding the number of blocks down loses at most a constant times the square of the window. The alternative reciprocal allocation also proves the dimension estimate for either cost. | [`Plateau.slope_at_plateau`](../Paper/Inverse/Realization/PlateauSlope.lean#L58)<br>[All steps](PaperCoverage.lean#L1777-L1780) | None |
| [II 24.1](../II/paper.pdf#page=52) · Spaces of subspaces | For each of the four allowed subspace dimensions every m-th root of unity can be realized simultaneously in the three tables. The counted space is the Grassmannian of that dimension over a field of the prescribed size, with the upper bound q raised to 36m. | [`Phase.grass_tables`](../Paper/Inverse/Phases/GrassTables.lean#L33)<br>[All steps](PaperCoverage.lean#L1781-L1784) | None |
| [II 24.2](../II/paper.pdf#page=52) · Avoiding a prime divisor | For each fixed prime divisor the exceptional set has cardinality at most two. Every other admissible prime m admits one of the four permitted subspace dimensions whose order avoids that divisor. The nonvanishing equivalence holds for every multiple of the multiplicative order in range. The proof compares coefficients of a product over the finite field and the binomial expansion by whole periods. | [`Phase.prime_avoidance`](../Paper/Inverse/Divisors/PrimeAvoidance.lean#L14)<br>[All steps](PaperCoverage.lean#L1785-L1788) | None |
| [II 24.3](../II/paper.pdf#page=53) · A common tail of orders | The bounded conductor argument gives one threshold R at each sufficiently small t and the logarithmic bound on R itself. Every integer order above R admits a feasible complex tuple with each residual norm at most t. The dyadic choice has L at most 32 log(1/t), loses at most log(6p) plus twice log L after deleting two more primes, and gives every order from the square of the stated budget onward. | [`Phase.all_unit_orders`](../Paper/Inverse/AllOrders/AllUnitOrders.lean#L14)<br>[All steps](PaperCoverage.lean#L1789-L1792) | None |
| [II 25.1](../II/paper.pdf#page=54) · All orders for the coupled squares | For positive r and d the hypothesis is exactly r squared times z at most 10^(-6), including equality. The graph and quota are those from Section 12. The cap and the equivalence with divisibility by 4^r hold for each field. A single corrected family realizes both the exact sign relations and the stated distance bound in the original order. | [`Coupled.allowed_orders`](../Paper/Inverse/CoupledSquares/AllowedOrders.lean#L17)<br>[All steps](PaperCoverage.lean#L1793-L1796) | None |
| [II 26.1](../II/paper.pdf#page=55) · A lower comparison without commutation | The fast comparison is strictly increasing and 1-Lipschitz. Its increments are at least three quarters of the input increment. Both ordered inequalities hold on the same spectra as the basic comparison, without any commutation assumption. For positive x the comparison factor is (y/x)^(1−δ). A minimum of the tilted eigenvalue gives a barrier argument even at a collision. | [`Clock.Curve.moving_comparison`](../Paper/Inverse/Moving/MovingComparison.lean#L14)<br>[All steps](PaperCoverage.lean#L1797-L1800) | None |
| [II 26.2](../II/paper.pdf#page=56) · Accumulated advance | The iterate starts at one. For every natural index, including zero, the accumulated comparison loses at most four fifths of the corresponding step size. Both series converge with the displayed upper bounds. The proof sums differences of the same piecewise rational and affine function used in the paper. | [`Clock.Curve.accumulated_advance`](../Paper/Inverse/Moving/AccumulatedAdvance.lean#L29)<br>[All steps](PaperCoverage.lean#L1801-L1804) | None |
| [II 26.3](../II/paper.pdf#page=57) · A divisibility obstruction | The valuation is the exponent of two in the physical clock order. The block error estimate has numerator equal to the step at that index and denominator exactly ten times one plus the index. | [`Clock.Curve.valuation_obstruction`](../Paper/Inverse/Ancestors/ValuationObstruction.lean#L15)<br>[All steps](PaperCoverage.lean#L1805-L1808) | None |
| [II 26.4](../II/paper.pdf#page=57) · Interpolating the levels | A feasible complex assignment exists at each order. The same allowance bounds the matrix block error and every residual of the seven-unitary list by the maximum of the logarithmic and valuation terms. | [`Clock.Curve.clock_interpolation`](../Paper/Inverse/FixedOrder/ClockInterpolation.lean#L15)<br>[All steps](PaperCoverage.lean#L1809-L1812) | None |
| [II 26.5](../II/paper.pdf#page=58) · The fixed-order law | The output graph of the algebraic-input algorithm satisfies the lower and upper profile bounds for every positive physical order in all four fields. The upper window has an actual table at that exact order. The two-adic least-period law holds simultaneously. The graph uses Siegel through its strict compiler. At physical order 11d the two explicit sequences use j at least 1 and j at least 8. Every positive odd d has the fixed lower obstruction. | [`Joint.joint_realization`](../Paper/Inverse/OrderWindow/JointTheorem.lean#L18)<br>[All steps](PaperCoverage.lean#L1813-L1816) | [`Factor.SiegelFourSquares`](../Statement/Inverse/ScalarExtension/SquareCitation.lean#L15) |
| [II 27.1](../II/paper.pdf#page=59) · Power and logarithmic costs | The rational exponent and girth determine two numbered cubic graphs and their integer quotas. The laws include strict nonattainment, reciprocal bounds at zero, full-target costs for zero slack and the two-sided minimum bounds at every positive slack up to one. The compilation uses Siegel. At exponent one the square-root slack favors strict approximation for the first graph and a full table for the second. The power sum includes the initial position. For multiplier one the geometric sum is the number of steps. The other case gives the full exceptional-coordinate exponent. | [`Rates.two_rates`](../Paper/Inverse/RateGraph/TwoRates.lean#L19)<br>[All steps](PaperCoverage.lean#L1817-L1820) | [`Factor.SiegelFourSquares`](../Statement/Inverse/ScalarExtension/SquareCitation.lean#L15) |
| [II 28.1](../II/paper.pdf#page=61) · Complementary gaps | The halting and arbitrary c.e. cases both recover the degree of u and of 4 − u. Over the rationals the same shift is attained at every positive order. With the halting-game input and Siegel’s theorem, one fixed template now computes the cubic graph and its shift from the enumerator and the requested girth. One printer realizes the game schedule and the support and rank bounds without an outcome oracle. | [`Discount.complementary_gaps`](../Paper/Inverse/ContestSeries/ComplementaryGaps.lean#L16)<br>[All steps](PaperCoverage.lean#L1821-L1824) | [`Effective.MIPHalting`](../Statement/Foundations/GameCoding/LiteratureGames.lean#L24)<br>[`Factor.SiegelFourSquares`](../Statement/Inverse/ScalarExtension/SquareCitation.lean#L15) |
| [II 28.2](../II/paper.pdf#page=62) · Payment for a false reward | The bound uses the unnormalized ranks of the three registers and pays twice the total defect. Positive orders and their multiples are actual witnesses. The disjoint question lists prevent counting a rejecting pair in both directions. The combined theorem derives the contest alternatives from soundness and perfect consistency. | [`Payment.reward`](../Paper/Inverse/RewardModel/ExactRegister.lean#L16)<br>[All steps](PaperCoverage.lean#L1825-L1828) | None |
| [II 30.1](../II/paper.pdf#page=67) · Rounding upward once | Unitary rotation of the five diagonal effects preserves the sum and all ranks. The lower trace bound and the constructed upper bound agree at 2d plus the natural ceiling of the nonnegative real trace. | [`Rounding.five_effects`](../Paper/Inverse/Realization/TraceRounding.lean#L47)<br>[All steps](PaperCoverage.lean#L1829-L1832) | None |
| [II 31.1](../II/paper.pdf#page=69) · Independent degrees | A single template is fixed before either enumerator index, the rational exponent and the girth. The output includes the shift. Each Price packages the upper cut, Liouville approximation and both oracle reductions. One interval and two constants work for the four fields, with strict loss at least 1/d. Inputs are the halting games and Siegel’s theorem. The separate consequence about near-optimal orders uses real decision to maximize the strict score under a finite cap. Every computable order bound fails at arbitrarily large precisions when the second set is noncomputable. | [`CodeGraph.degree_algorithm`](../Paper/Inverse/EffectiveProgram/DegreeAlgorithm.lean#L10)<br>[All steps](PaperCoverage.lean#L1833-L1836) | [`Effective.MIPHalting`](../Statement/Foundations/GameCoding/LiteratureGames.lean#L24)<br>[`Factor.SiegelFourSquares`](../Statement/Inverse/ScalarExtension/SquareCitation.lean#L15) |
| [II 31.2](../II/paper.pdf#page=69) · Rational positive payment | The certificate slots use L in both the complex upper estimate and the rational attainment statement. The true witness uses all multiples of 8dL after approximating the answer projections and certifying the cross terms. The factor four multiplies the total failed rank. | [`Payment.rational_reward`](../Paper/Inverse/SoftRegisters/JointReward.lean#L17)<br>[All steps](PaperCoverage.lean#L1837-L1840) | None |
| [II 31.3](../II/paper.pdf#page=70) · A common strict cost | The interlaced bit series has the prescribed coefficients, sparse dates and known slot lengths. The game printer supplies genuine finite tables, and its finite lower estimate verifies Reads. Unitary repair over the original coefficient field follows by matching Gram matrices. The only external inputs are the halting games and Siegel’s theorem. | [`Discount.price_selection`](../Paper/Inverse/ContestSeries/PriceSelection.lean#L16)<br>[All steps](PaperCoverage.lean#L1841-L1844) | [`Effective.MIPHalting`](../Statement/Foundations/GameCoding/LiteratureGames.lean#L24)<br>[`Factor.SiegelFourSquares`](../Statement/Inverse/ScalarExtension/SquareCitation.lean#L15) |
| [II 32.1](../II/paper.pdf#page=71) · A series on one finite graph | A fixed interpreter maps any total nonempty graph sequence to one cubic output, including the integer shift, rational discount and computable dates. Finite and product lower bounds and the two supply lemmas discharge the controller hypotheses. All three values use the same timestamps. Siegel’s theorem supplies the field conversion. The printer is fixed before the field, matrix order and tracial model. Every finite prefix has a common order that works at all its positive multiples. | [`CodeGraph.series_algorithm`](../Paper/Inverse/EffectiveProgram/SeriesAlgorithm.lean#L9)<br>[All steps](PaperCoverage.lean#L1845-L1848) | [`Factor.SiegelFourSquares`](../Statement/Inverse/ScalarExtension/SquareCitation.lean#L15) |
| [II 32.2](../II/paper.pdf#page=72) · Reading a corner | The strict estimate uses unnormalized ranks and the corner identity H. Right support traces give the same estimate in the fixed product and in every finite matrix amplification with normalized trace. The coefficient is N + 1. Projection comparison and normal cuts are proved internally. | [`Payment.raw_payment`](../Paper/Inverse/CornerPayment/MatrixPayment.lean#L25)<br>[All steps](PaperCoverage.lean#L1849-L1852) | None |
| [II 32.3](../II/paper.pdf#page=74) · Uniform evaluation | For any computable covering enumeration and a given series, the lower and upper approximations prove the two equivalences for every oracle. They use ordinary real decision and the halting games. Constructing the cubic graph also uses Siegel. No compression theorem enters this corollary. | [`Discount.evaluation_graph`](../Paper/Inverse/SeriesGraph/SeparateReadings.lean#L17)<br>[All steps](PaperCoverage.lean#L1853-L1856) | [`RealInput.Ordinary`](../Statement/Foundations/RealInput/BinaryDecision.lean#L23)<br>[`Effective.MIPHalting`](../Statement/Foundations/GameCoding/LiteratureGames.lean#L24)<br>[`Factor.SiegelFourSquares`](../Statement/Inverse/ScalarExtension/SquareCitation.lean#L15) |
| [II 32.4](../II/paper.pdf#page=74) · One remaining upper comparison | The upper comparison reduces to both tests on one graph at one integer target. A negative threshold gives a positive gap. Real decision supplies the upper levels and compression gives hardness. Constructing the cubic graph also uses Siegel. The equivalences alone do not require the halting games. | [`Discount.criteria_graph`](../Paper/Inverse/SeriesGraph/SeparateReadings.lean#L27)<br>[All steps](PaperCoverage.lean#L1857-L1860) | [`RealInput.Ordinary`](../Statement/Foundations/RealInput/BinaryDecision.lean#L23)<br>[`Effective.MNYCompression`](../Statement/Foundations/GameCoding/LiteratureGames.lean#L60)<br>[`Factor.SiegelFourSquares`](../Statement/Inverse/ScalarExtension/SquareCitation.lean#L15) |

</details>

<details>
<summary>Volume III · 52 numbered results</summary>

| Result | Scope of the formal result | Lean proofs | Registered inputs |
| --- | --- | --- | --- |
| [III 2.1](../III/paper.pdf#page=4) · Worst minimum dimension | The maximum lies in the set of minima. The upper and lower constructions cover zero tolerance and small n as well as the stated degree, group-size and aspect thresholds. The metric construction uses p = 1 + ceil(1 / gamma). The padding proof also covers the radius of the original signed simplices and keeps every original pairwise distance. | [`Bounds.Worst.real_gram`](../Paper/Bounds/WorstCase/WorstDimension.lean#L38)<br>[All steps](PaperCoverage.lean#L1864-L1867) | None |
| [III 3.1](../III/paper.pdf#page=5) · Common frames | Both directions of each test use one family of frames. The pairwise lower bound retains both the larger and the smaller budget. The uniform tolerance bound includes zero load and order zero. The remark after the error bound follows by specializing to a common index of the algebraic sequences. Algebraicity of the tested cross-block entries and the endpoints suffices, even for a degenerate interval. | [`Bounds.common_frames`](../Theoretical/Bounds/Compression/Compression.lean#L16)<br>[All steps](PaperCoverage.lean#L1868-L1871) | None |
| [III 3.2](../III/paper.pdf#page=6) · An available coefficient | The normalized trace pairing lies in [0,1] by positivity and the lower bounds on the two projection ranks. | [`Bounds.beta_mem`](../Theoretical/Bounds/Compression/FreeSpace.lean#L90)<br>[All steps](PaperCoverage.lean#L1872-L1875) | None |
| [III 3.3](../III/paper.pdf#page=6) · Covariance | The sums of self and cross products of tangent directions are computed over both fields. The orthogonality condition places the directions in the tangent space. | [`Bounds.direction_orthogonal`](../Theoretical/Bounds/Compression/Directions.lean#L29)<br>[All steps](PaperCoverage.lean#L1876-L1879) | None |
| [III 3.4](../III/paper.pdf#page=6) · Exact variation | The frame identity and the exact Gram variation hold at every nonnegative parameter. The inverse factors remain on both sides of the full cross term. | [`Bounds.direction_variation`](../Paper/Bounds/Frames/CompleteVariation.lean#L37)<br>[All steps](PaperCoverage.lean#L1880-L1883) | None |
| [III 3.5](../III/paper.pdf#page=7) · Uniform error | A single realization satisfies all absolute error bounds. Absolute homogeneity transfers the radial estimate to the stated relative error. | [`Bounds.uniform_error`](../Paper/Bounds/Frames/GroupBudget.lean#L15)<br>[All steps](PaperCoverage.lean#L1884-L1887) | None |
| [III 4.1](../III/paper.pdf#page=7) · Hard groups | Each group factors through its column span. Within-group Grams are exact, and the two orientations of every cross-group test use a common scalar. | [`Bounds.hard_group_frames`](../Paper/Bounds/Frames/SymmetricFrames.lean#L91)<br>[All steps](PaperCoverage.lean#L1888-L1891) | None |
| [III 4.2](../III/paper.pdf#page=8) · No contraction | One configuration in the stated dimension preserves all hard distances and satisfies the one-sided interval on every soft edge. The extra color coordinates offset the possible loss from radial contraction. The distance statement and the squared estimates use the same points. | [`Bounds.Worst.metric_output`](../Paper/Bounds/WorstCase/InstanceBounds.lean#L41)<br>[All steps](PaperCoverage.lean#L1892-L1895) | None |
| [III 5.1](../III/paper.pdf#page=8) · Support reduction | Affine maps on the self-adjoint subspace take values in q real coordinates. Extension of the linear part preserves every affine value under rank reduction. The real and complex counts are m(m+1) ≤ 2q and m² ≤ q. | [`Bounds.Reduction.real_support`](../Theoretical/Bounds/ExactTests/SupportReduction.lean#L16)<br>[All steps](PaperCoverage.lean#L1896-L1899) | None |
| [III 5.2](../III/paper.pdf#page=9) · Square-root bound | The real and complex counts use the separate block widths. The uniform bounds reduce the squared ranks to n times (Delta + 2) or (Delta + 1) times r squared. Distance constraints count each edge once. | [`Bounds.Reduction.real_frames`](../Paper/Bounds/Frames/ExactFrames.lean#L16)<br>[All steps](PaperCoverage.lean#L1900-L1903) | None |
| [III 6.1](../III/paper.pdf#page=9) · Internal graphs | The finite counting argument uses ten permutations and removes loops and repeated edges. Transport to arbitrary finite vertex sets and the family of deleted-index sets gives degree at most 20 and expansion at least 1/10. The finite search enumerates edge sets and checks the cut inequalities over integers. | [`Bounds.Expanders.internal_graph`](../Paper/Bounds/Sparse/FiniteExpander.lean#L35)<br>[All steps](PaperCoverage.lean#L1904-L1907) | None |
| [III 6.2](../III/paper.pdf#page=10) · Scalar Poincaré inequality | Incident and crossing edge counts equal the two indicator sums on an orientation of a simple graph. Finite coarea and the two parts about a median give the variance estimate with 2D/h². A single graph on any specified finite ordered vertex set realizes h = 1/10, D = 20 and C = 4000. | [`Bounds.Expansion.poincare`](../Theoretical/Bounds/Expansion/Expansion.lean#L173)<br>[All steps](PaperCoverage.lean#L1908-L1911) | [`Bounds.Expansion`](../Statement/Bounds/Sparse/Graph.lean#L16) |
| [III 6.3](../III/paper.pdf#page=10) · Projection moment bound | The scalar inequality and the internal edge counts are given here. The counts imply D ≥ 0 when k ≥ 2. Only off-diagonal ports need projections. The trace bound gives coefficients 6 and 3. For the construction a degree-21 graph is chosen before any field, rank, projections or tolerances. | [`Bounds.ClusterTests.lower`](../Theoretical/Bounds/Weights/GramLower.lean#L75)<br>[All steps](PaperCoverage.lean#L1912-L1915) | [`Bounds.Poincare`](../Statement/Bounds/Geometry/Definitions.lean#L87)<br>[`Bounds.ClusterTests`](../Statement/Bounds/Geometry/Definitions.lean#L96) |
| [III 6.4](../III/paper.pdf#page=11) · Gram tests | The rank bound uses coefficient 24 on near-identity errors. Matching blocks of norm at most b add 3b² to the error term, with b = 0 giving exact matches. The ordinary edge and cut counts suffice for any supplied internal graphs, even when the window exceeds one. | [`Bounds.Sparse.gram_obstruction`](../Paper/Bounds/Sparse/SparseInput.lean#L45)<br>[All steps](PaperCoverage.lean#L1916-L1919) | None |
| [III 7.1](../III/paper.pdf#page=12) · Signed simplex construction | The signed simplex uses two copies of Fin p. All squared energies are in [1,min(Phi²,2)], and the barycentric readout works in every target dimension with cross error 12 epsilon / gamma. | [`Bounds.Simplex.signed_simplex`](../Paper/Bounds/Sparse/SignedSimplex.lean#L13)<br>[All steps](PaperCoverage.lean#L1920-L1923) | None |
| [III 7.2](../III/paper.pdf#page=12) · Metric obstruction | Only off-diagonal labels enter the test. The sparse construction has 2p k(k-1) labels, group size at most 4p and degree at most 44p-1. Its lower bound uses C = 4000 and D = 20. | [`Bounds.Sparse.metric_obstruction`](../Paper/Bounds/Sparse/SparseInput.lean#L14)<br>[All steps](PaperCoverage.lean#L1924-L1927) | None |
| [III 8.1](../III/paper.pdf#page=14) · Weighted projection certificate | For given internal graphs double counting gives the edge budget from D alone. Only rows with at least two active ports require a scalar estimate. The 2-by-2 example explains the signs of κ and C. The construction fixes one orientation on each row, one matching and one graph before all tolerances. This graph realizes the stated counts, all projection estimates at C = 4000 and D = 20, both dimension bounds and the zero-window equality. Each empty row retains an isolated vertex. The matrix size example, the all-ones specialization and the tensor powers of the Petersen instance have separate proofs. For any supplied internal edge sets satisfying the ordinary degree and cut inequalities, a separate theorem gives the unscaled lower bound, the original dimension and the ceiling at load 22r for the same graph. | [`Bounds.Weighted.fixed_graph`](../Paper/Bounds/Weights/WeightedInstance.lean#L64)<br>[All steps](PaperCoverage.lean#L1928-L1931) | [`Bounds.Poincare`](../Statement/Bounds/Geometry/Definitions.lean#L87) |
| [III 9.1](../III/paper.pdf#page=15) · Two degree bounds | The two degree bounds apply without hard adjacencies and allow aspect 1. The construction combines a sampled output with the near-isometric bound using the same feasibility predicate. | [`Bounds.Local.two_degrees`](../Paper/Bounds/LocalMaps/TwoDegrees.lean#L21)<br>[All steps](PaperCoverage.lean#L1932-L1935) | None |
| [III 9.2](../III/paper.pdf#page=16) · Local linear maps | The loss is the squared Frobenius distance between the two maps plus the two squared errors in length. The same maps work on every edge. Controlling both binary outcomes gives the stronger numerator 32 log Δ + 1473, which also implies the bound with numerator 48 log Δ + 2329 for every positive degree bound. | [`Bounds.Local.local_maps`](../Paper/Bounds/LocalMaps/LinearMaps.lean#L18)<br>[All steps](PaperCoverage.lean#L1936-L1939) | None |
| [III 10.1](../III/paper.pdf#page=19) · A slack in the score | The actual and closed costs use extended-real infima and suprema, including empty fibers. Positive slack gives the comparison, attainment gives equality, and the closure formula follows by taking the supremum over the slack. Example 10.2 has a separate entry in the passage index. | [`Bounds.Experiment.inverse_slack`](../Paper/Bounds/Profiles/InverseCost.lean#L37)<br>[All steps](PaperCoverage.lean#L1940-L1943) | None |
| [III 10.3](../III/paper.pdf#page=21) · Padding with an optional second table | Direct sums combine the two exact-order values, including zero remainder. The cap comparison uses an unused block of at most B−1 dimensions and holds even when the cap exceeds the target order. | [`Bounds.padding`](../Paper/Bounds/Profiles/Padding.lean#L33)<br>[All steps](PaperCoverage.lean#L1944-L1947) | None |
| [III 11.1](../III/paper.pdf#page=22) · Pole depth and input index | The local Smith bases exist for the given rectangular matrix. Split integral factors give the finite support bound. In arbitrary p-adic Smith coordinates the kernel of the residue map is exactly the input subgroup. The quotient exponent and its cardinality recover the maximum and sum of the negative depths. The finite enumeration that follows uses the division-free integer trace test. Section 11 also gives a second test by Schur elimination. The proof identifies each surviving entry by a bordered minor, bounds the numerator and denominator lengths and handles nonzero rows at zero pivots. The test works for Hermitian matrices with rational real and imaginary parts. On rejection a negative witness exists in the same field. The bounds cover the stored fractions and the integer operations before reduction. The Schur test and the trace recurrence agree on the grid trials. | [`Bounds.LocalIndex.diagonal_poles`](../Paper/Bounds/LocalIndex/SmithIndex.lean#L24)<br>[All steps](PaperCoverage.lean#L1948-L1951) | None |
| [III 12.1](../III/paper.pdf#page=26) · Two losses on one table | Membership is equivalent to a single sequence with both coordinate limits and vanishing trace error. Compactness, convexity, and attainment of the largest first coordinate use that same set. | [`Bounds.Loss.region_theorem`](../Paper/Bounds/Profiles/TwoLosses.lean#L63)<br>[All steps](PaperCoverage.lean#L1952-L1955) | None |
| [III 12.2](../III/paper.pdf#page=27) · A minimum over two simultaneous losses | All three extrema are taken on the same region. The oriented two-copy example has gap 2 and minimum at least 4 on the maximal-score face, with each edge counted once. | [`Bounds.Loss.single_face_example`](../Paper/Bounds/Profiles/SingleFace.lean#L11)<br>[All steps](PaperCoverage.lean#L1956-L1959) | None |
| [III 12.3](../III/paper.pdf#page=27) · Scaling the whole region | For loopless relations the reverse scaling averages over all copy selectors by a direct sum. The region scales by k and k², and the face inequality is strict for positive gap and k &gt; 1. | [`Bounds.Loss.region_copies`](../Paper/Bounds/Profiles/CloneRegion.lean#L60)<br>[All steps](PaperCoverage.lean#L1960-L1963) | None |
| [III 13.1](../III/paper.pdf#page=29) · Orthonormalization after finite amplification | One positive multiplier works for every input matrix over the chosen field. The two matrix identities give both inclusions for the amplified range, so the same multiplier applies to a concatenation spanning the family. | [`Factor.common_amplification`](../Theoretical/Inverse/Forms/CommonGram.lean#L25)<br>[All steps](PaperCoverage.lean#L1964-L1967) | None |
| [III 13.2](../III/paper.pdf#page=31) · Spectral certificate | The spectral and packing caps use the same positive order bound. The two cost inequalities use extended naturals to allow infeasibility, and the exact equalities at zero are separate conclusions. | [`Bounds.Spectral.spectral_cap`](../Paper/Bounds/Spectra/SpectralCap.lean#L18)<br>[All steps](PaperCoverage.lean#L1968-L1971) | None |
| [III 14.1](../III/paper.pdf#page=33) · Two spectral readings | The shifted determinant identity gives the finite reading. The suprema of the limiting mass and of the moving potential distinguish the strict endpoint of the indicated field from the complex soft endpoint. | [`Bounds.LogPotential.shifted`](../Theoretical/Bounds/Heights/LogPolynomial.lean#L18)<br>[All steps](PaperCoverage.lean#L1972-L1975) | None |
| [III 14.2](../III/paper.pdf#page=34) · Scalar bound | The natural-log estimate assumes x positive and 0 &lt; s &lt; 1, with the additive constant 1 / (exp 1 times log 2). | [`Bounds.LogPotential.scalar_bound`](../Theoretical/Bounds/Heights/ScalarLog.lean#L49)<br>[All steps](PaperCoverage.lean#L1976-L1979) | None |
| [III 14.3](../III/paper.pdf#page=34) · Penalized potential | The algebraic endpoint is a supremum over actual real algebraic tables. The Gram factor and table constructions identify its exact spectral reading. The first price uses relative height in the entry field and the second divides by the splitting-field degree before multiplying by the entry-field degree. Every strict lower test on the liminf holds eventually. | [`Bounds.Spectral.rational_price`](../Paper/Bounds/Arithmetic/HeightLaw.lean#L19)<br>[All steps](PaperCoverage.lean#L1980-L1983) | None |
| [III 15.1](../III/paper.pdf#page=35) · Capacity comparison | The padding and length are selected before the field and prime. Full tables impose the edge and clique conditions. The measured corner alone is localized, with scale (16k)² / (t(t+1)). Both infima and the trace threshold concern the original endpoints. On the given table the coordinate projection at the left endpoint recovers an axis basis over the original field, so the exact compression and both readings hold at D = (t + 2)s before any repetition. | [`Bounds.Capacity.capacity_comparison`](../Paper/Bounds/EndpointTest/CapacityComparison.lean#L15)<br>[All steps](PaperCoverage.lean#L1984-L1987) | None |
| [III 15.2](../III/paper.pdf#page=36) · The exact and small spectral subspaces | Rank nullity gives the kernel dimension. Cutting the actual positive defect at eta produces a complex table in the same order with error 4 n b² k sqrt(eta) when k sqrt(eta) &lt; 1/2. | [`Bounds.Capacity.kernel_strict`](../Paper/Bounds/KernelPacking/KernelStrict.lean#L14)<br>[All steps](PaperCoverage.lean#L1988-L1991) | None |
| [III 15.3](../III/paper.pdf#page=36) · Filling the available columns | The constructed order is divisible by the input order. The mask is coordinate and has the required fraction. One orientation per edge gives the factor \|E\| b² k² w² in the order bound on the residual. | [`Bounds.Capacity.exact_fill`](../Paper/Bounds/ColumnPlacement/ExactFill.lean#L14)<br>[All steps](PaperCoverage.lean#L1992-L1995) | None |
| [III 15.4](../III/paper.pdf#page=38) · Orthogonal approximation | Membership in the closure is proved for every real determinant-one orthogonal matrix in dimension at least five. Each congruence entry is a multiple of the given positive modulus in the single-prime localization. | [`Bounds.Congruence.orthogonal_approximation`](../Paper/Bounds/Congruence/OrthogonalApproximation.lean#L14)<br>[All steps](PaperCoverage.lean#L1996-L1999) | None |
| [III 15.5](../III/paper.pdf#page=40) · The price of one edge | The schedule specifies the padding and a price on every table at each positive rational target. Its only price assumptions are the determinant lower bound and zero on coordinate corners. Existence of schedules and the inner infimum identity are proved separately. The two finite-group examples use no cited input. The adjacent cubic examples `joint_spread` and `zero_bill` use Siegel through II 9.1 and are checked separately. | [`Bounds.Capacity.edge_price`](../Paper/Bounds/EdgeValue/EdgePrice.lean#L16)<br>[All steps](PaperCoverage.lean#L2000-L2003) | None |
| [III 16.1](../III/paper.pdf#page=41) · Following a strict initial table | The constructed path solves the differential equation at every nonnegative time with the given initial projections. Rank conservation, the negative sum of squares with coefficient 2/R, and both value bounds hold on that path. | [`Bounds.Flow.flow_exists`](../Paper/Bounds/Flow/Dissipation.lean#L26)<br>[All steps](PaperCoverage.lean#L2004-L2007) | None |
| [III 16.2](../III/paper.pdf#page=42) · Two volume identities | The transported matrix and its inverse solve their respective differential equations. Both logarithmic determinants are evaluated on those same matrices for all positive terminal times. | [`Bounds.Flow.two_volumes`](../Paper/Bounds/Volume/MovingMetric.lean#L64)<br>[All steps](PaperCoverage.lean#L2008-L2011) | None |
| [III 17.1](../III/paper.pdf#page=43) · The order of the long-time and dimension limits | The lifted table has order d plus total rank, preserves each rank, has exact edges, and is compared in operator norm to the zero-padded initial projections. | [`Bounds.Flow.lift_packing`](../Paper/Bounds/Flow/LiftPacking.lean#L55)<br>[All steps](PaperCoverage.lean#L2012-L2015) | None |
| [III 17.2](../III/paper.pdf#page=44) · Dynamical gap | Each strict start has a limiting reading. The restricted suprema converge to the strict caps. The unrestricted limit is the soft endpoint and the supremum of individual limits is the strict endpoint. | [`Bounds.Flow.dynamical_gap`](../Paper/Bounds/FlowLimits/OrderExchange.lean#L40)<br>[All steps](PaperCoverage.lean#L2016-L2019) | None |
| [III 18.1](../III/paper.pdf#page=44) · A correction measured by positive inertia | The spaces are finite-dimensional real inner product spaces. The factorization bounds the operator norm by 1/p and the remainder rank by the positive index of UU\* minus TT\*/p². | [`Bounds.Inertia.factor_inertia`](../Paper/Bounds/Inertia/InertiaFactor.lean#L19)<br>[All steps](PaperCoverage.lean#L2020-L2023) | None |
| [III 18.2](../III/paper.pdf#page=47) · Two optimizations at one time | The full-rank condition on the sum of the initial projections removes unused coordinates. The penalty integrates the spectral inertia cost to nT with parameter 5 n² T. The two suprema have separate limit proofs. | [`Bounds.Budget.simultaneous_optimizations`](../Paper/Bounds/Observation/TimeDifference.lean#L46)<br>[All steps](PaperCoverage.lean#L2024-L2027) | None |
| [III 18.3](../III/paper.pdf#page=47) · Two finite-time estimates | A single positive plateau window gives both upper estimates at all T at least one. The lower bounds assume attainment and, for the lossless case, the mass identity on the initial ranges. | [`Bounds.Budget.finite_time_estimates`](../Paper/Bounds/Observation/TimeEstimate.lean#L38)<br>[All steps](PaperCoverage.lean#L2028-L2031) | None |
| [III 18.4](../III/paper.pdf#page=48) · Dimension at long observation times | Every graph with the two order estimates satisfies the stated threshold and order bounds. The existence of the neutral cubic family uses Siegel's four-square input through Volume II, Theorem 9.1. The observation argument itself uses neither Siegel nor the construction. | [`Bounds.Flow.neutral_observation`](../Paper/Bounds/Observation/NeutralFlow.lean#L18)<br>[All steps](PaperCoverage.lean#L2032-L2035) | [`Factor.SiegelFourSquares`](../Statement/Inverse/ScalarExtension/SquareCitation.lean#L15) |
| [III 19.1](../III/paper.pdf#page=49) · Certificate and construction | Readout, the lower bound on certificate size, and construction from each input give both bounds on the extended-real infimum. The proof works even without monotonicity. | [`Bounds.Experiment.certificate`](../Paper/Bounds/Profiles/InverseCost.lean#L70)<br>[All steps](PaperCoverage.lean#L2036-L2039) | None |
| [III 20.1](../III/paper.pdf#page=50) · The cost of a tree of Gram matrices | The enumeration starts from a finite tree and connected column supports. Every parent edge is a bridge, forcing earlier shared columns into the parent. Adjacent agreement then gives the row bounds. The width and sharpness statements need no isotropy assumption. For real and complex entries `exact_tree_rank` proves the minimum without Meyer. The separate examples cover a path and a triangle. | [`Bounds.Bag.tree_gram`](../Paper/Bounds/GramTree/TreeGram.lean#L41)<br>[All steps](PaperCoverage.lean#L2040-L2043) | [`Bounds.Bag.MeyerDiagonal`](../Statement/Bounds/GramTree/GramTreeData.lean#L21) |
| [III 20.2](../III/paper.pdf#page=51) · One bag | Diagonal splitting gives a factor over the specified field. Rational compression of the diagonal uses four free lengths, Gaussian compression uses two, and the continuous fields use a single length. | [`Bounds.Bag.one_bag`](../Paper/Bounds/GramTree/OneBag.lean#L18)<br>[All steps](PaperCoverage.lean#L2044-L2047) | [`Bounds.Bag.MeyerDiagonal`](../Statement/Bounds/GramTree/GramTreeData.lean#L21) |
| [III 20.3](../III/paper.pdf#page=51) · Aligning a separator | A unitary reflection matches one pair of columns at a time while fixing the preceding columns. No nonsingularity of the separator Gram matrix or arithmetic isotropy hypothesis is needed. | [`Alignment.align`](../Theoretical/Foundations/Coefficients/Alignment.lean#L79)<br>[All steps](PaperCoverage.lean#L2048-L2051) | None |
| [III 21.1](../III/paper.pdf#page=53) · A common scale for the two constructions | The original input has the aspect bound on all pairs. Both inequalities hold on the same distance instance, with the per-vertex soft sum, the 12/h readout, and the stated common tolerance multiplier. | [`Bounds.Bridge.original_points`](../Paper/Bounds/Bridge/ReservePoints.lean#L16)<br>[All steps](PaperCoverage.lean#L2052-L2055) | None |
| [III 21.2](../III/paper.pdf#page=54) · The weighted bound in distances | The port graph, the scalar test, and a bounded-aspect input precede the universal tolerance. Both constants are explicit and the neighbor count is at most 2p(2r + 20)−1. One fixed weighted instance works in every window. For the tensor example the threshold is (2/5)^q. | [`Bounds.Port.fixed_distance`](../Paper/Bounds/Bridge/FixedDistance.lean#L16)<br>[All steps](PaperCoverage.lean#L2056-L2059) | None |
| [III 22.1](../III/paper.pdf#page=54) · Labels and a simplex in the same space | The regular simplex and all labels use the same dimension. The bound is 32 chi log(2+n) / u² and the correlations are strict for distinct labels and for anchor-label pairs. | [`Bounds.Anchor.labels_simplex`](../Paper/Bounds/Anchors/AnchorScale.lean#L20)<br>[All steps](PaperCoverage.lean#L2060-L2063) | None |
| [III 22.2](../III/paper.pdf#page=55) · Exact subtraction | At each order m the marked distance feasibility is equivalent to m at least B and Gram feasibility at m−B. The bounded-aspect input is fixed before choosing the signs and nonnegative errors. | [`Bounds.Anchor.exact_subtraction`](../Paper/Bounds/Anchors/ExactSubtraction.lean#L22)<br>[All steps](PaperCoverage.lean#L2064-L2067) | None |
| [III 22.3](../III/paper.pdf#page=56) · Fixed ranks | The profile may have zero entries but has positive total rank. Each marked block is −2b² times the cross Gram. Both the trace and operator norm identities use the residual order m−B, and the converse handles any projections of the prescribed ranks. | [`Bounds.Anchor.fixed_profile`](../Paper/Bounds/MarkedFrames/FixedProfile.lean#L23)<br>[All steps](PaperCoverage.lean#L2068-L2071) | None |

</details>

## Arguments in the text

The [passage register](Passages.lean) covers the 84 sections, including examples and estimates used between numbered results. A passage number opens its list of proofs and inputs. Each page link goes to the start of the argument. An intermediate estimate can require a hypothesis that its application proves.

<details>
<summary>Volume I · 206 passages</summary>

| Passage | Section and page | Argument |
| --- | --- | --- |
| [P001](Passages.lean#L40-L42) | [§1, p. 3](../I/paper.pdf#page=3) | The two-question obstruction and the ceiling test |
| [P002](Passages.lean#L43-L47) | [§1, p. 3](../I/paper.pdf#page=3) | Lexicographic order and realization by local rules |
| [P003](Passages.lean#L48-L51) | [§1, p. 4](../I/paper.pdf#page=4) | Initial and terminal outputs in a bounded transcript list |
| [P004](Passages.lean#L52-L54) | [§1, p. 4](../I/paper.pdf#page=4) | Four comparisons between consecutive flip blocks |
| [P005](Passages.lean#L55-L58) | [§1, p. 4](../I/paper.pdf#page=4) | Fixed-order maxima and the projective supremum |
| [P006](Passages.lean#L59-L62) | [§1, p. 4](../I/paper.pdf#page=4) | Classical reduction for a commuting family |
| [P007](Passages.lean#L63-L68) | [§1, p. 5](../I/paper.pdf#page=5) | Complete measurements, column ranks and the three independence parameters |
| [P008](Passages.lean#L72-L80) | [§2, p. 5](../I/paper.pdf#page=5) | Ordering the real and separating records |
| [P009](Passages.lean#L81-L88) | [§2, p. 6](../I/paper.pdf#page=6) | Folding conflict fibres without changing total rank |
| [P010](Passages.lean#L89-L94) | [§2, p. 6](../I/paper.pdf#page=6) | Circuit size and endpoint bits for the explicit graph |
| [P011](Passages.lean#L98-L103) | [§3, p. 6](../I/paper.pdf#page=6) | The parity obstruction and five compatible contexts |
| [P012](Passages.lean#L104-L113) | [§3, p. 6](../I/paper.pdf#page=6) | Products of the nine sign observables |
| [P013](Passages.lean#L114-L118) | [§3, p. 7](../I/paper.pdf#page=7) | The 24 assignments, order-four packing and 55-coordinate clock |
| [P014](Passages.lean#L119-L122) | [§3, p. 7](../I/paper.pdf#page=7) | The diagonal reward at every positive slot count, including shared randomness |
| [P015](Passages.lean#L123-L133) | [§3, p. 7](../I/paper.pdf#page=7) | Joint probabilities on dedicated slots and the inactive answer |
| [P016](Passages.lean#L134-L140) | [§3, p. 8](../I/paper.pdf#page=8) | The exact reward from five lines in the plane |
| [P017](Passages.lean#L141-L149) | [§3, p. 8](../I/paper.pdf#page=8) | The pentagon separates the reward from the packing bound |
| [P018](Passages.lean#L150-L154) | [§3, p. 8](../I/paper.pdf#page=8) | Planar witnesses for the odd-cycle thresholds |
| [P019](Passages.lean#L155-L163) | [§3, p. 9](../I/paper.pdf#page=9) | A nonzero kernel vector and the angular obstruction |
| [P020](Passages.lean#L164-L169) | [§3, p. 9](../I/paper.pdf#page=9) | The first jump on the pentagon and its limiting value |
| [P021](Passages.lean#L173-L179) | [§4, p. 10](../I/paper.pdf#page=10) | A single charge per edge and nonnegativity of the normalized trace |
| [P022](Passages.lean#L180-L186) | [§4, p. 10](../I/paper.pdf#page=10) | Odd-cycle penalties and the pentagon threshold |
| [P023](Passages.lean#L187-L192) | [§4, p. 11](../I/paper.pdf#page=11) | Rank-preserving folding with a positive window |
| [P024](Passages.lean#L193-L197) | [§4, p. 11](../I/paper.pdf#page=11) | Equivalence of the signed and graph endpoint questions |
| [P025](Passages.lean#L201-L206) | [§5, p. 11](../I/paper.pdf#page=11) | Row completeness and the fixed-target score |
| [P026](Passages.lean#L207-L216) | [§5, p. 12](../I/paper.pdf#page=12) | Edge contexts, unique marginals and the oracular order test |
| [P027](Passages.lean#L217-L223) | [§5, p. 12](../I/paper.pdf#page=12) | Deciding each order and enumerating arbitrary integer thresholds |
| [P028](Passages.lean#L224-L233) | [§5, p. 12](../I/paper.pdf#page=12) | Adjacency encodings, reversed edges and the fixed obstruction for a loop |
| [P029](Passages.lean#L234-L243) | [§5, p. 12](../I/paper.pdf#page=12) | The odd graph reduction and the length of the signed input |
| [P030](Passages.lean#L244-L248) | [§5, p. 13](../I/paper.pdf#page=13) | What a computable bound for every attainable instance would decide |
| [P031](Passages.lean#L249-L255) | [§5, p. 13](../I/paper.pdf#page=13) | Changing the order of the slack and tolerance quantifiers |
| [P032](Passages.lean#L256-L269) | [§5, p. 13](../I/paper.pdf#page=13) | The difference between nonattainment and a uniform deficit |
| [P033](Passages.lean#L273-L276) | [§6, p. 13](../I/paper.pdf#page=13) | A common realization for cost, error and score |
| [P034](Passages.lean#L277-L282) | [§6, p. 14](../I/paper.pdf#page=14) | The three readings in the projection model |
| [P035](Passages.lean#L283-L285) | [§6, p. 14](../I/paper.pdf#page=14) | Compactness and a maximizing zero-error witness |
| [P036](Passages.lean#L286-L289) | [§6, p. 15](../I/paper.pdf#page=15) | One tolerance for all caps and replacement at the same budget |
| [P037](Passages.lean#L290-L292) | [§6, p. 15](../I/paper.pdf#page=15) | The first-budget example |
| [P038](Passages.lean#L293-L296) | [§6, p. 15](../I/paper.pdf#page=15) | Finite-ticket realizations of the three interval types |
| [P039](Passages.lean#L297-L300) | [§6, p. 16](../I/paper.pdf#page=16) | Which discrepancies occur in the two fixed graphs |
| [P040](Passages.lean#L304-L307) | [§7, p. 16](../I/paper.pdf#page=16) | All attainable rank sums for one edge |
| [P041](Passages.lean#L308-L311) | [§7, p. 16](../I/paper.pdf#page=16) | The rank cut at seven eighths in orders four and eight |
| [P042](Passages.lean#L312-L315) | [§7, p. 16](../I/paper.pdf#page=16) | Escaping precision at a fixed physical order |
| [P043](Passages.lean#L319-L323) | [§8, p. 16](../I/paper.pdf#page=16) | Coefficient restrictions, trace and the graph price |
| [P044](Passages.lean#L324-L326) | [§8, p. 17](../I/paper.pdf#page=17) | Order, cap and the least feasible cost |
| [P045](Passages.lean#L327-L332) | [§8, p. 17](../I/paper.pdf#page=17) | Direct sums and convergence of the uncapped ranks |
| [P046](Passages.lean#L333-L338) | [§8, p. 18](../I/paper.pdf#page=18) | Rational approximation of the range projections |
| [P047](Passages.lean#L339-L347) | [§8, p. 18](../I/paper.pdf#page=18) | Realification of a table, with its ranks and norms |
| [P048](Passages.lean#L348-L353) | [§8, p. 18](../I/paper.pdf#page=18) | Field independence after opening the window |
| [P049](Passages.lean#L357-L360) | [§9, p. 18](../I/paper.pdf#page=18) | A common clearing integer for both coordinates |
| [P050](Passages.lean#L361-L366) | [§9, p. 19](../I/paper.pdf#page=19) | The strict denominator threshold and its equality case |
| [P051](Passages.lean#L367-L375) | [§9, p. 19](../I/paper.pdf#page=19) | Rounding the basis and bounding its Gram inverse |
| [P052](Passages.lean#L376-L379) | [§9, p. 20](../I/paper.pdf#page=20) | Stabilization of all vertex ranks |
| [P053](Passages.lean#L380-L383) | [§9, p. 20](../I/paper.pdf#page=20) | Exclusion at small denominators and realization at a sufficiently large budget |
| [P054](Passages.lean#L387-L390) | [§10, p. 20](../I/paper.pdf#page=20) | Orientation invariance of the bad singular-value count |
| [P055](Passages.lean#L391-L394) | [§10, p. 21](../I/paper.pdf#page=21) | The sharp edge threshold for a rational pair |
| [P056](Passages.lean#L395-L400) | [§10, p. 21](../I/paper.pdf#page=21) | Spectral repair and the trace limit |
| [P057](Passages.lean#L401-L406) | [§10, p. 22](../I/paper.pdf#page=22) | The two normalizations of the vertex residual |
| [P058](Passages.lean#L407-L414) | [§10, p. 22](../I/paper.pdf#page=22) | A change of vertex normalization on one edge |
| [P059](Passages.lean#L415-L420) | [§10, p. 22](../I/paper.pdf#page=22) | The exact deficit identity and the band count |
| [P060](Passages.lean#L424-L429) | [§11, p. 23](../I/paper.pdf#page=23) | Two causes of unbounded order cost |
| [P061](Passages.lean#L430-L434) | [§11, p. 23](../I/paper.pdf#page=23) | Point costs below, between and above the endpoints |
| [P062](Passages.lean#L435-L440) | [§11, p. 23](../I/paper.pdf#page=23) | Escaping targets and interval widths |
| [P063](Passages.lean#L441-L445) | [§11, p. 24](../I/paper.pdf#page=24) | Exchanging the two price limits |
| [P064](Passages.lean#L446-L448) | [§11, p. 24](../I/paper.pdf#page=24) | A positive lower bound for every nonempty graph |
| [P065](Passages.lean#L449-L454) | [§11, p. 24](../I/paper.pdf#page=24) | Fixed-order precision and the plateau example |
| [P066](Passages.lean#L458-L463) | [§12, p. 25](../I/paper.pdf#page=25) | The positive semidefinite feasibility test over the reals |
| [P067](Passages.lean#L464-L483) | [§12, p. 25](../I/paper.pdf#page=25) | Removing signed rational constants from the decision problem |
| [P068](Passages.lean#L484-L490) | [§12, p. 25](../I/paper.pdf#page=25) | Algebraic sampling by simple-root lifting |
| [P069](Passages.lean#L491-L495) | [§12, p. 25](../I/paper.pdf#page=25) | Parallel and adaptive rank queries and the rational answer |
| [P070](Passages.lean#L496-L508) | [§12, p. 25](../I/paper.pdf#page=25) | Schur elimination and a negative quadratic witness on rejection |
| [P071](Passages.lean#L509-L521) | [§12, p. 26](../I/paper.pdf#page=26) | The division-free integer recurrence and the same edge decision |
| [P072](Passages.lean#L522-L531) | [§12, p. 26](../I/paper.pdf#page=26) | Bit bounds for rational verification and bounded search |
| [P073](Passages.lean#L532-L539) | [§12, p. 26](../I/paper.pdf#page=26) | Short clauses, padding and the order-one and cap-one reductions |
| [P074](Passages.lean#L540-L549) | [§12, p. 26](../I/paper.pdf#page=26) | Empty equation lists and unused variables in the eleven-axis construction |
| [P075](Passages.lean#L550-L557) | [§12, p. 27](../I/paper.pdf#page=27) | The commuting dummy, the character and the even real order |
| [P076](Passages.lean#L558-L565) | [§12, p. 27](../I/paper.pdf#page=27) | The finite sets of variables in the equation and in ETR-INV |
| [P077](Passages.lean#L566-L574) | [§12, p. 27](../I/paper.pdf#page=27) | Single-machine composition and intermediate stack lengths |
| [P078](Passages.lean#L575-L583) | [§12, p. 27](../I/paper.pdf#page=27) | A lower bound on the order at a feasible window |
| [P079](Passages.lean#L584-L591) | [§12, p. 28](../I/paper.pdf#page=28) | The small-window test at a failed cap |
| [P080](Passages.lean#L595-L598) | [§13, p. 28](../I/paper.pdf#page=28) | The strict lower cut and a witness with positive margin |
| [P081](Passages.lean#L599-L604) | [§13, p. 28](../I/paper.pdf#page=28) | Arithmetic levels of the two comparison cuts |
| [P082](Passages.lean#L605-L608) | [§13, p. 28](../I/paper.pdf#page=28) | Full partitions and endpoint equality |
| [P083](Passages.lean#L612-L616) | [§14, p. 29](../I/paper.pdf#page=29) | Restriction to a component at the original order |
| [P084](Passages.lean#L617-L623) | [§14, p. 29](../I/paper.pdf#page=29) | A common separating radius for the two parts of a join |
| [P085](Passages.lean#L624-L636) | [§14, p. 29](../I/paper.pdf#page=29) | Complementary corners with the original vertex ranks, including zero orders |
| [P086](Passages.lean#L637-L640) | [§14, p. 29](../I/paper.pdf#page=29) | Saturation at the joined target |
| [P087](Passages.lean#L641-L646) | [§14, p. 30](../I/paper.pdf#page=30) | The cyclic covering charge and its witness |
| [P088](Passages.lean#L647-L650) | [§14, p. 30](../I/paper.pdf#page=30) | The zero cut and the absence of a uniform gap |
| [P089](Passages.lean#L654-L658) | [§15, p. 30](../I/paper.pdf#page=30) | Cost and precision readings for the fixed examples |
| [P090](Passages.lean#L662-L667) | [§16, p. 31](../I/paper.pdf#page=31) | The unshortened list and its two limiting prices |
| [P091](Passages.lean#L668-L679) | [§16, p. 31](../I/paper.pdf#page=31) | The characteristic, generators and the period bound |
| [P092](Passages.lean#L680-L690) | [§16, p. 31](../I/paper.pdf#page=31) | The bilinear group law and elementary generators |
| [P093](Passages.lean#L691-L697) | [§16, p. 32](../I/paper.pdf#page=32) | Identification of the labels shared by two tables |
| [P094](Passages.lean#L698-L705) | [§16, p. 32](../I/paper.pdf#page=32) | Lengths of the factors and of the commutator word |
| [P095](Passages.lean#L706-L712) | [§16, p. 33](../I/paper.pdf#page=33) | The simultaneous representation of all three block groups |
| [P096](Passages.lean#L713-L722) | [§16, p. 33](../I/paper.pdf#page=33) | Elementary transvections and the two diagonal actions |
| [P097](Passages.lean#L723-L731) | [§16, p. 33](../I/paper.pdf#page=33) | Sector dimension and the angular approximation to the quartic |
| [P098](Passages.lean#L732-L737) | [§16, p. 33](../I/paper.pdf#page=33) | The two opposite characters and the trivial summand |
| [P099](Passages.lean#L738-L743) | [§16, p. 33](../I/paper.pdf#page=33) | Geometric multiplicity from direct and uniform charges |
| [P100](Passages.lean#L747-L753) | [§17, p. 34](../I/paper.pdf#page=34) | Offsets and the positive square-root frame |
| [P101](Passages.lean#L754-L761) | [§17, p. 34](../I/paper.pdf#page=34) | Trace and energy under a simultaneous congruence |
| [P102](Passages.lean#L762-L767) | [§17, p. 34](../I/paper.pdf#page=34) | Cancellation of the linear terms in the trace expansion |
| [P103](Passages.lean#L768-L773) | [§17, p. 35](../I/paper.pdf#page=35) | The scalar certificate on either side of one |
| [P104](Passages.lean#L774-L782) | [§17, p. 35](../I/paper.pdf#page=35) | The weighted sum over eigenbasis overlaps |
| [P105](Passages.lean#L783-L795) | [§17, p. 36](../I/paper.pdf#page=36) | Variance and the ordered square near the spectral cutoff |
| [P106](Passages.lean#L796-L802) | [§17, p. 36](../I/paper.pdf#page=36) | The contraction bound for a row of the overlap matrix |
| [P107](Passages.lean#L803-L809) | [§17, p. 36](../I/paper.pdf#page=36) | Returning to the three original tangents |
| [P108](Passages.lean#L813-L821) | [§18, p. 36](../I/paper.pdf#page=36) | The common invariant subspace and the trivial extension |
| [P109](Passages.lean#L822-L829) | [§18, p. 37](../I/paper.pdf#page=37) | Translation of a multiplication defect |
| [P110](Passages.lean#L830-L836) | [§18, p. 37](../I/paper.pdf#page=37) | Extending the orbit and repairing a generating set |
| [P111](Passages.lean#L837-L843) | [§18, p. 38](../I/paper.pdf#page=38) | The forty generators and the common repair charge of 242 |
| [P112](Passages.lean#L844-L852) | [§18, p. 38](../I/paper.pdf#page=38) | Central averages and the fraction of exceptional characters |
| [P113](Passages.lean#L853-L857) | [§18, p. 38](../I/paper.pdf#page=38) | The angle estimate in the conjugation representation |
| [P114](Passages.lean#L861-L869) | [§19, p. 39](../I/paper.pdf#page=39) | Existence of admissible metrics and approximate minimizers |
| [P115](Passages.lean#L870-L877) | [§19, p. 39](../I/paper.pdf#page=39) | Transporting the two rank errors to the averaged square bound |
| [P116](Passages.lean#L878-L886) | [§19, p. 40](../I/paper.pdf#page=40) | The scalar estimate for the two projected tangents |
| [P117](Passages.lean#L887-L894) | [§19, p. 40](../I/paper.pdf#page=40) | One change of basis and the spectral truncation of every letter |
| [P118](Passages.lean#L895-L909) | [§19, p. 41](../I/paper.pdf#page=41) | Pullbacks along partial words and the common norm bound |
| [P119](Passages.lean#L913-L924) | [§20, p. 41](../I/paper.pdf#page=41) | Changing the quadratic trace without changing the ranks |
| [P120](Passages.lean#L925-L929) | [§20, p. 42](../I/paper.pdf#page=42) | The strict numerical inequality for the characteristic |
| [P121](Passages.lean#L930-L936) | [§20, p. 42](../I/paper.pdf#page=42) | The identity and paired witnesses for the two minimum charges |
| [P122](Passages.lean#L937-L941) | [§20, p. 42](../I/paper.pdf#page=42) | Both iterated limits before shortening the equations |
| [P123](Passages.lean#L942-L949) | [§20, p. 42](../I/paper.pdf#page=42) | Independent suffix registers for the two occurrences of the word |
| [P124](Passages.lean#L950-L960) | [§20, p. 43](../I/paper.pdf#page=43) | Charging the power residuals without counting the middle error twice |
| [P125](Passages.lean#L964-L977) | [§21, p. 43](../I/paper.pdf#page=43) | A finite list of signed rows and its evaluation |
| [P126](Passages.lean#L978-L982) | [§21, p. 44](../I/paper.pdf#page=44) | The two spare axes and the output labels |
| [P127](Passages.lean#L983-L994) | [§21, p. 44](../I/paper.pdf#page=44) | Equality of sign events and the two involutions |
| [P128](Passages.lean#L995-L1002) | [§21, p. 44](../I/paper.pdf#page=44) | The oriented outputs of the reader |
| [P129](Passages.lean#L1003-L1010) | [§21, p. 45](../I/paper.pdf#page=45) | Private reference frames and the calibration triangle |
| [P130](Passages.lean#L1011-L1016) | [§21, p. 45](../I/paper.pdf#page=45) | Variable copies and their ports |
| [P131](Passages.lean#L1017-L1026) | [§21, p. 45](../I/paper.pdf#page=45) | The path through the axes and its terminal product |
| [P132](Passages.lean#L1027-L1030) | [§21, p. 46](../I/paper.pdf#page=46) | The full space allowed by a data test |
| [P133](Passages.lean#L1031-L1037) | [§21, p. 46](../I/paper.pdf#page=46) | Control weights and the number of graph vertices |
| [P134](Passages.lean#L1038-L1045) | [§21, p. 46](../I/paper.pdf#page=46) | The forward assignment on the full graph |
| [P135](Passages.lean#L1049-L1057) | [§22, p. 46](../I/paper.pdf#page=46) | Clique Gram bounds and deficits of representatives |
| [P136](Passages.lean#L1058-L1065) | [§22, p. 47](../I/paper.pdf#page=47) | Displacement of the corrected cliques |
| [P137](Passages.lean#L1066-L1070) | [§22, p. 47](../I/paper.pdf#page=47) | Marginals for the two outcomes |
| [P138](Passages.lean#L1071-L1079) | [§22, p. 48](../I/paper.pdf#page=48) | Commutators of the signed operators |
| [P139](Passages.lean#L1080-L1085) | [§22, p. 48](../I/paper.pdf#page=48) | Two compatible swaps of the selected axes |
| [P140](Passages.lean#L1086-L1093) | [§22, p. 48](../I/paper.pdf#page=48) | The private reader, reference and test rank charges |
| [P141](Passages.lean#L1094-L1099) | [§22, p. 48](../I/paper.pdf#page=48) | The positive control remainder in the cap estimate |
| [P142](Passages.lean#L1103-L1107) | [§23, p. 49](../I/paper.pdf#page=49) | Equalizing the main axes in the original order |
| [P143](Passages.lean#L1108-L1113) | [§23, p. 49](../I/paper.pdf#page=49) | Reading the ports and their adjoints |
| [P144](Passages.lean#L1114-L1119) | [§23, p. 50](../I/paper.pdf#page=50) | Comparison of signed graph spaces on an edge |
| [P145](Passages.lean#L1120-L1128) | [§23, p. 50](../I/paper.pdf#page=50) | Transport of copies and triangle references |
| [P146](Passages.lean#L1129-L1133) | [§23, p. 50](../I/paper.pdf#page=50) | Error along a word and intersection of the sign spaces |
| [P147](Passages.lean#L1134-L1141) | [§23, p. 51](../I/paper.pdf#page=51) | The private complement and the recovered data ranks |
| [P148](Passages.lean#L1142-L1148) | [§23, p. 51](../I/paper.pdf#page=51) | The remainder after summing all control and data charges |
| [P149](Passages.lean#L1152-L1158) | [§24, p. 51](../I/paper.pdf#page=51) | Subspaces and orthogonal completions over both rational fields |
| [P150](Passages.lean#L1159-L1166) | [§24, p. 53](../I/paper.pdf#page=53) | Degree of the expanding root and an automorphism fixing the imaginary unit |
| [P151](Passages.lean#L1167-L1174) | [§24, p. 53](../I/paper.pdf#page=53) | Rigidity in an unamplified full triangle |
| [P152](Passages.lean#L1175-L1177) | [§24, p. 54](../I/paper.pdf#page=54) | The two endpoints of the precision escape interval |
| [P153](Passages.lean#L1181-L1183) | [§25, p. 54](../I/paper.pdf#page=54) | The exact quota B and the order of the graph before the join |
| [P154](Passages.lean#L1184-L1188) | [§25, p. 54](../I/paper.pdf#page=54) | Size and connectedness after joining the independent set |
| [P155](Passages.lean#L1189-L1195) | [§25, p. 55](../I/paper.pdf#page=55) | The corner estimate for the joined score |
| [P156](Passages.lean#L1196-L1200) | [§25, p. 55](../I/paper.pdf#page=55) | One strict value at every order and witnesses at all small positive windows |
| [P157](Passages.lean#L1201-L1208) | [§25, p. 55](../I/paper.pdf#page=55) | A quantitative order from the first finite-field extension |
| [P158](Passages.lean#L1209-L1213) | [§25, p. 56](../I/paper.pdf#page=56) | The joined example on a signed conflict graph |
| [P159](Passages.lean#L1214-L1217) | [§25, p. 56](../I/paper.pdf#page=56) | The closed threshold for a constant penalized value |
| [P160](Passages.lean#L1218-L1221) | [§25, p. 56](../I/paper.pdf#page=56) | The two examples give different limiting penalty readings |
| [P161](Passages.lean#L1225-L1228) | [§26, p. 56](../I/paper.pdf#page=56) | The order and quotient objectives of the scalar construction |
| [P162](Passages.lean#L1229-L1235) | [§26, p. 56](../I/paper.pdf#page=56) | Clearing coefficients and reading a product chain |
| [P163](Passages.lean#L1236-L1243) | [§26, p. 57](../I/paper.pdf#page=57) | Exact midpoint gates and the charge on a bounded tree |
| [P164](Passages.lean#L1244-L1252) | [§26, p. 57](../I/paper.pdf#page=57) | Full score forces divisibility by eleven |
| [P165](Passages.lean#L1253-L1258) | [§26, p. 57](../I/paper.pdf#page=57) | Vanishing control deficits and the rank of each data space |
| [P166](Passages.lean#L1259-L1264) | [§26, p. 57](../I/paper.pdf#page=57) | One simultaneous readout along each prescribed saturating sequence |
| [P167](Passages.lean#L1265-L1292) | [§26, p. 58](../I/paper.pdf#page=58) | Simultaneous equations in a tracial quotient |
| [P168](Passages.lean#L1293-L1299) | [§26, p. 58](../I/paper.pdf#page=58) | A finite template and the polynomial graph printer |
| [P169](Passages.lean#L1303-L1308) | [§27, p. 58](../I/paper.pdf#page=58) | Deleting the rejected diagonal answers and numbering the survivors |
| [P170](Passages.lean#L1309-L1321) | [§27, p. 59](../I/paper.pdf#page=59) | The maximally entangled vector and transposed measurements |
| [P171](Passages.lean#L1322-L1331) | [§27, p. 59](../I/paper.pdf#page=59) | Choosing a matrix block of a finite tracial strategy without increasing loss |
| [P172](Passages.lean#L1332-L1337) | [§27, p. 59](../I/paper.pdf#page=59) | From each rejected pair to a spectral correction |
| [P173](Passages.lean#L1338-L1341) | [§27, p. 59](../I/paper.pdf#page=59) | The vacant row and its exact loss |
| [P174](Passages.lean#L1342-L1351) | [§27, p. 60](../I/paper.pdf#page=60) | Repair of incomplete rows and products of the corrected outcomes |
| [P175](Passages.lean#L1352-L1361) | [§27, p. 60](../I/paper.pdf#page=60) | A machine for one prefix of the quantified sentence |
| [P176](Passages.lean#L1362-L1376) | [§27, p. 60](../I/paper.pdf#page=60) | Compression of the prefix test and the loss iteration |
| [P177](Passages.lean#L1377-L1384) | [§27, p. 61](../I/paper.pdf#page=61) | The two equal-tag branches and the unused question bits |
| [P178](Passages.lean#L1385-L1388) | [§27, p. 61](../I/paper.pdf#page=61) | Failure of finite attainment after removing the rejected answers |
| [P179](Passages.lean#L1389-L1404) | [§27, p. 61](../I/paper.pdf#page=61) | Separating the player labels and evaluating vector loss |
| [P180](Passages.lean#L1405-L1411) | [§27, p. 61](../I/paper.pdf#page=61) | From a blank-input machine and a random tape to the finite probability table |
| [P181](Passages.lean#L1412-L1420) | [§27, p. 62](../I/paper.pdf#page=62) | Uniform finite games with a constant separation |
| [P182](Passages.lean#L1424-L1428) | [§28, p. 62](../I/paper.pdf#page=62) | The correction graph and its rational witness in order 4s |
| [P183](Passages.lean#L1429-L1431) | [§28, p. 62](../I/paper.pdf#page=62) | The integer constants and the remaining charge at a positive window |
| [P184](Passages.lean#L1432-L1434) | [§28, p. 63](../I/paper.pdf#page=63) | Translated projections and the cyclic price |
| [P185](Passages.lean#L1435-L1438) | [§28, p. 63](../I/paper.pdf#page=63) | The positive and zero weak cuts |
| [P186](Passages.lean#L1439-L1444) | [§28, p. 63](../I/paper.pdf#page=63) | Reversing a comparison by a join |
| [P187](Passages.lean#L1445-L1449) | [§28, p. 63](../I/paper.pdf#page=63) | The positive part for nonnegative thresholds and the conditional classifications |
| [P188](Passages.lean#L1450-L1454) | [§28, p. 64](../I/paper.pdf#page=64) | Two complementary promises on the doubled graph |
| [P189](Passages.lean#L1455-L1457) | [§28, p. 64](../I/paper.pdf#page=64) | The arithmetical level of the unit-gap comparison |
| [P190](Passages.lean#L1461-L1466) | [§29, p. 64](../I/paper.pdf#page=64) | Total loss at a given number of retained vertices |
| [P191](Passages.lean#L1467-L1472) | [§29, p. 65](../I/paper.pdf#page=65) | The small-window bound on the negative instances |
| [P192](Passages.lean#L1473-L1475) | [§29, p. 65](../I/paper.pdf#page=65) | A single cap for all graphs of the same size |
| [P193](Passages.lean#L1476-L1484) | [§29, p. 65](../I/paper.pdf#page=65) | Recognizing the isomorphism-closed class of clipped graphs |
| [P194](Passages.lean#L1485-L1491) | [§29, p. 66](../I/paper.pdf#page=66) | Reduction in both directions for positive targets and for zero |
| [P195](Passages.lean#L1492-L1496) | [§29, p. 66](../I/paper.pdf#page=66) | Composition of the comparison reductions |
| [P196](Passages.lean#L1497-L1500) | [§29, p. 66](../I/paper.pdf#page=66) | A common rational separator for the strict inequalities |
| [P197](Passages.lean#L1501-L1506) | [§29, p. 66](../I/paper.pdf#page=66) | From a uniform window to evaluation and back |
| [P198](Passages.lean#L1507-L1510) | [§29, p. 67](../I/paper.pdf#page=67) | The jump criterion for completeness |
| [P199](Passages.lean#L1511-L1516) | [§29, p. 67](../I/paper.pdf#page=67) | Two one-sided algorithms on the promise |
| [P200](Passages.lean#L1520-L1525) | [§30, p. 67](../I/paper.pdf#page=67) | Recognizing the padded family and bounding the input length |
| [P201](Passages.lean#L1526-L1536) | [§30, p. 68](../I/paper.pdf#page=68) | Removing the padding and comparing normalized scores |
| [P202](Passages.lean#L1537-L1540) | [§30, p. 68](../I/paper.pdf#page=68) | The slack-one target, the exact hit and the empty-family convention |
| [P203](Passages.lean#L1541-L1547) | [§30, p. 68](../I/paper.pdf#page=68) | Reflection of a halting test at the chosen size |
| [P204](Passages.lean#L1548-L1557) | [§30, p. 69](../I/paper.pdf#page=69) | Monotonicity and growth of the size change |
| [P205](Passages.lean#L1558-L1563) | [§30, p. 69](../I/paper.pdf#page=69) | The two oracle reductions for the maximum costs |
| [P206](Passages.lean#L1564-L1569) | [§30, p. 69](../I/paper.pdf#page=69) | Eventual domination after a change of universal interpreter |

</details>

<details>
<summary>Volume II · 195 passages</summary>

| Passage | Section and page | Argument |
| --- | --- | --- |
| [P207](Passages.lean#L1573-L1576) | [§1, p. 3](../II/paper.pdf#page=3) | Synchronizing the multiples of four and six |
| [P208](Passages.lean#L1580-L1585) | [§2, p. 4](../II/paper.pdf#page=4) | Attainment on a rank grid, realification and rational approximation |
| [P209](Passages.lean#L1586-L1588) | [§2, p. 4](../II/paper.pdf#page=4) | The common target and the least attaining order |
| [P210](Passages.lean#L1589-L1593) | [§2, p. 4](../II/paper.pdf#page=4) | Two tables may use the same coordinates |
| [P211](Passages.lean#L1594-L1598) | [§2, p. 5](../II/paper.pdf#page=5) | The logarithm of the first shared order and the dominant component |
| [P212](Passages.lean#L1599-L1609) | [§2, p. 5](../II/paper.pdf#page=5) | Connecting the components, preserving orders and shifting all three readings |
| [P213](Passages.lean#L1613-L1619) | [§3, p. 6](../II/paper.pdf#page=6) | Attainment and the rank numerator of a finite program |
| [P214](Passages.lean#L1620-L1629) | [§3, p. 6](../II/paper.pdf#page=6) | Cyclic division, rank estimates and the exact half-maximum scale, including an empty program |
| [P215](Passages.lean#L1633-L1637) | [§4, p. 7](../II/paper.pdf#page=7) | An order-eight orthogonal defect with prescribed scalar part |
| [P216](Passages.lean#L1638-L1643) | [§4, p. 8](../II/paper.pdf#page=8) | Finding a rational bracket at a prescribed isolated root |
| [P217](Passages.lean#L1644-L1650) | [§4, p. 8](../II/paper.pdf#page=8) | Five projections with common carries in order 8n |
| [P218](Passages.lean#L1651-L1654) | [§4, p. 8](../II/paper.pdf#page=8) | The three-site calculation for seven thirds |
| [P219](Passages.lean#L1658-L1665) | [§5, p. 9](../II/paper.pdf#page=9) | The quartic switch and its obstruction over the rational field |
| [P220](Passages.lean#L1666-L1671) | [§5, p. 9](../II/paper.pdf#page=9) | Restricting the phase program to the active space |
| [P221](Passages.lean#L1672-L1677) | [§5, p. 10](../II/paper.pdf#page=10) | The two strict prices when a switch is omitted |
| [P222](Passages.lean#L1681-L1685) | [§6, p. 10](../II/paper.pdf#page=10) | Positivity and the two lists of ordered eigenvalues |
| [P223](Passages.lean#L1686-L1690) | [§6, p. 11](../II/paper.pdf#page=11) | Rational selection for one height |
| [P224](Passages.lean#L1691-L1697) | [§6, p. 11](../II/paper.pdf#page=11) | A single trajectory with both increment bounds |
| [P225](Passages.lean#L1698-L1704) | [§6, p. 11](../II/paper.pdf#page=11) | The lower bound from a spectral crossing |
| [P226](Passages.lean#L1705-L1709) | [§6, p. 12](../II/paper.pdf#page=12) | The two half-lists and the eight entries for three levels |
| [P227](Passages.lean#L1710-L1717) | [§6, p. 12](../II/paper.pdf#page=12) | Realizing one shuffle with seven unitary registers |
| [P228](Passages.lean#L1721-L1725) | [§7, p. 13](../II/paper.pdf#page=13) | Choosing representatives of maximum rank in each fibre |
| [P229](Passages.lean#L1726-L1732) | [§7, p. 14](../II/paper.pdf#page=14) | The neutral dyadic witness and the switched logarithmic bound |
| [P230](Passages.lean#L1736-L1747) | [§8, p. 14](../II/paper.pdf#page=14) | Transport of a range down an alternating path |
| [P231](Passages.lean#L1748-L1754) | [§8, p. 15](../II/paper.pdf#page=15) | An odd cycle with one unused attachment vertex |
| [P232](Passages.lean#L1755-L1761) | [§8, p. 15](../II/paper.pdf#page=15) | Degree repair, connectedness and the girth bound |
| [P233](Passages.lean#L1762-L1766) | [§8, p. 15](../II/paper.pdf#page=15) | Exact number of vertices, integer shift and a common return window |
| [P234](Passages.lean#L1770-L1777) | [§9, p. 16](../II/paper.pdf#page=16) | Synchronization of the three numbered components |
| [P235](Passages.lean#L1778-L1787) | [§9, p. 16](../II/paper.pdf#page=16) | The strict loss at a prescribed order and the dyadic witnesses |
| [P236](Passages.lean#L1788-L1791) | [§9, p. 16](../II/paper.pdf#page=16) | The connected example with endpoints one third and one half above the shift |
| [P237](Passages.lean#L1792-L1795) | [§9, p. 16](../II/paper.pdf#page=16) | Reading the exponent from the least order |
| [P238](Passages.lean#L1796-L1798) | [§9, p. 16](../II/paper.pdf#page=16) | A lower bound on the number of entries in any dense table |
| [P239](Passages.lean#L1802-L1806) | [§10, p. 17](../II/paper.pdf#page=17) | The rank-grid obstruction when the slack is at most one unit |
| [P240](Passages.lean#L1807-L1810) | [§10, p. 17](../II/paper.pdf#page=17) | The first dyadic witness meeting a score tolerance |
| [P241](Passages.lean#L1811-L1817) | [§10, p. 17](../II/paper.pdf#page=17) | Two-variable costs for the neutral graph |
| [P242](Passages.lean#L1818-L1821) | [§10, p. 17](../II/paper.pdf#page=17) | The strict obstruction at the endpoint and the shifted witness above it |
| [P243](Passages.lean#L1822-L1825) | [§10, p. 17](../II/paper.pdf#page=17) | Rational grids and the denominator obstruction at an irrational target |
| [P244](Passages.lean#L1829-L1834) | [§11, p. 18](../II/paper.pdf#page=18) | Subadditivity and zeros of the integer deficit |
| [P245](Passages.lean#L1835-L1841) | [§11, p. 18](../II/paper.pdf#page=18) | Eventual stabilization in each residue and minimality of the period |
| [P246](Passages.lean#L1842-L1844) | [§11, p. 18](../II/paper.pdf#page=18) | The fixed-order threshold and its two obstructions |
| [P247](Passages.lean#L1845-L1849) | [§11, p. 19](../II/paper.pdf#page=19) | The two bounds on the exponent of the period |
| [P248](Passages.lean#L1850-L1852) | [§11, p. 19](../II/paper.pdf#page=19) | Equal first full orders with different eventual periods |
| [P249](Passages.lean#L1856-L1863) | [§12, p. 19](../II/paper.pdf#page=19) | The Gram bound for the answer columns of one context |
| [P250](Passages.lean#L1864-L1872) | [§12, p. 19](../II/paper.pdf#page=19) | Shared marginals and reconstruction of the answer projections |
| [P251](Passages.lean#L1873-L1876) | [§12, p. 19](../II/paper.pdf#page=19) | Opposite signs and the extra two-variable contexts |
| [P252](Passages.lean#L1877-L1885) | [§12, p. 19](../II/paper.pdf#page=19) | The two anticommuting pairs in a square |
| [P253](Passages.lean#L1886-L1890) | [§12, p. 20](../II/paper.pdf#page=20) | The successive divisibilities of the joint eigenspaces |
| [P254](Passages.lean#L1891-L1898) | [§12, p. 20](../II/paper.pdf#page=20) | The rational tensor witness and its complete rows |
| [P255](Passages.lean#L1902-L1906) | [§13, p. 20](../II/paper.pdf#page=20) | Countability of the pairs of graph readings |
| [P256](Passages.lean#L1907-L1910) | [§13, p. 20](../II/paper.pdf#page=20) | A fixed noncomputable reading from a single graph |
| [P257](Passages.lean#L1911-L1918) | [§13, p. 20](../II/paper.pdf#page=20) | Recovering individual bits from a weighted sum |
| [P258](Passages.lean#L1922-L1926) | [§14, p. 20](../II/paper.pdf#page=20) | Order comparisons for a shortened list |
| [P259](Passages.lean#L1927-L1934) | [§14, p. 21](../II/paper.pdf#page=21) | Rectangular threshold counts and their rank-minimum description |
| [P260](Passages.lean#L1935-L1937) | [§14, p. 21](../II/paper.pdf#page=21) | Passage from the full rank to the Hilbert–Schmidt cost |
| [P261](Passages.lean#L1938-L1944) | [§14, p. 21](../II/paper.pdf#page=21) | The two inequalities between spectral thresholds and squared errors |
| [P262](Passages.lean#L1945-L1951) | [§14, p. 22](../II/paper.pdf#page=22) | The tree budget and two-unitary averages of contractions |
| [P263](Passages.lean#L1952-L1959) | [§14, p. 22](../II/paper.pdf#page=22) | Bit lengths of denominators, depths and gates |
| [P264](Passages.lean#L1960-L1968) | [§14, p. 23](../II/paper.pdf#page=23) | Charging each erroneous product once |
| [P265](Passages.lean#L1969-L1973) | [§14, p. 23](../II/paper.pdf#page=23) | A counterexample to sharing the first multiplication |
| [P266](Passages.lean#L1977-L1981) | [§15, p. 23](../II/paper.pdf#page=23) | Weighted graph copies and maximum-rank representatives |
| [P267](Passages.lean#L1982-L1987) | [§15, p. 23](../II/paper.pdf#page=23) | Rank saturation and the clique partition |
| [P268](Passages.lean#L1988-L1990) | [§15, p. 24](../II/paper.pdf#page=24) | The number and placement of the reader contexts |
| [P269](Passages.lean#L1991-L2000) | [§15, p. 24](../II/paper.pdf#page=24) | Recovering both signed graph spaces on the designated axes |
| [P270](Passages.lean#L2001-L2007) | [§15, p. 25](../II/paper.pdf#page=25) | Calibration triangles and private reference frames |
| [P271](Passages.lean#L2008-L2013) | [§15, p. 25](../II/paper.pdf#page=25) | Copying the terminal value to every use |
| [P272](Passages.lean#L2014-L2021) | [§15, p. 25](../II/paper.pdf#page=25) | Transfer along a path and the sign tests |
| [P273](Passages.lean#L2022-L2026) | [§15, p. 25](../II/paper.pdf#page=25) | An upper bound of 3161 occurrences per equation |
| [P274](Passages.lean#L2027-L2033) | [§15, p. 26](../II/paper.pdf#page=26) | The exact loss on deleting the large singular directions |
| [P275](Passages.lean#L2037-L2041) | [§16, p. 26](../II/paper.pdf#page=26) | Deficits of the actual representatives |
| [P276](Passages.lean#L2042-L2049) | [§16, p. 26](../II/paper.pdf#page=26) | Three gauges and the change of normalization |
| [P277](Passages.lean#L2050-L2054) | [§16, p. 27](../II/paper.pdf#page=27) | A single polar correction for the three estimates |
| [P278](Passages.lean#L2055-L2064) | [§16, p. 27](../II/paper.pdf#page=27) | Correction and completion of each clique |
| [P279](Passages.lean#L2065-L2071) | [§16, p. 27](../II/paper.pdf#page=27) | The bounds for squaring, commutation and interchange |
| [P280](Passages.lean#L2072-L2080) | [§16, p. 27](../II/paper.pdf#page=27) | The error in a common corrected panel and its normalized readout |
| [P281](Passages.lean#L2081-L2086) | [§16, p. 28](../II/paper.pdf#page=28) | Private frames and the cost of the compressed tests |
| [P282](Passages.lean#L2087-L2091) | [§16, p. 28](../II/paper.pdf#page=28) | One unitary for both output signs |
| [P283](Passages.lean#L2095-L2100) | [§17, p. 29](../II/paper.pdf#page=29) | Excluding unwanted axes and fixing the reference spaces |
| [P284](Passages.lean#L2101-L2110) | [§17, p. 29](../II/paper.pdf#page=29) | Recovering an entire column before testing the edge |
| [P285](Passages.lean#L2111-L2117) | [§17, p. 30](../II/paper.pdf#page=30) | The two readings of a trajectory in the corrected frame |
| [P286](Passages.lean#L2118-L2122) | [§17, p. 30](../II/paper.pdf#page=30) | The first graph at an unattained plateau |
| [P287](Passages.lean#L2123-L2131) | [§17, p. 30](../II/paper.pdf#page=30) | Multiplicity of old names and of the data vertices |
| [P288](Passages.lean#L2132-L2137) | [§17, p. 31](../II/paper.pdf#page=31) | Recovering lost rank from a data space |
| [P289](Passages.lean#L2138-L2143) | [§17, p. 31](../II/paper.pdf#page=31) | Representatives of an arbitrary strict optimizer |
| [P290](Passages.lean#L2144-L2149) | [§17, p. 31](../II/paper.pdf#page=31) | Passing from a threshold price to the limiting cost |
| [P291](Passages.lean#L2153-L2159) | [§18, p. 32](../II/paper.pdf#page=32) | Minimum multipliers over the real and complex fields and the two kernel bounds |
| [P292](Passages.lean#L2160-L2164) | [§18, p. 32](../II/paper.pdf#page=32) | Completion on the kernel of the Gram defect |
| [P293](Passages.lean#L2165-L2173) | [§18, p. 32](../II/paper.pdf#page=32) | The spectrum of the Gram matrix and the simultaneous sums of squares |
| [P294](Passages.lean#L2174-L2178) | [§18, p. 33](../II/paper.pdf#page=33) | Explicit triples and a fourth anticommuting skew unitary |
| [P295](Passages.lean#L2179-L2186) | [§18, p. 33](../II/paper.pdf#page=33) | Cancellation of cross terms and opposite signs on the two kernels |
| [P296](Passages.lean#L2187-L2197) | [§18, p. 33](../II/paper.pdf#page=33) | The obstruction at one eighth and reduction modulo the length multiplier |
| [P297](Passages.lean#L2198-L2208) | [§18, p. 34](../II/paper.pdf#page=34) | One amplification for the whole tree |
| [P298](Passages.lean#L2209-L2214) | [§18, p. 34](../II/paper.pdf#page=34) | The rank remainder over the original coefficient field |
| [P299](Passages.lean#L2215-L2222) | [§18, p. 35](../II/paper.pdf#page=35) | Doubling the singular count and approximating real orthogonal matrices |
| [P300](Passages.lean#L2223-L2226) | [§18, p. 35](../II/paper.pdf#page=35) | The smaller multipliers for a list that is already short |
| [P301](Passages.lean#L2230-L2233) | [§19, p. 35](../II/paper.pdf#page=35) | One oriented edge test and one test per vertex |
| [P302](Passages.lean#L2234-L2241) | [§19, p. 35](../II/paper.pdf#page=35) | Reflection, the corrected square and its inverse cutoff |
| [P303](Passages.lean#L2242-L2246) | [§19, p. 36](../II/paper.pdf#page=36) | Why the linear edge expression gives a different threshold |
| [P304](Passages.lean#L2247-L2251) | [§19, p. 36](../II/paper.pdf#page=36) | Recovering the two endpoints by reversing the graph program |
| [P305](Passages.lean#L2252-L2257) | [§19, p. 36](../II/paper.pdf#page=36) | The tracial ideal, its trace and the support of a polynomial |
| [P306](Passages.lean#L2258-L2266) | [§19, p. 36](../II/paper.pdf#page=36) | One placement for all polynomials and their singular distributions |
| [P307](Passages.lean#L2267-L2273) | [§19, p. 37](../II/paper.pdf#page=37) | Lifting projections and unitaries and bounding the support of a compression |
| [P308](Passages.lean#L2274-L2280) | [§19, p. 37](../II/paper.pdf#page=37) | A saturating sequence and the trace of its common support |
| [P309](Passages.lean#L2281-L2285) | [§19, p. 37](../II/paper.pdf#page=37) | Attainment in the product for every free ultrafilter |
| [P310](Passages.lean#L2289-L2298) | [§20, p. 37](../II/paper.pdf#page=37) | The rank ideal for unrestricted sequences of matrices |
| [P311](Passages.lean#L2299-L2308) | [§20, p. 38](../II/paper.pdf#page=38) | The signed-permutation average and the trace modulus |
| [P312](Passages.lean#L2309-L2315) | [§20, p. 38](../II/paper.pdf#page=38) | Partial isometries, comparison of projections and small corners |
| [P313](Passages.lean#L2316-L2323) | [§20, p. 38](../II/paper.pdf#page=38) | Rectangular ranks, their ranges and matrix amplification |
| [P314](Passages.lean#L2324-L2335) | [§20, p. 39](../II/paper.pdf#page=39) | Trace coordinates and separability of the predual |
| [P315](Passages.lean#L2336-L2341) | [§20, p. 39](../II/paper.pdf#page=39) | Rational tests and the cost interpretation in finite factors |
| [P316](Passages.lean#L2342-L2352) | [§20, p. 39](../II/paper.pdf#page=39) | Enlarging a countable family to a separable generated factor |
| [P317](Passages.lean#L2353-L2361) | [§20, p. 40](../II/paper.pdf#page=40) | Fixing the algebraic scalars in a single oriented corner |
| [P318](Passages.lean#L2362-L2367) | [§20, p. 41](../II/paper.pdf#page=41) | The trace interval available for the source slots |
| [P319](Passages.lean#L2368-L2373) | [§20, p. 41](../II/paper.pdf#page=41) | The rectangular witnesses and the entrywise rank errors |
| [P320](Passages.lean#L2374-L2381) | [§20, p. 42](../II/paper.pdf#page=42) | One orientation, one charge per edge and coefficient one |
| [P321](Passages.lean#L2382-L2389) | [§20, p. 42](../II/paper.pdf#page=42) | A trace grid, cyclic translation and the finite diagnostic |
| [P322](Passages.lean#L2390-L2395) | [§20, p. 42](../II/paper.pdf#page=42) | Commutation with a single imaginary unit across all variables |
| [P323](Passages.lean#L2399-L2403) | [§21, p. 43](../II/paper.pdf#page=43) | Free layouts and the loss along a radial path |
| [P324](Passages.lean#L2404-L2410) | [§21, p. 44](../II/paper.pdf#page=44) | Moving panels in a matrix algebra or a finite factor |
| [P325](Passages.lean#L2411-L2420) | [§21, p. 44](../II/paper.pdf#page=44) | Completion of an allowed map and the pair of reader outputs |
| [P326](Passages.lean#L2421-L2429) | [§21, p. 45](../II/paper.pdf#page=45) | Simultaneous intersections with all old terminal constraints |
| [P327](Passages.lean#L2430-L2438) | [§21, p. 45](../II/paper.pdf#page=45) | One realization of an arbitrary list of compressed tests |
| [P328](Passages.lean#L2439-L2445) | [§21, p. 45](../II/paper.pdf#page=45) | A noninvariant common kernel and the two-sided ideal criterion |
| [P329](Passages.lean#L2446-L2452) | [§21, p. 46](../II/paper.pdf#page=46) | The truncated word orbit and completion of the partial unitaries |
| [P330](Passages.lean#L2453-L2461) | [§21, p. 46](../II/paper.pdf#page=46) | Deciding a rational common-kernel instance by real feasibility |
| [P331](Passages.lean#L2465-L2469) | [§22, p. 46](../II/paper.pdf#page=46) | Addition under disjoint union and the strict maximum under a join |
| [P332](Passages.lean#L2470-L2482) | [§22, p. 47](../II/paper.pdf#page=47) | All compressed tests on common labels, with repeated tests and loops |
| [P333](Passages.lean#L2483-L2487) | [§22, p. 47](../II/paper.pdf#page=47) | Realization of an arbitrary isometric column at the same order |
| [P334](Passages.lean#L2488-L2495) | [§22, p. 48](../II/paper.pdf#page=48) | Collapsing row and column fibres at a small window |
| [P335](Passages.lean#L2496-L2517) | [§22, p. 48](../II/paper.pdf#page=48) | Integral splitting into matched ranks and the common positive window |
| [P336](Passages.lean#L2518-L2522) | [§22, p. 49](../II/paper.pdf#page=49) | Printing a constant graph and truncating at a rational target |
| [P337](Passages.lean#L2526-L2530) | [§23, p. 49](../II/paper.pdf#page=49) | Multiplication of the word phase before evaluating the quartic |
| [P338](Passages.lean#L2531-L2538) | [§23, p. 50](../II/paper.pdf#page=50) | The finite-field representations and their orders on the scalar sectors |
| [P339](Passages.lean#L2539-L2542) | [§23, p. 50](../II/paper.pdf#page=50) | Coprime phase products and angular rounding |
| [P340](Passages.lean#L2543-L2555) | [§23, p. 50](../II/paper.pdf#page=50) | The first dyadic cutoff, the omitted characteristic and the factor 24 |
| [P341](Passages.lean#L2556-L2562) | [§23, p. 50](../II/paper.pdf#page=50) | The two word-error estimates and calibration of the graph |
| [P342](Passages.lean#L2563-L2568) | [§23, p. 51](../II/paper.pdf#page=51) | Escape of the first order and inversion of its logarithmic bound |
| [P343](Passages.lean#L2569-L2574) | [§23, p. 51](../II/paper.pdf#page=51) | Trace overlap and an orientation of each unordered edge |
| [P344](Passages.lean#L2575-L2585) | [§23, p. 51](../II/paper.pdf#page=51) | Positive-window slope, strict value at zero and saturation at the identity cost |
| [P345](Passages.lean#L2586-L2591) | [§23, p. 52](../II/paper.pdf#page=52) | Rounded direct sums at a prescribed loss from the slope |
| [P346](Passages.lean#L2595-L2602) | [§24, p. 52](../II/paper.pdf#page=52) | Frame determinants, character twists and the Grassmannian count |
| [P347](Passages.lean#L2603-L2618) | [§24, p. 53](../II/paper.pdf#page=53) | Nonvanishing at all period multiples and the two exceptional primes |
| [P348](Passages.lean#L2619-L2627) | [§24, p. 53](../II/paper.pdf#page=53) | Omission of two primes, coprime orders and the conductor bound |
| [P349](Passages.lean#L2628-L2635) | [§24, p. 53](../II/paper.pdf#page=53) | Switches fitted to the prescribed order |
| [P350](Passages.lean#L2639-L2645) | [§25, p. 54](../II/paper.pdf#page=54) | Padded contexts and the approximate involution relations |
| [P351](Passages.lean#L2646-L2659) | [§25, p. 54](../II/paper.pdf#page=54) | Successive sign corrections in the original matrix order |
| [P352](Passages.lean#L2663-L2669) | [§26, p. 55](../II/paper.pdf#page=55) | Concavity, monotonicity and the growth exponent one minus delta |
| [P353](Passages.lean#L2670-L2674) | [§26, p. 55](../II/paper.pdf#page=55) | The two Lipschitz comparisons and the tilted eigenvalue minimum |
| [P354](Passages.lean#L2675-L2680) | [§26, p. 56](../II/paper.pdf#page=56) | The tangent error and compression to a moving eigenspace |
| [P355](Passages.lean#L2681-L2691) | [§26, p. 56](../II/paper.pdf#page=56) | A discrete potential, both convergent series and the accumulated advance |
| [P356](Passages.lean#L2692-L2696) | [§26, p. 57](../II/paper.pdf#page=57) | The first common parent of the two adjacent indices |
| [P357](Passages.lean#L2697-L2704) | [§26, p. 57](../II/paper.pdf#page=57) | Interpolation and rounding at a prescribed number of coordinates |
| [P358](Passages.lean#L2705-L2712) | [§26, p. 58](../II/paper.pdf#page=58) | Divisibility of the original order and dense upper witnesses |
| [P359](Passages.lean#L2713-L2717) | [§26, p. 58](../II/paper.pdf#page=58) | Dyadic, sparse and odd order examples |
| [P360](Passages.lean#L2721-L2729) | [§27, p. 59](../II/paper.pdf#page=59) | A succession of two-way shuffles and the accumulated block error |
| [P361](Passages.lean#L2730-L2741) | [§27, p. 60](../II/paper.pdf#page=60) | The exceptional coordinate and its exact power or linear value |
| [P362](Passages.lean#L2742-L2748) | [§27, p. 60](../II/paper.pdf#page=60) | Strict dyadic witnesses and the two tolerance regimes |
| [P363](Passages.lean#L2749-L2753) | [§27, p. 60](../II/paper.pdf#page=60) | The square-root slack example at exponent one |
| [P364](Passages.lean#L2757-L2760) | [§28, p. 60](../II/paper.pdf#page=60) | The degree of a fixed endpoint and the uniform graph algorithm |
| [P365](Passages.lean#L2761-L2767) | [§28, p. 61](../II/paper.pdf#page=61) | From vector games to separated tests with disjoint questions |
| [P366](Passages.lean#L2768-L2771) | [§28, p. 61](../II/paper.pdf#page=61) | The within-question exclusions and the paid cross tests |
| [P367](Passages.lean#L2772-L2778) | [§28, p. 62](../II/paper.pdf#page=62) | Trimming a partial assignment with a rank charge |
| [P368](Passages.lean#L2779-L2784) | [§28, p. 62](../II/paper.pdf#page=62) | The contest interpreter and its dates |
| [P369](Passages.lean#L2785-L2800) | [§28, p. 62](../II/paper.pdf#page=62) | A single memory layout for every segment of the run |
| [P370](Passages.lean#L2804-L2810) | [§29, p. 63](../II/paper.pdf#page=63) | Two unitaries per contraction and the normalized rank estimates |
| [P371](Passages.lean#L2811-L2817) | [§29, p. 63](../II/paper.pdf#page=63) | Wiring equations for the two columns |
| [P372](Passages.lean#L2818-L2823) | [§29, p. 63](../II/paper.pdf#page=63) | The addressed bit and the selected instruction |
| [P373](Passages.lean#L2824-L2839) | [§29, p. 64](../II/paper.pdf#page=64) | Reading a register and evaluating a product tree |
| [P374](Passages.lean#L2840-L2846) | [§29, p. 65](../II/paper.pdf#page=65) | Simultaneous snapshot errors for all registers |
| [P375](Passages.lean#L2847-L2853) | [§29, p. 65](../II/paper.pdf#page=65) | Repairing the initial state and following one whole segment |
| [P376](Passages.lean#L2854-L2859) | [§29, p. 65](../II/paper.pdf#page=65) | Discounted control of every scheduled time |
| [P377](Passages.lean#L2863-L2876) | [§30, p. 66](../II/paper.pdf#page=66) | The discount, trace balance and summation of the payments |
| [P378](Passages.lean#L2877-L2883) | [§30, p. 67](../II/paper.pdf#page=67) | The two path matchings for the five-effect example |
| [P379](Passages.lean#L2884-L2890) | [§30, p. 67](../II/paper.pdf#page=67) | The commutator and residual charges in the finite program |
| [P380](Passages.lean#L2891-L2900) | [§30, p. 67](../II/paper.pdf#page=67) | One finite realization for every completed segment |
| [P381](Passages.lean#L2901-L2910) | [§30, p. 68](../II/paper.pdf#page=68) | The residual tail and recovery of the bits |
| [P382](Passages.lean#L2911-L2918) | [§30, p. 68](../II/paper.pdf#page=68) | The two layers realizing complementary values |
| [P383](Passages.lean#L2922-L2924) | [§31, p. 69](../II/paper.pdf#page=69) | The score with two certificate slots per forbidden pair |
| [P384](Passages.lean#L2925-L2933) | [§31, p. 70](../II/paper.pdf#page=70) | The rank cost of the trimmed assignment |
| [P385](Passages.lean#L2934-L2940) | [§31, p. 70](../II/paper.pdf#page=70) | Rational projections and a witness in each permitted multiple |
| [P386](Passages.lean#L2941-L2948) | [§31, p. 70](../II/paper.pdf#page=70) | The two inequalities for a common finite program |
| [P387](Passages.lean#L2949-L2957) | [§31, p. 70](../II/paper.pdf#page=70) | A single printer fixes the dates, slot counts and discount base before the field is chosen |
| [P388](Passages.lean#L2958-L2970) | [§31, p. 70](../II/paper.pdf#page=70) | Common denominators and strict tails after rational translation |
| [P389](Passages.lean#L2971-L2974) | [§31, p. 71](../II/paper.pdf#page=71) | Liouville approximation of both complementary gaps |
| [P390](Passages.lean#L2975-L2981) | [§31, p. 71](../II/paper.pdf#page=71) | Combining the two price layers |
| [P391](Passages.lean#L2982-L2988) | [§31, p. 71](../II/paper.pdf#page=71) | The consequence of an eventual bound on near-optimal orders |
| [P392](Passages.lean#L2992-L2999) | [§32, p. 71](../II/paper.pdf#page=71) | Printing and decoding a sequence of graphs |
| [P393](Passages.lean#L3000-L3003) | [§32, p. 72](../II/paper.pdf#page=72) | The payment and its finite stock of tests |
| [P394](Passages.lean#L3004-L3011) | [§32, p. 72](../II/paper.pdf#page=72) | Cutting the stock to a corner in both interpretations |
| [P395](Passages.lean#L3012-L3018) | [§32, p. 72](../II/paper.pdf#page=72) | Evaluation of one controller in the matrices and the product |
| [P396](Passages.lean#L3019-L3022) | [§32, p. 72](../II/paper.pdf#page=72) | Correction inside the finite subalgebra and the full product |
| [P397](Passages.lean#L3023-L3029) | [§32, p. 73](../II/paper.pdf#page=73) | A single schedule for the three graph readings |
| [P398](Passages.lean#L3030-L3040) | [§32, p. 73](../II/paper.pdf#page=73) | Exact and positive-window supply at sufficiently late stages |
| [P399](Passages.lean#L3041-L3046) | [§32, p. 73](../II/paper.pdf#page=73) | The two weighted gaps and the zero criterion |
| [P400](Passages.lean#L3047-L3061) | [§32, p. 74](../II/paper.pdf#page=74) | Recovery of each summand and the common graph for the two corollaries |
| [P401](Passages.lean#L3062-L3073) | [§32, p. 74](../II/paper.pdf#page=74) | One upper comparison, two tests on the same graph and both hardness reductions |

</details>

<details>
<summary>Volume III · 136 passages</summary>

| Passage | Section and page | Argument |
| --- | --- | --- |
| [P402](Passages.lean#L3077-L3082) | [§1, p. 3](../III/paper.pdf#page=3) | The six-port configuration and its exact common dimension |
| [P403](Passages.lean#L3086-L3098) | [§2, p. 4](../III/paper.pdf#page=4) | Bounded component labels and the hard-edge partition |
| [P404](Passages.lean#L3099-L3108) | [§2, p. 4](../III/paper.pdf#page=4) | Full positive Gram matrices and simultaneous orthonormal frames |
| [P405](Passages.lean#L3109-L3122) | [§2, p. 4](../III/paper.pdf#page=4) | Nonempty input classes, dimension bounds and existence of the maxima |
| [P406](Passages.lean#L3123-L3128) | [§2, p. 4](../III/paper.pdf#page=4) | The crossover between fixed size and fixed positive error |
| [P407](Passages.lean#L3129-L3137) | [§2, p. 5](../III/paper.pdf#page=5) | Overlap norms of range projections and the loss of a frame phase |
| [P408](Passages.lean#L3141-L3146) | [§3, p. 5](../III/paper.pdf#page=5) | The least neighborhood load and the empty family |
| [P409](Passages.lean#L3147-L3154) | [§3, p. 5](../III/paper.pdf#page=5) | One nonnegative scalar for both orientations, including zero blocks |
| [P410](Passages.lean#L3155-L3157) | [§3, p. 5](../III/paper.pdf#page=5) | A zero multiplier on the two orientations of a unit overlap |
| [P411](Passages.lean#L3158-L3164) | [§3, p. 5](../III/paper.pdf#page=5) | Joint minimization over the frames and coefficient intervals |
| [P412](Passages.lean#L3165-L3168) | [§3, p. 6](../III/paper.pdf#page=6) | Variation toward the available trace at an interval endpoint |
| [P413](Passages.lean#L3169-L3173) | [§3, p. 6](../III/paper.pdf#page=6) | Invertibility and cancellation of the square-root terms |
| [P414](Passages.lean#L3174-L3181) | [§3, p. 7](../III/paper.pdf#page=7) | First variations and the vanishing remainder |
| [P415](Passages.lean#L3182-L3190) | [§3, p. 7](../III/paper.pdf#page=7) | Algebraic witnesses from the tested entries and endpoints |
| [P416](Passages.lean#L3194-L3197) | [§4, p. 7](../III/paper.pdf#page=7) | Failure of exact preservation for nonzero blocks |
| [P417](Passages.lean#L3198-L3206) | [§4, p. 8](../III/paper.pdf#page=8) | The column span and the total load of a hard group |
| [P418](Passages.lean#L3207-L3213) | [§4, p. 8](../III/paper.pdf#page=8) | Color coordinates preserve the exact distances within each group |
| [P419](Passages.lean#L3217-L3232) | [§5, p. 9](../III/paper.pdf#page=9) | Termination of singular shifts on successive supports |
| [P420](Passages.lean#L3233-L3241) | [§5, p. 9](../III/paper.pdf#page=9) | Six equal widths and the count of eighteen squared widths |
| [P421](Passages.lean#L3245-L3255) | [§6, p. 9](../III/paper.pdf#page=9) | The random permutations and the probability of a trapped set |
| [P422](Passages.lean#L3256-L3259) | [§6, p. 10](../III/paper.pdf#page=10) | Finite search for the required edge sets |
| [P423](Passages.lean#L3260-L3268) | [§6, p. 10](../III/paper.pdf#page=10) | The edge cuts, the degree bound and the constant 4000 on a single graph |
| [P424](Passages.lean#L3269-L3277) | [§6, p. 10](../III/paper.pdf#page=10) | The ordered ports, the degree bound and the matched pairs |
| [P425](Passages.lean#L3278-L3287) | [§6, p. 11](../III/paper.pdf#page=11) | Representatives of the clusters and the variance bound |
| [P426](Passages.lean#L3288-L3293) | [§6, p. 11](../III/paper.pdf#page=11) | Projection overlaps and squared distances between projections |
| [P427](Passages.lean#L3294-L3299) | [§6, p. 11](../III/paper.pdf#page=11) | Soft matching errors and small overlap blocks |
| [P428](Passages.lean#L3303-L3314) | [§7, p. 12](../III/paper.pdf#page=12) | The centered signed simplex and its Gram matrix |
| [P429](Passages.lean#L3315-L3318) | [§7, p. 13](../III/paper.pdf#page=13) | The largest admissible number of clusters |
| [P430](Passages.lean#L3319-L3326) | [§7, p. 13](../III/paper.pdf#page=13) | Padding the simplex at the original radius |
| [P431](Passages.lean#L3327-L3333) | [§7, p. 13](../III/paper.pdf#page=13) | The two lower-bound regimes and the short instances |
| [P432](Passages.lean#L3334-L3336) | [§7, p. 13](../III/paper.pdf#page=13) | The exact cost of an edgeless input with positive width |
| [P433](Passages.lean#L3340-L3350) | [§8, p. 13](../III/paper.pdf#page=13) | Multiplicity counts for the rows and the matched edges |
| [P434](Passages.lean#L3351-L3358) | [§8, p. 14](../III/paper.pdf#page=14) | Exponential growth of the number of ports in the written bit length |
| [P435](Passages.lean#L3359-L3365) | [§8, p. 14](../III/paper.pdf#page=14) | The signs of the internal error and the variance constant on singleton rows |
| [P436](Passages.lean#L3366-L3383) | [§8, p. 14](../III/paper.pdf#page=14) | The weighted second moment from the port representatives |
| [P437](Passages.lean#L3384-L3391) | [§8, p. 15](../III/paper.pdf#page=15) | The all-ones specialization |
| [P438](Passages.lean#L3392-L3404) | [§8, p. 15](../III/paper.pdf#page=15) | The incidence matrix and its three invariant spaces |
| [P439](Passages.lean#L3405-L3409) | [§8, p. 15](../III/paper.pdf#page=15) | Two incidence counts and the positive quadratic form |
| [P440](Passages.lean#L3410-L3420) | [§8, p. 15](../III/paper.pdf#page=15) | Tensor weights, support cliques and the ratio to the clique bound |
| [P441](Passages.lean#L3424-L3431) | [§9, p. 16](../III/paper.pdf#page=16) | The output for a nearly equilateral input |
| [P442](Passages.lean#L3432-L3436) | [§9, p. 16](../III/paper.pdf#page=16) | A unit simplex at aspect one |
| [P443](Passages.lean#L3437-L3446) | [§9, p. 16](../III/paper.pdf#page=16) | Comparing the binary laws along every prefix of the sample |
| [P444](Passages.lean#L3447-L3456) | [§9, p. 17](../III/paper.pdf#page=17) | The conditional row increment and its total second moment |
| [P445](Passages.lean#L3457-L3465) | [§9, p. 18](../III/paper.pdf#page=18) | A common fixed point and one word for all the edge tests |
| [P446](Passages.lean#L3466-L3472) | [§9, p. 18](../III/paper.pdf#page=18) | The simultaneous motion estimate and the final dilation |
| [P447](Passages.lean#L3476-L3480) | [§10, p. 18](../III/paper.pdf#page=18) | The least integer budget for an integer-valued cost |
| [P448](Passages.lean#L3481-L3484) | [§10, p. 19](../III/paper.pdf#page=19) | The unit-cost counterexample at a closed score cut |
| [P449](Passages.lean#L3485-L3490) | [§10, p. 19](../III/paper.pdf#page=19) | Two simultaneous integer budgets and the Pareto comparison |
| [P450](Passages.lean#L3491-L3500) | [§10, p. 19](../III/paper.pdf#page=19) | Transfer of actual minima and the converse obstruction |
| [P451](Passages.lean#L3501-L3510) | [§10, p. 20](../III/paper.pdf#page=20) | Example 10.2 on the factor eleven and the square-root error |
| [P452](Passages.lean#L3511-L3514) | [§10, p. 20](../III/paper.pdf#page=20) | Equal all-order suprema with different inverse costs |
| [P453](Passages.lean#L3515-L3521) | [§10, p. 20](../III/paper.pdf#page=20) | A maximizing rank vector at a fixed order |
| [P454](Passages.lean#L3522-L3534) | [§10, p. 21](../III/paper.pdf#page=21) | Nonmonotonicity, padding and the eventual residue classes |
| [P455](Passages.lean#L3535-L3548) | [§10, p. 21](../III/paper.pdf#page=21) | Downward closure and the possible total ranks |
| [P456](Passages.lean#L3552-L3559) | [§11, p. 22](../III/paper.pdf#page=22) | Local Smith coordinates and the negative depths |
| [P457](Passages.lean#L3560-L3563) | [§11, p. 22](../III/paper.pdf#page=22) | A repeated projection of denominator five and index five to the power r |
| [P458](Passages.lean#L3564-L3572) | [§11, p. 23](../III/paper.pdf#page=23) | The shared lattice, its index and its common denominator |
| [P459](Passages.lean#L3573-L3578) | [§11, p. 23](../III/paper.pdf#page=23) | Scalar and reciprocal-swap examples for iterated costs |
| [P460](Passages.lean#L3579-L3586) | [§11, p. 23](../III/paper.pdf#page=23) | Enumerating the bounded rational grid and counting its bits |
| [P461](Passages.lean#L3587-L3605) | [§11, p. 24](../III/paper.pdf#page=24) | Schur elimination, intermediate lengths and negative certificates |
| [P462](Passages.lean#L3606-L3618) | [§11, p. 24](../III/paper.pdf#page=24) | From a certified frame approximation to a rational projection |
| [P463](Passages.lean#L3619-L3624) | [§11, p. 25](../III/paper.pdf#page=25) | Word and polynomial errors on a common list of observables |
| [P464](Passages.lean#L3625-L3635) | [§11, p. 25](../III/paper.pdf#page=25) | Strict isolation and the intermediate and limiting schedules |
| [P465](Passages.lean#L3639-L3644) | [§12, p. 26](../III/paper.pdf#page=26) | The two-line example for trace loss and rank loss |
| [P466](Passages.lean#L3645-L3648) | [§12, p. 26](../III/paper.pdf#page=26) | The bounding rectangle and its lower left corner |
| [P467](Passages.lean#L3649-L3654) | [§12, p. 27](../III/paper.pdf#page=27) | Taking independent copies at one order, in the envelope and at the limit |
| [P468](Passages.lean#L3655-L3661) | [§12, p. 28](../III/paper.pdf#page=28) | The unique minimizing face and the copied examples |
| [P469](Passages.lean#L3662-L3675) | [§12, p. 28](../III/paper.pdf#page=28) | The null ideals for trace and rank and their different supports |
| [P470](Passages.lean#L3676-L3681) | [§12, p. 29](../III/paper.pdf#page=29) | Directed edge costs at the endpoints |
| [P471](Passages.lean#L3682-L3685) | [§12, p. 29](../III/paper.pdf#page=29) | Reversing an orientation can change the finite test |
| [P472](Passages.lean#L3689-L3693) | [§13, p. 29](../III/paper.pdf#page=29) | Factoring the Gram matrix over the specified field |
| [P473](Passages.lean#L3694-L3697) | [§13, p. 29](../III/paper.pdf#page=29) | A common amplification for the Gram blocks |
| [P474](Passages.lean#L3698-L3704) | [§13, p. 30](../III/paper.pdf#page=30) | Exact orthogonality and the strict spectral ratio |
| [P475](Passages.lean#L3705-L3711) | [§13, p. 30](../III/paper.pdf#page=30) | Cutting to a positive spectral subspace |
| [P476](Passages.lean#L3712-L3728) | [§13, p. 30](../III/paper.pdf#page=30) | Correcting the entries on one tested pair |
| [P477](Passages.lean#L3729-L3736) | [§13, p. 31](../III/paper.pdf#page=31) | The field-preserving shift that clears the edge mask |
| [P478](Passages.lean#L3737-L3743) | [§13, p. 31](../III/paper.pdf#page=31) | A witness at one vertex for the capped problem |
| [P479](Passages.lean#L3744-L3747) | [§13, p. 32](../III/paper.pdf#page=32) | Improved threshold and cost after normalization |
| [P480](Passages.lean#L3748-L3754) | [§13, p. 32](../III/paper.pdf#page=32) | Finite width, attainment and algebraic feasibility |
| [P481](Passages.lean#L3755-L3760) | [§13, p. 32](../III/paper.pdf#page=32) | The fixed-width and all-order spectral readings |
| [P482](Passages.lean#L3761-L3763) | [§13, p. 32](../III/paper.pdf#page=32) | Doubling prescribed positive block widths |
| [P483](Passages.lean#L3767-L3774) | [§14, p. 33](../III/paper.pdf#page=33) | The fixed-spectrum limit and a moving positive eigenvalue |
| [P484](Passages.lean#L3775-L3777) | [§14, p. 33](../III/paper.pdf#page=33) | From normalized nullity to graph score |
| [P485](Passages.lean#L3778-L3782) | [§14, p. 33](../III/paper.pdf#page=33) | Empty spectra and the logarithmic conventions |
| [P486](Passages.lean#L3783-L3799) | [§14, p. 33](../III/paper.pdf#page=33) | Entry heights, eigenvalue heights and the local degrees |
| [P487](Passages.lean#L3803-L3806) | [§15, p. 35](../III/paper.pdf#page=35) | A positive density of small positive eigenvalues at one measured corner |
| [P488](Passages.lean#L3807-L3813) | [§15, p. 36](../III/paper.pdf#page=36) | Writing the sum of squared residuals as a signed word list |
| [P489](Passages.lean#L3814-L3819) | [§15, p. 37](../III/paper.pdf#page=37) | Padding to an even square without changing the sum |
| [P490](Passages.lean#L3820-L3839) | [§15, p. 37](../III/paper.pdf#page=37) | Full reader cliques and decoding the words |
| [P491](Passages.lean#L3840-L3854) | [§15, p. 38](../III/paper.pdf#page=38) | The two columns, the measured corner and its normalized trace |
| [P492](Passages.lean#L3855-L3861) | [§15, p. 38](../III/paper.pdf#page=38) | Rational placement of a pair in a coordinate corner |
| [P493](Passages.lean#L3862-L3872) | [§15, p. 38](../III/paper.pdf#page=38) | A rotation of infinite order in the prescribed congruence class |
| [P494](Passages.lean#L3873-L3884) | [§15, p. 39](../III/paper.pdf#page=39) | The lower trace bound and recovery of a soft table |
| [P495](Passages.lean#L3885-L3892) | [§15, p. 39](../III/paper.pdf#page=39) | Localization of the pseudodeterminant and the logarithmic price |
| [P496](Passages.lean#L3893-L3897) | [§15, p. 40](../III/paper.pdf#page=40) | When bounded price excludes positive-target approximation |
| [P497](Passages.lean#L3898-L3905) | [§15, p. 40](../III/paper.pdf#page=40) | The limiting target for the two finite-group graphs |
| [P498](Passages.lean#L3906-L3908) | [§15, p. 40](../III/paper.pdf#page=40) | The two prices for the cubic graph of Volume II at its limiting target |
| [P499](Passages.lean#L3909-L3913) | [§15, p. 41](../III/paper.pdf#page=41) | Zero infimum without a zero-trace configuration |
| [P500](Passages.lean#L3917-L3920) | [§16, p. 41](../III/paper.pdf#page=41) | Loss of edge orthogonality at arbitrarily small positive times |
| [P501](Passages.lean#L3921-L3927) | [§16, p. 41](../III/paper.pdf#page=41) | Mean readings, limits and a stationary example |
| [P502](Passages.lean#L3928-L3937) | [§16, p. 42](../III/paper.pdf#page=42) | Evolution of the metric and the transported projections |
| [P503](Passages.lean#L3938-L3945) | [§16, p. 42](../III/paper.pdf#page=42) | Integrating the counts of the logarithmic heights |
| [P504](Passages.lean#L3946-L3955) | [§16, p. 42](../III/paper.pdf#page=42) | Cutting the trajectory to the surviving directions |
| [P505](Passages.lean#L3959-L3963) | [§17, p. 43](../III/paper.pdf#page=43) | Fixed finite caps and the limit of a strict start |
| [P506](Passages.lean#L3964-L3971) | [§17, p. 43](../III/paper.pdf#page=43) | Dimension-independent continuity bounds for the flow |
| [P507](Passages.lean#L3972-L3974) | [§17, p. 44](../III/paper.pdf#page=44) | The dynamical gap on the all-order unit example |
| [P508](Passages.lean#L3978-L4004) | [§18, p. 44](../III/paper.pdf#page=44) | Real coordinates for the Hermitian inertia constraint |
| [P509](Passages.lean#L4005-L4010) | [§18, p. 45](../III/paper.pdf#page=45) | The minimum-trace extreme point and its interior rank |
| [P510](Passages.lean#L4011-L4018) | [§18, p. 45](../III/paper.pdf#page=45) | Compression and the loss at a fixed height |
| [P511](Passages.lean#L4019-L4034) | [§18, p. 46](../III/paper.pdf#page=46) | Integrability and the correction of a finite-time reading |
| [P512](Passages.lean#L4035-L4049) | [§18, p. 46](../III/paper.pdf#page=46) | The variance of the centered logarithmic eigenvalues |
| [P513](Passages.lean#L4050-L4063) | [§18, p. 46](../III/paper.pdf#page=46) | The upper bound for the normalized inertia charge |
| [P514](Passages.lean#L4064-L4067) | [§18, p. 47](../III/paper.pdf#page=47) | The difference of the two suprema as a single-trajectory infimum |
| [P515](Passages.lean#L4068-L4071) | [§18, p. 47](../III/paper.pdf#page=47) | Removing unused coordinates at every time |
| [P516](Passages.lean#L4072-L4082) | [§18, p. 48](../III/paper.pdf#page=48) | The two fixed graphs at finite observation times |
| [P517](Passages.lean#L4083-L4093) | [§18, p. 48](../III/paper.pdf#page=48) | A uniform shortfall at large times under any fixed dimension cap |
| [P518](Passages.lean#L4097-L4100) | [§19, p. 49](../III/paper.pdf#page=49) | Matching infima with an open certificate endpoint |
| [P519](Passages.lean#L4101-L4107) | [§19, p. 49](../III/paper.pdf#page=49) | Composition of costs, errors and score changes with positive slack |
| [P520](Passages.lean#L4108-L4116) | [§19, p. 49](../III/paper.pdf#page=49) | One shared assignment in both directions of the eleven-axis example |
| [P521](Passages.lean#L4117-L4121) | [§19, p. 50](../III/paper.pdf#page=50) | Intersections of order sets and repetition at a common multiple |
| [P522](Passages.lean#L4122-L4126) | [§19, p. 50](../III/paper.pdf#page=50) | Opposite targets for a single unitary and the exact optimum |
| [P523](Passages.lean#L4130-L4136) | [§20, p. 50](../III/paper.pdf#page=50) | Minimum dimensions for two columns with inner product three quarters |
| [P524](Passages.lean#L4137-L4143) | [§20, p. 51](../III/paper.pdf#page=51) | Optimizing over compatible completions of the tested entries |
| [P525](Passages.lean#L4144-L4149) | [§20, p. 51](../III/paper.pdf#page=51) | Sharpness of the tree bound for a single bag |
| [P526](Passages.lean#L4150-L4154) | [§20, p. 52](../III/paper.pdf#page=52) | The path and the inconsistent triangle |
| [P527](Passages.lean#L4155-L4162) | [§20, p. 52](../III/paper.pdf#page=52) | Finding rational vectors of a specified length by enumeration |
| [P528](Passages.lean#L4166-L4175) | [§21, p. 52](../III/paper.pdf#page=52) | The original points and their reserved simplices |
| [P529](Passages.lean#L4176-L4184) | [§21, p. 53](../III/paper.pdf#page=53) | Mean readout, strong edge coloring and the correction terms |
| [P530](Passages.lean#L4185-L4194) | [§21, p. 54](../III/paper.pdf#page=54) | Hard degree grows with the port width while soft degree stays bounded |
| [P531](Passages.lean#L4195-L4198) | [§21, p. 54](../III/paper.pdf#page=54) | The tensor family and its change of rate |
| [P532](Passages.lean#L4202-L4210) | [§22, p. 55](../III/paper.pdf#page=55) | The sign average and the correlation tail bound |
| [P533](Passages.lean#L4211-L4222) | [§22, p. 55](../III/paper.pdf#page=55) | All pair distances in the input with anchors |
| [P534](Passages.lean#L4223-L4232) | [§22, p. 56](../III/paper.pdf#page=56) | Relative error and subtraction of a common offset |
| [P535](Passages.lean#L4233-L4239) | [§22, p. 56](../III/paper.pdf#page=56) | The distance matrix and the norm of a marked cross block |
| [P536](Passages.lean#L4240-L4245) | [§22, p. 57](../III/paper.pdf#page=57) | Every positive singular value with its multiplicity |
| [P537](Passages.lean#L4246-L4252) | [§22, p. 57](../III/paper.pdf#page=57) | Finite rank profiles and the minimum over anchor costs |

</details>

## References and assumptions

The [predicate register](Predicates.lean) distinguishes 528 mathematical predicates, 12 construction hypotheses, eight external inputs and three propositions that select branches of definitions. [CheckNonvacuity.lean](CheckNonvacuity.lean) tests both branches. The proofs declare no additional axioms.

### Construction hypotheses

Four numbered results retain construction hypotheses. In each case the estimate applies to supplied data. The accompanying proofs construct instances of those data.

| Result | What the estimate assumes | What the proof provides |
| --- | --- | --- |
| [II 2.3](../II/paper.pdf#page=5) | Both threshold implications at the same order, caps and the neutral minimum at $Bz$, and witnesses at a common $w<z$. | [`three_parameter_maximum`](../Paper/Inverse/Assembly/AttainedTransfer.lean) gives the first maximizing order and both bounds in each field. The construction of the cubic graph supplies the transfer. |
| [III 6.2](../III/paper.pdf#page=10) | A cut lower bound $h>0$ and a degree bound $D\ge0$. | [`Bounds.scalar_from_cuts`](../Paper/Bounds/Sparse/OrdinaryEdges.lean) derives $2D/h^2$ from edge counts. The same file constructs a graph with constant 4000. |
| [III 6.3](../III/paper.pdf#page=10) | The scalar inequality and at most $(k-1)D/2$ internal edges per cluster. | [`Bounds.projection_moment`](../Paper/Bounds/Sparse/ProjectionMoment.lean) takes projections only at the actual ports. [`Bounds.moment_graph`](../Paper/Bounds/Sparse/ProjectionMoment.lean) chooses the graph before the ranks and tolerances. |
| [III 8.1](../III/paper.pdf#page=14) | The general projection bound takes common nonnegative variance and degree bounds. | [`internal_oriented`](../Paper/Bounds/Weights/RowCopies.lean) selects each internal edge in just one direction. [`Bounds.Weighted.label_degree`](../Paper/Bounds/PortEstimates/LabelDegree.lean) counts the edges from the degrees. [`Bounds.Weighted.realized_graph`](../Paper/Bounds/Weights/WeightedRealization.lean) gives the counts and dimension bounds. [Given internal graphs](../Paper/Bounds/Weights/SuppliedRows.lean) are handled directly from the degree and cut counts. |

In 223 proofs, an intermediate step needs a construction hypothesis that the final statement omits. There are 485 such proof and hypothesis pairs. [PaperCoverage.lean](PaperCoverage.lean) checks that a source of each hypothesis occurs among the proof dependencies. The kernel checks how each proof uses its arguments. Matching the quantifiers and constants with the paper requires reading the statements.

<details>
<summary>All twelve hypotheses and their constructions</summary>

| Hypothesis | Where the proof supplies it |
| --- | --- |
| [`Saturation.Constant`](../Statement/Foundations/Padded/PaddedModel.lean#L16) | [`Arena.trimmed_constant`](../Paper/Foundations/Retained/TrimWindow.lean) proves the strict hit and the small-window loss $1/2-1/16$. [`MIPHalting.listed_gap_inputs`](../Paper/Foundations/RetainedCode/BareConstant.lean) derives the full half-unit endpoint loss from soundness. |
| [`Effective.Uniform`](../Statement/Foundations/Busy/ProgramGraphs.lean#L20) | [`PrintedGames.uniform`](../Theoretical/Foundations/GameCoding/ComputeGameGraph.lean) and [`listed_uniform`](../Theoretical/Foundations/RetainedCode/CompactPrinting.lean) compute the graph and its cap for the two numberings. |
| [`Effective.Separated`](../Statement/Foundations/Busy/ProgramGraphs.lean#L24) | [`MIPHalting.retained_with_gap`](../Paper/Foundations/RetainedCode/BareFamily.lean) uses the same printed family for the endpoint alternative, every padded interval and both worst-case dimensions. |
| [`Forms.CentralPair`](../Statement/Foundations/Groups/GroupData.lean#L351) | [`RootTable.central_pair`](../Paper/Foundations/Groups/RootGenerators.lean) checks generation and the central commutation laws from the group operations. |
| [`RankCost.ExpansionBound`](../Statement/Foundations/Groups/GroupData.lean#L57) | [`CentralPair.direct_expansion`](../Paper/Foundations/Groups/TableWord.lean) and the uniform repair give both estimates. [`RootTable.full_table_charges`](../Paper/Foundations/ConcreteWord/FullTableBounds.lean) keeps the same assignment when the signed word is inverted. |
| [`WindowTransfer`](../Statement/Inverse/Construction/Definitions.lean#L59) | [`Cubic.cubic_conversion`](../Paper/Inverse/Cubic/CubicConversion.lean) and [`CodeGraph.Diagram.cubic_spec`](../Paper/Inverse/EffectiveCubic/CubicAlgorithm.lean) construct both directions at the original order. [`windowTransfer_iff_optima`](../Paper/Inverse/Assembly/AttainedTransfer.lean) proves the equivalent fixed-order inequalities. |
| [`Controller.Repairs`](../Statement/Inverse/Processor/Registers.lean#L36) | [`repair_subring`](../Theoretical/Inverse/Processor/RationalPolar.lean) preserves the coefficient field. [`repairs_top`](../Theoretical/Inverse/Processor/WitnessPolar.lean) works in the tracial product. |
| [`Controller.Reads`](../Statement/Inverse/Timetable/PayoutData.lean#L16) | [`graph_conditions`](../Paper/Inverse/DiagramInput/ControllerConditions.lean) and [`contest_conditions`](../Paper/Inverse/DiagramInput/ControllerConditions.lean) construct the schedules, rank bounds and repairs for the graph and game inputs. |
| [`Controller.Supplies`](../Statement/Inverse/Timetable/SegmentData.lean#L24) | [`GraphPrint.strict_supply`](../Theoretical/Inverse/DiagramInput/StrictSupply.lean), the soft version and [`GamePrint.supply`](../Paper/Inverse/GamesInput/SupplyGame.lean) realize each row. [`Supplies.prefix_multiples`](../Theoretical/Inverse/Timetable/FiniteInputs.lean) gives a common order and all its positive multiples for a finite prefix. |
| [`Bounds.Expansion`](../Statement/Bounds/Sparse/Graph.lean#L16) | [`Expanders.internal_graph`](../Paper/Bounds/Sparse/FiniteExpander.lean) constructs the simple graph. [`Bounds.scalar_graph`](../Paper/Bounds/Sparse/OrdinaryEdges.lean) counts its incident and crossing edges. |
| [`Bounds.Poincare`](../Statement/Bounds/Geometry/Definitions.lean#L87) | [`Expansion.poincare`](../Theoretical/Bounds/Expansion/Expansion.lean) gives the variance estimate. [`Weighted.negative_constant`](../Paper/Bounds/Weights/NegativeExample.lean) explains the sign condition on singleton rows. |
| [`Bounds.ClusterTests`](../Statement/Bounds/Geometry/Definitions.lean#L96) | [`cluster_of_expansion`](../Theoretical/Bounds/Expansion/Expansion.lean) derives the counts and variance bound. [`Expanders.clusters`](../Paper/Bounds/Sparse/ClusterBuild.lean) supplies the tests for every $k\ge2$. |

</details>

### Cited results

The eight inputs below are explicit hypotheses. Lean checks the reductions that use them. The game results depend on the verifier constructions as well as their numerical bounds.

| Input and source | What the source supplies | What the library proves |
| --- | --- | --- |
| [`RealInput.Ordinary`](../Statement/Foundations/RealInput/BinaryDecision.lean#L23)<br>[Tarski, Theorem 37, p. 42](https://math.uchicago.edu/~shmuel/lg-readings/Tarski%27s%20original%20paper.pdf#page=46) | A decision procedure for elementary algebra. [The restriction used here](../Statement/Foundations/RealInput/BinaryDecision.lean) asks whether two terms built from variables, 0, 1, addition and multiplication agree at some real assignment. | [Clear signed fractions](../Theoretical/Foundations/RealInput/ClearingFractions.lean) with positive denominators and [compute the two terms](../Theoretical/Foundations/RealInput/ElementaryTest.lean). The conversion only needs computability. The proof of algebraic sampling is separate. |
| [`EtrInput.OrdinaryInversion`](../Statement/Foundations/EtrInput/EtrHardness.lean#L17)<br>[Abrahamsen, Adamaszek and Miltzow, Definition 5 and Theorem 7](https://arxiv.org/pdf/1704.06969v4#page=11) | The hardness direction of [ETR-INV](../Statement/Foundations/EtrInput/EtrHardness.lean) on finite sets of variables. The input here is an existential polynomial equation in binary prefix notation. | [Restrict and extend assignments](../Theoretical/Foundations/EtrInput/AssignmentExtension.lean), [compact the names](../Theoretical/Foundations/EtrInput/SolveNamed.lean) and [compose the graph printer](../Paper/Foundations/TapeComposition/EtrSingleFamily.lean) into a single polynomial-time machine. |
| [`HomInput.OrdinaryOdd`](../Statement/Foundations/HomInput/RawTargets.lean#L24)<br>[Ciardo et al., Definition 2.1 and Remark 2.2](https://arxiv.org/pdf/2609.20678v1#page=5), [Corollary 6.4](https://arxiv.org/pdf/2609.20678v1#page=30) | RE-completeness for the non-oracular odd graph $O_3=\mathrm{KG}(5,2)$. [The input](../Statement/Foundations/HomInput/RawTargets.lean) needs only a many-one reduction from blank-input halting. | [Specialize the program](../Theoretical/Foundations/SourcePrograms/ProgramSpecialization.lean) to the prescribed argument and [identify the fixed target](../Paper/Foundations/HomInput/NamedHardness.lean). |
| [`HomInput.OrdinaryCycle`](../Statement/Foundations/HomInput/RawTargets.lean#L28)<br>[Ciardo, Joubert and Mottet, Definition 90](https://arxiv.org/pdf/2511.23445v2#page=58), [Proposition 103](https://arxiv.org/pdf/2511.23445v2#page=64) | Undecidability for non-oracular homomorphisms to $C_5$. This is the only use of Proposition 103. | [Remove orientation and handle loops](../Theoretical/Foundations/HomInput/RemoveOrientation.lean), [identify the labelled cycle](../Theoretical/Foundations/HomInput/NameCases.lean) and transfer the obstruction to the attained threshold. |
| [`Effective.MIPHalting`](../Statement/Foundations/GameCoding/LiteratureGames.lean#L24)<br>[Ji et al., Theorem 12.6](https://arxiv.org/pdf/2001.04383v4#page=193), [Definitions 5.9–5.11](https://arxiv.org/pdf/2001.04383v4#page=53), [5.29](https://arxiv.org/pdf/2001.04383v4#page=64) and [5.33](https://arxiv.org/pdf/2001.04383v4#page=65) | A [finite verifier](../Statement/Foundations/GameCoding/LiteratureGames.lean) with a perfect finite-dimensional PCC strategy on a halting input and success at most $1/2$ otherwise. The two players may have distinct measurements. | [Count random tapes](../Theoretical/Foundations/GameAlgorithms/SamplerCounting.lean), [convert tensor probabilities](../Theoretical/Foundations/TwoPlayers/TensorProbabilities.lean), [normalize nonzero states](../Theoretical/Foundations/TwoPlayers/StateNormalization.lean) and [separate the two question lists](../Theoretical/Foundations/TwoPlayers/SeparateInput.lean). |
| [`Effective.MNYCompression`](../Statement/Foundations/GameCoding/LiteratureGames.lean#L60)<br>Mousavi, Nezhadi and Yuen, [§2.4](https://arxiv.org/pdf/2110.04651v2#page=26), [Theorem 6.1](https://arxiv.org/pdf/2110.04651v2#page=78), [Theorem 6.2](https://arxiv.org/pdf/2110.04651v2#page=80), [Pseudocodes 6–7 and Claim 6.3](https://arxiv.org/pdf/2110.04651v2#page=81), [equations (6.4)–(6.6)](https://arxiv.org/pdf/2110.04651v2#page=82), [Theorem 6.6](https://arxiv.org/pdf/2110.04651v2#page=85) and [Lemma 6.7](https://arxiv.org/pdf/2110.04651v2#page=86) | The [base and compressed tests](../Statement/Foundations/GameCoding/LiteratureGames.lean), including the one-step bound on oracularizable strategies and the soundness and nonattainment assertions of 6.2(4,5). Theorem 6.2(2) states synchronous value one. | [Choose a block for a tracial state](../Theoretical/Foundations/TracialGames/TraceRestriction.lean), [compute the branch masses](../Theoretical/Foundations/TaggedGames/PrefixMass.lean), [give unused answers zero weight](../Theoretical/Foundations/TaggedGames/AnswerPadding.lean), [derive the stage estimates](../Theoretical/Foundations/TaggedGames/CompressionStages.lean) and [iterate with commutation preserved](../Theoretical/Foundations/TaggedGames/SuperBranches.lean). For unequal tags only line 11 of the decider in Pseudocode 6 is used. For equal tags the checker in Pseudocode 7 delegates to the branch in lines 5 and 9. |
| [`Factor.SiegelFourSquares`](../Statement/Inverse/ScalarExtension/SquareCitation.lean#L15)<br>[Siegel, Hauptsatz (Satz 1), p. 259](https://gdz.sub.uni-goettingen.de/download/pdf/PPN266833020_0011/LOG_0022.pdf#page=15) | [Four squares in the number field](../Statement/Inverse/ScalarExtension/SquareCitation.lean) for a nonzero element positive at every real embedding. No bound on heights or assertion of integrality enters. | [Check all real embeddings](../Theoretical/Inverse/NumberField/PositiveNumber.lean), [treat zero and lift to polynomials](../Theoretical/Inverse/NumberField/LocalSquares.lean), then [combine the roots](../Theoretical/Inverse/NumberField/SpectralSquares.lean). |
| [`Bounds.Bag.MeyerDiagonal`](../Statement/Bounds/GramTree/GramTreeData.lean#L21)<br>[Meyer, Part II, p. 222](https://ngzh.ch/wp-content/uploads/2024/07/29_13.pdf#page=14). See also [Kapovich, Potyagailo and Vinberg, Lemma 2.4(a)](https://arxiv.org/pdf/math/0608415v3#page=5). | A nonzero integer vector on which an [integral diagonal form of signature $(4,1)$](../Statement/Bounds/GramTree/GramTreeData.lean) vanishes. | [Clear denominators and prove that the last coordinate is nonzero](../Theoretical/Bounds/LengthForms/FiveVariables.lean), then [represent the prescribed rational length](../Theoretical/Bounds/LengthSearch/RepresentLength.lean). The real and complex [tree minimum](../Paper/Bounds/TreeOrder/ExactTreeRank.lean) uses no arithmetic input. |

For example, [`EtrInput.single_complete`](../Paper/Foundations/TapeComposition/EtrSingleMachine.lean#L11) in [I 12.3](../I/paper.pdf#page=27) uses the inversion theorem in the hardness direction. The membership proof [`EtrInput.single_formula`](../Paper/Foundations/TapeComposition/EtrSingleMachine.lean#L22) has no cited input. [`FiniteTape.compose_timed`](../Theoretical/Foundations/TapeComposition/PolynomialSplice.lean) identifies the first machine’s output stack with the second machine’s input stack. Runs of $r$ and $s$ steps take $r+s$ steps together. If each transition of the first machine pushes at most $C$ symbols and the two time bounds are $P,Q$, the combined bound on an $N$-bit word is $P(N)+Q(N+CP(N))$. [`FiniteTape.collapse_certificate`](../Theoretical/Foundations/TapeComposition/CommonAlphabet.lean) gives one machine for a fixed chain and proves finiteness of its stacks, symbols, labels and states.

**Encoding conventions.** The source papers describe algorithms on finite words. The Lean statements use [binary prefix expressions](../Statement/Foundations/EtrInput/BinaryEquations.lean), [row-major adjacency matrices](../Statement/Foundations/HomInput/NamedRelations.lean) and [program indices](../Statement/Foundations/SourcePrograms/InterpreterInputs.lean). Input zero denotes the blank run. In I 12.3, a rational leaf with denominator $b>0$ gives an equation $bu=a$. Doubling and adding along the binary digits costs linearly many arithmetic gates. A tape can be stored as two stacks, with the current symbol in the control. These conventions explain how the cited algorithms enter the hypotheses. The Lean proofs start from those statements and check the subsequent reductions.

Two uses of real decision occur just after numbered results in Volume II. On p. 46, [`KernelDecision.decide_kernel`](../Paper/Inverse/KernelDecision/KernelAlgorithm.lean) decides the rational input problem after the finite dimension bound of II 21.3. On p. 71, [`Effective.degree_barrier`](../Paper/Inverse/StrictBudget/DegreeBarrier.lean) computes a capped optimum in the argument against a computable bound on near-optimal orders. The graph construction in II 31.1 uses the halting games and Siegel’s theorem. [PaperCoverage](PaperCoverage.lean) checks the inputs separately. In III 15.5, the two finite-group examples use no literature input. The subsequent cubic examples use Siegel through II 9.1.

## Declaration-by-declaration crosswalk

The [paper roots](PaperRoots.lean) and [supporting roots](TheoreticalRoots.lean) list the declarations checked against [Challenge](../Challenge.lean) and replayed in nanoda. The source links go to the first listed declaration in each file. Prepend `BoundaryDomains.` to a name or use `open BoundaryDomains`.

A number identifies one place that uses the declaration. A label such as **P041** refers to the passage register. **Via** means that a linked proof depends on the declaration, possibly through other lemmas. Of 12,173 declarations, 3,269 appear directly in the registers and 8,864 occur further down their proof dependencies. The remaining 40 stand on their own as library lemmas.

### Paper results

<details>
<summary>Volume I · 911 theorems</summary>

| Source | Declarations and uses |
| --- | --- |
| [AdaptiveRank](../Paper/Foundations/AdaptiveQueries/AdaptiveRank.lean#L12) | I 12.1 · `FiniteTest.rank_queries` |
| [ParallelProbes](../Paper/Foundations/AdaptiveQueries/ParallelProbes.lean#L15) | I 12.1 · `FiniteTest.parallel_ranks` `FiniteTest.order_value` |
| [Attainment](../Paper/Foundations/Alternation/Attainment.lean#L18) | I 5.1 · `Flips.game_at_order` `Flips.game_threshold_reduction` `Flips.game_value` |
| [GraphEmbedding](../Paper/Foundations/Alternation/GraphEmbedding.lean#L16) | I 2.1 · `Flips.exact_embedding` `Flips.table_embedding` |
| [AttainedLanguage](../Paper/Foundations/Attained/AttainedLanguage.lean#L17) | Via I 5.1 · `Attained.odd_hardness`<br>I 5.1 · `Attained.cycle_family` `Attained.attained_language` |
| [ClockReduction](../Paper/Foundations/Attained/ClockReduction.lean#L15) | I 5.1 · `Attained.build_clocks` |
| [FiniteEnumeration](../Paper/Foundations/Attained/FiniteEnumeration.lean#L17) | P027 · `Attained.test_reaches`<br>I 5.1 · `Attained.enumerable`<br>P030 · `Attained.bounded_decider` |
| [HomReduction](../Paper/Foundations/Attained/HomReduction.lean#L17) | Via I 5.1 · `Attained.game_comparison`<br>I 5.1 · `Attained.hom_reduction`<br>Via I 5.1 · `Attained.reduce_maps` |
| [PatternRespect](../Paper/Foundations/Attained/PatternRespect.lean#L18) | Via I 5.1 · `Attained.Pattern.projective` |
| [IntegerCompleteness](../Paper/Foundations/AttainedScope/IntegerCompleteness.lean#L15) | I 5.1 · `Attained.integer_cycle_family` `Attained.integer_language` |
| [SeparateInputs](../Paper/Foundations/AttainedScope/SeparateInputs.lean#L13) | I 5.1 · `Attained.integer_test` `Attained.integer_enumeration` `Attained.integer_hardness` `Attained.integer_undecidable` `Attained.order_obstruction` |
| [SizedReduction](../Paper/Foundations/AttainedScope/SizedReduction.lean#L15) | I 5.1 · `Attained.short_hom` |
| [BaseCheck](../Paper/Foundations/Busy/BaseCheck.lean#L18) | Via P205 · `Effective.Separated.signal` `Effective.Separated.transfer` `Effective.Separated.first_signal`<br>Via I 30.2 · `Effective.Separated.no_first` |
| [BoundSignal](../Paper/Foundations/Busy/BoundSignal.lean#L18) | P205 · `Effective.Separated.early_signal`<br>I 30.2 · `Effective.Separated.eventual_solver` |
| [BusyComparison](../Paper/Foundations/Busy/BusyComparison.lean#L20) | I 30.2 · `Effective.busy_comparison` `Effective.busy_growth` |
| [BusyConnected](../Paper/Foundations/Busy/BusyConnected.lean#L18) | Via I 30.2 · `Effective.Separated.member_graph` `Effective.Separated.member_minimum` |
| [BusyDegrees](../Paper/Foundations/Busy/BusyDegrees.lean#L16) | I 30.2 · `Effective.busy_degree` |
| [BusyFinal](../Paper/Foundations/Busy/BusyFinal.lean#L18) | Via I 30.2 · `Effective.Separated.equal_endpoints`<br>I 30.2 · `Effective.busy_family` |
| [BusyResult](../Paper/Foundations/Busy/BusyResult.lean#L17) | I 30.2 · `Effective.worst_dimensions` |
| [LowerCycle](../Paper/Foundations/Busy/LowerCycle.lean#L18) | Via I 30.2 · `Effective.BB_strict` `Effective.positive_runtime` `Effective.Separated.lower_change` |
| [NearHit](../Paper/Foundations/Busy/NearHit.lean#L16) | P204 · `Effective.Separated.near_le_hit` |
| [ProductQuery](../Paper/Foundations/Busy/ProductQuery.lean#L19) | Via P205 · `Effective.Separated.target_query` `Effective.Separated.order_run` `Effective.Separated.entry_run`<br>P205 · `Effective.Separated.maximum_run` |
| [ReflectionLength](../Paper/Foundations/Busy/ReflectionLength.lean#L19) | I 30.2 · `Effective.Separated.reflection`<br>P204 · `Effective.Separated.hard_padding` |
| [UpperCycle](../Paper/Foundations/Busy/UpperCycle.lean#L19) | Via I 30.2 · `Effective.strict_target` `Effective.Separated.strict_halts` `Effective.Separated.strict_works` `Effective.Separated.upper_change` |
| [WindowWitness](../Paper/Foundations/Busy/WindowWitness.lean#L18) | Via I 30.1 · `Effective.Separated.true_score` `Effective.Separated.soft_score`<br>P204 · `Effective.Separated.pad_hit`<br>Via I 30.1 · `Effective.Separated.flat`<br>P201 · `Effective.Separated.value_le`<br>I 30.2 · `Effective.hit_iff`<br>Via P204 · `Effective.strict_to_near` `Effective.Separated.first` |
| [BoundaryExamples](../Paper/Foundations/CapExamples/BoundaryExamples.lean#L12) | I 6.2 · `Tickets.finite_tickets` |
| [LowBudget](../Paper/Foundations/CapExamples/LowBudget.lean#L12) | I 6.1 · `Tickets.first_budget` |
| [UniformReplacement](../Paper/Foundations/CapExamples/UniformReplacement.lean#L12) | I 6.1 · `Family.common_window` `Family.replace_under_cap` |
| [OddIncrease](../Paper/Foundations/ChainEndpoints/OddIncrease.lean#L11) | Via I 3.1 · `Cycle.jump_lt_one`<br>I 3.1 · `Cycle.first_increase`<br>I 8.1 · `Cycle.order_drop` |
| [PairExample](../Paper/Foundations/ChainEndpoints/PairExample.lean#L11) | I 1.1 · `Flips.two_questions` |
| [PentagonParameters](../Paper/Foundations/ChainEndpoints/PentagonParameters.lean#L14) | I 3.1 · `Cycle.five_parameters` |
| [QuantumComparison](../Paper/Foundations/ChainEndpoints/QuantumComparison.lean#L12) | I 2.1 · `Flips.parameter_chain` |
| [Pairing](../Paper/Foundations/Chains/Pairing.lean#L18) | I 1.1 · `Flips.attained_count` `Flips.pairing`<br>P010 · `Flips.classical_clock` |
| [ClauseComposition](../Paper/Foundations/ClauseGraph/ClauseComposition.lean#L14) | I 12.1 · `ThreeCNF.single_transfer` |
| [ClauseMachine](../Paper/Foundations/ClauseGraph/ClauseMachine.lean#L15) | I 12.1 · `ThreeCNF.graph_machine` `ThreeCNF.query_machine`<br>Via I 12.1 · `ThreeCNF.reductions`<br>I 12.1 · `ThreeCNF.order_one_reduction` |
| [OrderOneTargets](../Paper/Foundations/ClauseGraph/OrderOneTargets.lean#L15) | I 12.1 · `ThreeCNF.one_score` `ThreeCNF.one_cap` `ThreeCNF.thresholds` `ThreeCNF.order_query` |
| [ShortReduction](../Paper/Foundations/ClauseGraph/ShortReduction.lean#L15) | I 12.1 · `ThreeCNF.padding_machine` `ThreeCNF.short_machine` `ThreeCNF.short_threshold` `ThreeCNF.short_reduction` |
| [ClipGraph](../Paper/Foundations/Clipping/ClipGraph.lean#L18) | I 29.2 · `Clip.clipping` `Clip.clip_unit` |
| [FixedThreshold](../Paper/Foundations/Clipping/FixedThreshold.lean#L16) | I 14.2 · `Clip.threshold_graph`<br>Via I 28.3 · `Clip.lower_signal` |
| [IsolatedBranch](../Paper/Foundations/Clipping/IsolatedBranch.lean#L22) | Via I 29.2 · `Clip.clipped_soft` `Clip.independent_branch`<br>I 29.2 · `Clip.clipped_plateau`<br>Via I 29.2 · `Clip.unit_available` |
| [RationalShift](../Paper/Foundations/Clipping/RationalShift.lean#L17) | Via I 29.2 · `Clip.rational_offset`<br>I 29.2 · `Clip.rational_shift` |
| [ReverseGap](../Paper/Foundations/Clipping/ReverseGap.lean#L15) | Via I 28.2 · `Clip.cross_connected`<br>I 28.2 · `Clip.reverse_signal`<br>I 28.3 · `Clip.two_promises` |
| [FormDefect](../Paper/Foundations/Coefficients/FormDefect.lean#L13) | Via I 24.1 · `Factor.adjoint_defect`<br>I 24.1 · `Factor.completion_original` |
| [ChosenCenters](../Paper/Foundations/ConcreteForms/ChosenCenters.lean#L16) | I 19.1 · `Forms.projected_bound` `Forms.chosen_centers` |
| [HermitianTriangle](../Paper/Foundations/ConcreteForms/HermitianTriangle.lean#L14) | I 17.1 · `Forms.hermitian_triangle` |
| [TangentEnergy](../Paper/Foundations/ConcreteForms/TangentEnergy.lean#L18) | I 19.2 · `Forms.CentralPair.tangent_energy` |
| [CharacteristicAngle](../Paper/Foundations/ConcreteWord/CharacteristicAngle.lean#L16) | I 18.2 · `RootTable.characteristic_angle` |
| [FullTableBounds](../Paper/Foundations/ConcreteWord/FullTableBounds.lean#L15) | I 19.3 · `RootTable.table_floor_le` `RootTable.full_table_expansion` `RootTable.full_table_kernel`<br>I 20.1 · `RootTable.full_table_charges` |
| [GeneratorBound](../Paper/Foundations/ConcreteWord/GeneratorBound.lean#L13) | I 18.1 · `LocalRepair.finite_generators` `LocalRepair.generator_bound` |
| [GeometricMultiplicity](../Paper/Foundations/ConcreteWord/GeometricMultiplicity.lean#L13) | I 19.3 · `RootTable.multiplicity_bound` `RootTable.multiplicity_min` `RootTable.geometric_multiplicity` |
| [CorrectedValues](../Paper/Foundations/Correction/CorrectedValues.lean#L14) | Via I 28.1 · `Correction.corrected_values`<br>I 28.1 · `Correction.rational_correction` |
| [CorrectionBound](../Paper/Foundations/Correction/CorrectionBound.lean#L16) | Via I 28.1 · `Correction.corrected_envelope`<br>I 28.1 · `Correction.corrected_soft` |
| [FrameReader](../Paper/Foundations/Correction/FrameReader.lean#L15) | Via I 28.1 · `Correction.frame_reader` `Correction.assembled_arm` |
| [LocalBalance](../Paper/Foundations/Correction/LocalBalance.lean#L17) | Via I 28.1 · `Correction.reader_balance` `Correction.balance` |
| [RationalExample](../Paper/Foundations/Correction/RationalExample.lean#L14) | Via I 28.1 · `Correction.all_readers`<br>I 28.1 · `Correction.order_witness` |
| [FieldRepair](../Paper/Foundations/Costs/FieldRepair.lean#L15) | Via I 10.1 · `trim_many`<br>I 10.1 · `field_repair` `strict_rank_penalty` |
| [FinitePrice](../Paper/Foundations/Costs/FinitePrice.lean#L13) | Via I 4.1 · `envelope_le_traceValue`<br>P056 · `traceValue_mono`<br>Via I 4.1 · `soft_le_traceValue`<br>Via I 3.1 · `rewarded_le_beta`<br>Via I 4.1 · `beta_antitone` `traceValue_le_beta_add` `soft_le_beta`<br>Via P309 · `beta_le_window`<br>I 4.1 · `price_bounds` |
| [PriceLimit](../Paper/Foundations/Costs/PriceLimit.lean#L13) | I 4.1 · `beta_tendsto` `traceValue_tendsto`<br>Via I 25.2 · `price_plateau`<br>Via II 23.2 · `strict_of_zero_traceError`<br>Via I 25.2 · `price_nonattainment` |
| [ResidualInverse](../Paper/Foundations/Costs/ResidualInverse.lean#L14) | Via P302 · `Residual.gram_in_frame`<br>P302 · `Residual.inverse_cut` |
| [ResidualRead](../Paper/Foundations/Costs/ResidualRead.lean#L15) | Via II 19.1 · `Residual.read_vertex` `Residual.reflected_loss` `Residual.read` |
| [UnitaryCost](../Paper/Foundations/Costs/UnitaryCost.lean#L13) | Via II 19.1 · `Residual.normalized` `Residual.unitary_min`<br>I 10.3 · `Residual.strict_program`<br>II 19.1 · `Residual.same_threshold`<br>I 10.3 · `Residual.unitary_cost` |
| [WindowNormalization](../Paper/Foundations/Costs/WindowNormalization.lean#L13) | I 10.3 · `Residual.normalized_example` `Residual.normalization_gap` |
| [OddPrice](../Paper/Foundations/Dedicated/OddPrice.lean#L13) | Via I 4.1 · `Dedicated.price_shift`<br>I 4.1 · `Dedicated.cycle_price_lipschitz` `Dedicated.cycle_price` |
| [PentagonGain](../Paper/Foundations/Dedicated/PentagonGain.lean#L14) | I 3.1 · `Dedicated.winning_pentagon` |
| [BitLength](../Paper/Foundations/Denominators/BitLength.lean#L17) | I 9.3 · `GridCost.bit_length` |
| [FixedCost](../Paper/Foundations/Denominators/FixedCost.lean#L16) | I 9.3 · `GridCost.threshold_cost` `GridCost.least_bits` |
| [Simultaneous](../Paper/Foundations/Denominators/Simultaneous.lean#L15) | Via I 9.2 · `GridCost.include_rational`<br>I 9.2 · `GridCost.realize_vector` `GridCost.fixed_bounds` `GridCost.capped_bounds` |
| [UniformRanks](../Paper/Foundations/Denominators/UniformRanks.lean#L17) | I 9.2 · `GridCost.rank_equivalence` |
| [ClassicalSlots](../Paper/Foundations/DiagonalGame/ClassicalSlots.lean#L15) | I 3.1 · `Diagonal.classical_value` `Diagonal.shared_randomness` |
| [EntangledLower](../Paper/Foundations/DiagonalGame/EntangledLower.lean#L19) | I 3.1 · `Diagonal.selector_mem` `Diagonal.entangled_lower` `Diagonal.packing_lower` `Diagonal.pentagon_margin` |
| [OracularValue](../Paper/Foundations/EdgeContexts/OracularValue.lean#L19) | I 5.1 · `Oracular.product_measurement` `Oracular.unique_marginals` `Oracular.full_score` |
| [BudgetScore](../Paper/Foundations/EdgeOrders/BudgetScore.lean#L13) | I 8.1 · `OrderAudit.capped_iff` |
| [BranchHardness](../Paper/Foundations/EffectiveCuts/BranchHardness.lean#L18) | I 14.2 · `Effective.UnitGraph.fixed_program`<br>Via P185 · `Effective.fixed_gap_hardness`<br>P185 · `Effective.fixed_gap_complete` |
| [BranchValue](../Paper/Foundations/EffectiveCuts/BranchValue.lean#L18) | Via II 32.4 · `Effective.Graph.gap`<br>Via P185 · `Effective.Graph.le_soft`<br>Via II 32.4 · `Effective.Graph.nonneg`<br>P185 · `Effective.Graph.gap_nonneg`<br>Via I 29.2 · `Effective.Graph.union_soft`<br>Via P195 · `Effective.Graph.union_strict` `Effective.Graph.union_gap`<br>Via I 28.3 · `Effective.Graph.copies_soft` `Effective.Graph.copies_strict`<br>Via I 29.2 · `Effective.Graph.empty_soft` |
| [CompleteLevels](../Paper/Foundations/EffectiveCuts/CompleteLevels.lean#L18) | I 14.2 · `Effective.fixed_positive_rational`<br>I 28.2 · `Effective.other_cuts` |
| [CompletenessCriterion](../Paper/Foundations/EffectiveCuts/CompletenessCriterion.lean#L16) | I 29.3 · `Effective.exact_criteria` |
| [DyadicComparisons](../Paper/Foundations/EffectiveCuts/DyadicComparisons.lean#L17) | I 13.1 · `Effective.dyadic_comparisons` |
| [EffectiveCorrection](../Paper/Foundations/EffectiveCuts/EffectiveCorrection.lean#L14) | Via I 14.2 · `Effective.UnitGraph.shift` |
| [GapTest](../Paper/Foundations/EffectiveCuts/GapTest.lean#L15) | Via I 13.1 · `Effective.compare_all_orders` `Effective.gap_level`<br>P189 · `Effective.fixed_gap_level` |
| [JointReductions](../Paper/Foundations/EffectiveCuts/JointReductions.lean#L17) | P195 · `Effective.perfect_equality`<br>I 29.3 · `Effective.reduction_chain` |
| [LabelledTests](../Paper/Foundations/EffectiveCuts/LabelledTests.lean#L16) | Via I 28.2 · `Effective.partition_level` `Effective.saturation_level` |
| [NumericSource](../Paper/Foundations/EffectiveCuts/NumericSource.lean#L18) | Via I 28.3 · `Effective.MIPHalting.numeric`<br>I 28.3 · `Effective.MIPHalting.doubled` |
| [PartitionHardness](../Paper/Foundations/EffectiveCuts/PartitionHardness.lean#L14) | Via I 28.2 · `Effective.saturation_hardness`<br>I 28.2 · `Effective.partition_hardness` `Effective.UnitGraph.reverse_program` |
| [PositiveGapBounds](../Paper/Foundations/EffectiveCuts/PositiveGapBounds.lean#L18) | P401 · `Effective.equality_hardness`<br>P186 · `Effective.gap_positive_iff` `Effective.positive_gap_hardness`<br>I 28.2 · `Effective.positive_gap_level` |
| [PromiseImages](../Paper/Foundations/EffectiveCuts/PromiseImages.lean#L14) | Via I 28.3 · `Effective.UnitGraph.forward`<br>I 28.3 · `Effective.UnitGraph.opposites` |
| [PromiseSignals](../Paper/Foundations/EffectiveCuts/PromiseSignals.lean#L16) | I 28.3 · `Effective.Separates.inseparable`<br>Via I 28.3 · `Effective.HalfAccuracy.separates`<br>I 28.3 · `Effective.no_half` |
| [RealClip](../Paper/Foundations/EffectiveCuts/RealClip.lean#L13) | Via I 29.2 · `Effective.UnitGraph.branch_formula`<br>I 29.2 · `Effective.UnitGraph.formula` |
| [ReverseMachine](../Paper/Foundations/EffectiveCuts/ReverseMachine.lean#L15) | Via I 28.3 · `Effective.UnitGraph.reversed`<br>Via I 28.2 · `Effective.UnitGraph.equality_signal` |
| [SaturationManyOne](../Paper/Foundations/EffectiveCuts/SaturationManyOne.lean#L16) | Via I 14.2 · `Effective.MNYCompression.scores`<br>Via I 28.2 · `Effective.strict_equal_hardness`<br>P401 · `Effective.perfect_hardness`<br>P086 · `Effective.high_hardness` |
| [SoftTest](../Paper/Foundations/EffectiveCuts/SoftTest.lean#L15) | Via I 13.1 · `Effective.high_level`<br>Via II 32.3 · `Effective.soft_upper` |
| [StrictTest](../Paper/Foundations/EffectiveCuts/StrictTest.lean#L17) | Via I 13.1 · `Effective.strict_level`<br>Via I 28.2 · `Effective.strict_equal_level` |
| [ThresholdLevels](../Paper/Foundations/EffectiveCuts/ThresholdLevels.lean#L16) | Via I 28.2 · `Effective.levels_iff` `Effective.low_level`<br>I 28.2 · `Effective.perfect_level` `Effective.equality_level` |
| [UnitValues](../Paper/Foundations/EffectiveCuts/UnitValues.lean#L15) | I 14.2 · `Effective.unit_graph_exists`<br>Via I 29.2 · `Effective.rational_shift_graph`<br>P087 · `Effective.UnitGraph.gap_one` |
| [UniversalCut](../Paper/Foundations/EffectiveCuts/UniversalCut.lean#L15) | I 29.2 · `Effective.UnitGraph.cut` |
| [UpperCutConsequences](../Paper/Foundations/EffectiveCuts/UpperCutConsequences.lean#L10) | I 28.2 · `Effective.upper_cut_consequences` |
| [FixedHeight](../Paper/Foundations/EndpointCosts/FixedHeight.lean#L13) | I 11.1 · `RootTable.half_intervals` |
| [IntervalClosed](../Paper/Foundations/EndpointCosts/IntervalClosed.lean#L13) | I 11.1 · `Pricing.plateau_targets` |
| [UnitInterval](../Paper/Foundations/EndpointCosts/UnitInterval.lean#L13) | I 11.1 · `RootTable.joined_targets` |
| [BinaryHardness](../Paper/Foundations/EtrInput/BinaryHardness.lean#L18) | Via I 12.3 · `EtrInput.name_reduction` `EtrInput.index_reduction`<br>P076 · `EtrInput.source_step`<br>I 12.3 · `EtrInput.inversion_input` |
| [BothPrinters](../Paper/Foundations/EtrInput/BothPrinters.lean#L20) | I 12.3 · `EtrInput.name_machine` `EtrInput.index_machine` `EtrInput.binary_encoders` |
| [EtrInputResult](../Paper/Foundations/EtrInput/EtrInputResult.lean#L17) | I 12.3 · `EtrInput.named_complete` `EtrInput.named_tables` |
| [AlternationLimit](../Paper/Foundations/FiberWindow/AlternationLimit.lean#L14) | I 4.1 · `Flips.projected_supremum` `Flips.conjectures_iff` |
| [SignedGap](../Paper/Foundations/FiberWindow/SignedGap.lean#L17) | P021 · `Flips.independent_upper`<br>I 25.2 · `Flips.labelled_projective` `Flips.join_alternation` `Flips.signed_gap` |
| [WindowEmbedding](../Paper/Foundations/FiberWindow/WindowEmbedding.lean#L15) | I 2.1 · `Flips.window_embedding`<br>I 4.1 · `Flips.signed_endpoints` |
| [QuarticOverGaussian](../Paper/Foundations/FieldObstruction/QuarticOverGaussian.lean#L12) | Via I 24.4 · `RankCost.gaussian_minpoly`<br>I 24.4 · `RankCost.gaussian_irreducible` |
| [ElevenAxes](../Paper/Foundations/FiniteDecision/ElevenAxes.lean#L23) | Via I 12.2 · `FiniteTest.short_count`<br>I 12.2 · `FiniteTest.eleven_axes` |
| [EtrCompleteness](../Paper/Foundations/FiniteDecision/EtrCompleteness.lean#L19) | Via I 12.3 · `FiniteTest.formula_machine` `FiniteTest.formula_binary`<br>I 12.3 · `FiniteTest.ratio_member` `FiniteTest.compiled_reduction` `FiniteTest.fixed_etr_complete` |
| [ExplicitRows](../Paper/Foundations/FiniteDecision/ExplicitRows.lean#L14) | Via P166 · `FiniteTest.written_row`<br>P166 · `FiniteTest.written_rows` |
| [FixedOrders](../Paper/Foundations/FiniteDecision/FixedOrders.lean#L17) | Via I 12.3 · `FiniteTest.threshold_ratio`<br>I 12.3 · `FiniteTest.fixed_orders` |
| [FullDegree](../Paper/Foundations/FiniteDecision/FullDegree.lean#L18) | Via I 12.2 · `FiniteTest.zero_control`<br>I 12.2 · `FiniteTest.eleven_dvd` |
| [GraphMembership](../Paper/Foundations/FiniteDecision/GraphMembership.lean#L14) | Via I 12.3 · `FiniteTest.fixed_real_query` |
| [InputNumbering](../Paper/Foundations/FiniteDecision/InputNumbering.lean#L15) | I 12.3 · `FiniteTest.inversion_numbering` |
| [InvDimension](../Paper/Foundations/FiniteDecision/InvDimension.lean#L15) | Via I 12.3 · `FiniteTest.threshold_orders` |
| [InvImage](../Paper/Foundations/FiniteDecision/InvImage.lean#L19) | Via I 12.3 · `FiniteTest.order_real` `FiniteTest.real_le_complex` `FiniteTest.strict_at_most_soft` |
| [InvSound](../Paper/Foundations/FiniteDecision/InvSound.lean#L16) | Via I 12.3 · `FiniteTest.trace_ring`<br>I 12.3 · `FiniteTest.inv_sound` |
| [NumberedOrders](../Paper/Foundations/FiniteDecision/NumberedOrders.lean#L17) | Via I 12.3 · `FiniteTest.any_numbering` `FiniteTest.print_exists` `FiniteTest.printed_orders` |
| [PrintedGrowth](../Paper/Foundations/FiniteDecision/PrintedGrowth.lean#L14) | I 12.3 · `FiniteTest.printed_growth` |
| [ReadUnitaries](../Paper/Foundations/FiniteDecision/ReadUnitaries.lean#L19) | I 12.2 · `FiniteTest.read_model` |
| [ReductionBounds](../Paper/Foundations/FiniteDecision/ReductionBounds.lean#L15) | I 12.3 · `FiniteTest.reduction_bounds` |
| [ScalarWrite](../Paper/Foundations/FiniteDecision/ScalarWrite.lean#L18) | I 12.2 · `FiniteTest.write_model` |
| [ShortLimits](../Paper/Foundations/FiniteDecision/ShortLimits.lean#L22) | Via I 12.2 · `FiniteTest.read_ideal`<br>I 12.2 · `FiniteTest.limit_model` |
| [TraceSignal](../Paper/Foundations/FiniteDecision/TraceSignal.lean#L20) | Via I 12.3 · `FiniteTest.recover_assignment` |
| [FiniteAlphabetEtr](../Paper/Foundations/FiniteTape/FiniteAlphabetEtr.lean#L15) | I 12.3 · `FiniteTape.fixed_complete` |
| [NonzeroSolution](../Paper/Foundations/FiniteTape/NonzeroSolution.lean#L13) | I 12.2 · `Bounded.nonzero_tracial` `Bounded.compiled_quotient` |
| [AlgebraicWitness](../Paper/Foundations/FiniteTest/AlgebraicWitness.lean#L14) | I 12.1 · `FiniteTest.sample_cap` |
| [CapQuery](../Paper/Foundations/FiniteTest/CapQuery.lean#L14) | Library · `FiniteTest.running_nonneg`<br>Via P079 · `FiniteTest.value_le_running` `FiniteTest.running_le` `FiniteTest.cap_eq` |
| [CapSearch](../Paper/Foundations/FiniteTest/CapSearch.lean#L15) | I 12.1 · `FiniteTest.cap_search` |
| [PolynomialLength](../Paper/Foundations/FiniteTest/PolynomialLength.lean#L15) | I 12.1 · `FiniteTest.real_reductions`<br>I 12.3 · `FiniteTest.fixed_membership` |
| [RealFeasibility](../Paper/Foundations/FiniteTest/RealFeasibility.lean#L16) | Via I 12.1 · `FiniteTest.cap_attained` `FiniteTest.caps_iff` |
| [AssemblyPrinter](../Paper/Foundations/FiniteTestAssembly/AssemblyPrinter.lean#L22) | Via I 12.2 · `Bounded.assembly_printer` |
| [ExpandCertificate](../Paper/Foundations/FiniteTestAssembly/ExpandCertificate.lean#L22) | Via I 12.2 · `Template.assembled_certificate` |
| [ExpandLimits](../Paper/Foundations/FiniteTestAssembly/ExpandLimits.lean#L23) | Via I 12.2 · `Template.assembled_limit` `Template.assembled_trace` |
| [ExpandModels](../Paper/Foundations/FiniteTestAssembly/ExpandModels.lean#L22) | Via I 12.2 · `Template.assembled_model` `Template.model_from_assembly` |
| [InversionPrinter](../Paper/Foundations/FiniteTestCompiler/InversionPrinter.lean#L25) | Via I 12.3 · `Bounded.inversion_printer` |
| [PrintedOrders](../Paper/Foundations/FiniteTestCompiler/PrintedOrders.lean#L20) | Via I 12.3 · `Bounded.graph_algorithm` |
| [ReplicaPrinter](../Paper/Foundations/FiniteTestCompiler/ReplicaPrinter.lean#L24) | I 12.3 · `Bounded.replica_printer` `Bounded.replica_scores` |
| [TemplateRatio](../Paper/Foundations/FiniteTestCompiler/TemplateRatio.lean#L17) | Via I 12.3 · `Bounded.labelled_tests` |
| [TimedReductions](../Paper/Foundations/FiniteTestCompiler/TimedReductions.lean#L20) | I 12.3 · `Bounded.timed_reductions` |
| [IntegerSound](../Paper/Foundations/FiniteTestCost/IntegerSound.lean#L15) | Via I 12.1 · `FiniteVerify.program_iff` |
| [PolynomialVerifier](../Paper/Foundations/FiniteTestCost/PolynomialVerifier.lean#L17) | I 12.1 · `FiniteVerify.polynomial_verifier` |
| [FormulaAlgorithm](../Paper/Foundations/FiniteTestFormula/FormulaAlgorithm.lean#L18) | Via I 12.3 · `Bounded.emit_threshold` `Bounded.formula_algorithm` |
| [ClockedPrinter](../Paper/Foundations/FiniteTestLoops/ClockedPrinter.lean#L13) | Via I 12.2 · `Bounded.emitted` |
| [ArbitraryLists](../Paper/Foundations/FiniteTestPatterns/ArbitraryLists.lean#L17) | I 12.2 · `Bounded.EquationList.pad_injective` `Bounded.EquationList.input_length` `Bounded.EquationList.original_row` `Bounded.EquationList.inactive_row` `Bounded.EquationList.model_iff` `Bounded.quotient_rename` `Bounded.EquationList.quotient_iff` `Bounded.arbitrary_lists` |
| [BoundedCompiler](../Paper/Foundations/FiniteTestPatterns/BoundedCompiler.lean#L23) | I 12.2 · `Bounded.bounded_compiler` |
| [BoundedMachine](../Paper/Foundations/FiniteTestPatterns/BoundedMachine.lean#L22) | I 12.2 · `Bounded.bounded_machine` |
| [ChosenTrace](../Paper/Foundations/FiniteTestPatterns/ChosenTrace.lean#L18) | Via I 12.2 · `Template.selected_trace` |
| [PatternPrinter](../Paper/Foundations/FiniteTestPatterns/PatternPrinter.lean#L23) | I 12.2 · `Bounded.pattern_printer` |
| [BlockPrinter](../Paper/Foundations/FiniteTestPrinting/BlockPrinter.lean#L23) | I 12.2 · `Bounded.block_printer` |
| [ArraySearch](../Paper/Foundations/FiniteTestRational/ArraySearch.lean#L14) | Via I 12.1 · `FiniteTest.capped_search` `FiniteTest.unbounded_search` |
| [DenominatorScan](../Paper/Foundations/FiniteTestSteps/DenominatorScan.lean#L15) | I 12.1 · `FiniteTest.bounded_run`<br>Via I 12.1 · `FiniteTest.list_numbers` |
| [InputVerifier](../Paper/Foundations/FiniteTestSteps/InputVerifier.lean#L15) | I 12.1 · `FiniteTest.input_verifier` |
| [IntegerEnumeration](../Paper/Foundations/FiniteTestSteps/IntegerEnumeration.lean#L15) | Via I 12.1 · `FiniteTest.positive_equiv`<br>I 12.1 · `FiniteTest.integer_enumeration` `FiniteTest.enumerates_optimum` |
| [TemplateLimit](../Paper/Foundations/FiniteTestTemplates/TemplateLimit.lean#L20) | Via I 12.3 · `Template.layout_limit` `Template.at_limit` |
| [TemplateOrders](../Paper/Foundations/FiniteTestTemplates/TemplateOrders.lean#L18) | Via I 12.3 · `Template.template_orders` |
| [TemplatePrices](../Paper/Foundations/FiniteTestTemplates/TemplatePrices.lean#L17) | Via I 12.3 · `Template.read_cost` `Template.limit_cost` `Template.written_cost` |
| [TemplateReadout](../Paper/Foundations/FiniteTestTemplates/TemplateReadout.lean#L21) | Via I 12.3 · `Template.model_from_layout` `Template.template_scalar` |
| [AllowedWindow](../Paper/Foundations/FullWindow/AllowedWindow.lean#L22) | I 27.1 · `Saturation.Arena.trimmed_strategy` `Saturation.Arena.trimmed_window` `Saturation.Arena.trimmed_soft` |
| [WideGame](../Paper/Foundations/FullWindow/WideGame.lean#L20) | Via I 27.1 · `Saturation.Arena.full_window`<br>I 27.1 · `Saturation.Arena.reverse_full_window` |
| [ConstantIntervals](../Paper/Foundations/GameCoding/ConstantIntervals.lean#L15) | I 30.1 · `Effective.MIPHalting.constant_intervals` |
| [GameReduction](../Paper/Foundations/GameCoding/GameReduction.lean#L19) | I 27.1 · `Effective.PrintedGames.saturation` |
| [HaltingGraphs](../Paper/Foundations/GameCoding/HaltingGraphs.lean#L20) | Via I 29.1 · `Effective.PrintedGames.halting`<br>I 29.1 · `Effective.MIPHalting.separated` |
| [UniformSaturation](../Paper/Foundations/GameCoding/UniformSaturation.lean#L16) | I 27.1 · `Effective.MNYCompression.labelled_unattained` `Effective.MNYCompression.labelled`<br>I 14.2 · `Effective.MNYCompression.saturation` |
| [FullComparison](../Paper/Foundations/GroupGraphs/FullComparison.lean#L16) | I 24.4 · `RootTable.three_values_on` `RootTable.three_values` |
| [HalfGraph](../Paper/Foundations/GroupGraphs/HalfGraph.lean#L16) | Via I 24.4 · `RootTable.common_orders`<br>I 24.4 · `RootTable.half_graph` |
| [JoinGraph](../Paper/Foundations/GroupGraphs/JoinGraph.lean#L16) | I 25.2 · `RootTable.complete_unit_join` `RootTable.unit_graph` |
| [JoinSize](../Paper/Foundations/GroupGraphs/JoinSize.lean#L16) | Via P497 · `RootTable.quota_lower`<br>P154 · `RootTable.connected_join` `RootTable.size_of_join` |
| [MainGraph](../Paper/Foundations/GroupGraphs/MainGraph.lean#L19) | Via P091 · `RootTable.full_window`<br>Via I 24.4 · `RootTable.soft_value` `RootTable.main_graph` |
| [RationalOrders](../Paper/Foundations/GroupGraphs/RationalOrders.lean#L17) | I 24.4 · `RootTable.rational_orders`<br>Via II 23.1 · `RootTable.main_windows` |
| [SpecifiedUnit](../Paper/Foundations/GroupGraphs/SpecifiedUnit.lean#L12) | I 25.1 · `RootTable.unit_graph_on` |
| [UnitExample](../Paper/Foundations/GroupGraphs/UnitExample.lean#L15) | I 25.2 · `RootTable.unit_example` |
| [WeightedGraph](../Paper/Foundations/GroupGraphs/WeightedGraph.lean#L16) | Via I 25.1 · `RootTable.cap_here`<br>I 25.1 · `RootTable.weighted_graph` |
| [FirstPrice](../Paper/Foundations/GroupProgram/FirstPrice.lean#L15) | Via I 20.1 · `RootTable.first_floor` `RootTable.first_price`<br>I 20.1 · `RootTable.first_best` |
| [RankCharges](../Paper/Foundations/GroupProgram/RankCharges.lean#L16) | I 20.1 · `RootTable.sharp_charge`<br>Via I 20.1 · `RootTable.drop_floor`<br>I 20.1 · `RootTable.two_charges`<br>Via I 20.1 · `RootTable.coarse_numeric`<br>I 20.1 · `RootTable.coarse_floor` |
| [RowCompilation](../Paper/Foundations/GroupProgram/RowCompilation.lean#L16) | Via I 21.1 · `RootTable.power_row` `RootTable.occurrence_rows`<br>I 21.1 · `RootTable.main_rows` |
| [SmallResiduals](../Paper/Foundations/GroupProgram/SmallResiduals.lean#L15) | I 25.1 · `RootTable.small_residuals` |
| [UnitPrice](../Paper/Foundations/GroupProgram/UnitPrice.lean#L15) | I 25.1 · `RootTable.unit_lower` `RootTable.unit_price` |
| [ChosenPrime](../Paper/Foundations/Groups/ChosenPrime.lean#L10) | Via I 19.3 · `Forms.residue_cast` `Forms.lucas_residue`<br>I 19.3 · `Forms.characteristic_prime`<br>Via I 19.2 · `Forms.characteristic_bound`<br>P120 · `Forms.word_size_bound` |
| [FiniteImage](../Paper/Foundations/Groups/FiniteImage.lean#L13) | Via I 16.1 · `RootTable.left_roots` `RootTable.word_of_hom`<br>Via P098 · `RootTable.finite_image` `RootTable.large_finite_image` |
| [HalfAssignment](../Paper/Foundations/Groups/HalfAssignment.lean#L13) | Via P098 · `RootTable.halfAction_unitary` `RootTable.mass_zero_mul` `RootTable.mass_withTrivial`<br>P098 · `RootTable.phase_withTrivial` `RootTable.negative_phase` `RootTable.half_minimum` |
| [RootGenerators](../Paper/Foundations/Groups/RootGenerators.lean#L15) | Via I 19.3 · `RootTable.written_one` `RootTable.written_letter` `RootTable.written.mul` `RootTable.written.pow` `RootTable.sum_from_entries` `RootTable.root_from_basis` `RootTable.written_left` `RootTable.written_right` `RootTable.written_centre`<br>I 19.3 · `RootTable.forty_generators`<br>Via I 18.2 · `RootTable.both_roots_generate`<br>I 18.2 · `RootTable.central_pair` |
| [RootWord](../Paper/Foundations/Groups/RootWord.lean#L14) | P094 · `RootTable.comm_length` `RootTable.internal_length` `RootTable.pair_length`<br>I 16.1 · `RootTable.main_length`<br>Via I 20.1 · `RootTable.signed_occurs` `RootTable.main_alphabet`<br>I 20.1 · `RootTable.unit_loss` `RootTable.first_loss`<br>Via I 20.1 · `RootTable.constant_word` `RootTable.constant_cost`<br>I 20.1 · `RootTable.exact_minimum` |
| [SectorImage](../Paper/Foundations/Groups/SectorImage.lean#L13) | Via P098 · `RootTable.central_sector`<br>Via I 16.1 · `RootTable.word_val` `RootTable.hom_cost`<br>Via P098 · `RootTable.exact_phase` |
| [TableCharge](../Paper/Foundations/Groups/TableCharge.lean#L23) | Via I 20.1 · `Forms.occurs_inverse` `Forms.Alphabet.inverse`<br>P119 · `Forms.word_inverse`<br>I 20.1 · `Forms.CentralPair.weighted_loss` `Forms.CentralPair.original_loss` |
| [TableWord](../Paper/Foundations/Groups/TableWord.lean#L26) | Via I 19.3 · `Forms.CentralPair.three_table_word`<br>I 19.3 · `Forms.CentralPair.direct_expansion` `Forms.CentralPair.uniform_expansion` |
| [VanishingAssignment](../Paper/Foundations/Groups/VanishingAssignment.lean#L12) | P097 · `RootTable.scalar_residual`<br>Via P097 · `RootTable.image_assignment`<br>P097 · `RootTable.vanishing_assignment` |
| [ConverseInputs](../Paper/Foundations/HomInput/ConverseInputs.lean#L17) | Via I 5.1 · `HomInput.list_of_domain`<br>I 5.1 · `HomInput.odd_equivalent` `HomInput.cycle_equivalent` |
| [NamedHardness](../Paper/Foundations/HomInput/NamedHardness.lean#L19) | I 5.1 · `HomInput.odd_input` `HomInput.cycle_input` |
| [StandardAttainment](../Paper/Foundations/HomInput/StandardAttainment.lean#L17) | I 5.1 · `HomInput.standard_attained` |
| [FiniteBudget](../Paper/Foundations/ImageOrder/FiniteBudget.lean#L14) | I 25.2 · `RootTable.measured_rows` |
| [GeneratedClock](../Paper/Foundations/ImageOrder/GeneratedClock.lean#L13) | Via I 16.1 · `RootTable.restrict_clocks`<br>I 16.1 · `RootTable.generated_clock` |
| [OrbitPhase](../Paper/Foundations/ImageOrder/OrbitPhase.lean#L13) | I 16.1 · `RootTable.RegularOrder.capacity` `RootTable.measured_phase` |
| [WindowProgram](../Paper/Foundations/ImageOrder/WindowProgram.lean#L15) | Via I 25.2 · `RootTable.regular_residuals` |
| [WitnessRate](../Paper/Foundations/ImageOrder/WitnessRate.lean#L14) | I 25.2 · `RootTable.measured_graph` |
| [FiniteJoin](../Paper/Foundations/Joins/FiniteJoin.lean#L16) | I 14.1 · `Corners.join_rank_window` |
| [RepairCosts](../Paper/Foundations/LocalEnergy/RepairCosts.lean#L14) | I 19.2 · `RootTable.repair_options` `RootTable.chosen_repair_energy` |
| [OriginalLimits](../Paper/Foundations/LongProgram/OriginalLimits.lean#L15) | P122 · `RootTable.original_best_zero` `RootTable.original_limits`<br>I 20.1 · `RootTable.both_original_limits` |
| [OriginalPrices](../Paper/Foundations/LongProgram/OriginalPrices.lean#L18) | I 20.1 · `RootTable.original_prices` `RootTable.original_floor` `RootTable.original_small` |
| [QuotientPrinter](../Paper/Foundations/LoopQuotient/QuotientPrinter.lean#L16) | I 12.2 · `Bounded.quotient_printer` |
| [SquareClock](../Paper/Foundations/MagicSquare/SquareClock.lean#L17) | Via I 3.1 · `Magic.square_bits`<br>I 3.1 · `Magic.four_dimensions` `Magic.square_clock` |
| [SquareValues](../Paper/Foundations/MagicSquare/SquareValues.lean#L15) | Via I 3.1 · `Magic.vertex_count`<br>I 3.1 · `Magic.magic_square` |
| [CyclicOptimum](../Paper/Foundations/OrbitResidual/CyclicOptimum.lean#L15) | I 14.2 · `CyclicCost.minimum_reading` |
| [CommonMultiple](../Paper/Foundations/OrderComparisons/CommonMultiple.lean#L14) | I 9.1 · `OrderAudit.common_lcm` |
| [DenominatorBoundary](../Paper/Foundations/OrderComparisons/DenominatorBoundary.lean#L14) | I 9.1 · `OrderAudit.boundary_identity` |
| [JoinEquality](../Paper/Foundations/OrderComparisons/JoinEquality.lean#L14) | I 25.2 · `OrderAudit.join_equality` |
| [Commuting](../Paper/Foundations/Packing/Commuting.lean#L15) | P006 · `commuting_upper`<br>Via P006 · `Fits.zero_trace`<br>Via I 27.1 · `scalar_independent`<br>P006 · `commuting_exact`<br>Via I 4.1 · `commuting_maximum`<br>I 4.1 · `commuting_beta` |
| [GameTrace](../Paper/Foundations/Packing/GameTrace.lean#L15) | P021 · `trace_cross` `trace_nonneg_cross`<br>Via III 12.3 · `norm_trace_bound`<br>Via I 10.2 · `Fits.trace_window`<br>Via P466 · `traceError_nonneg`<br>Via I 4.1 · `traceError_le`<br>Via I 3.1 · `rewardedScores_nonempty` `rewardedScores_bdd`<br>Via P056 · `traceSpectrum_nonempty` `traceSpectrum_bdd` |
| [JoinBounds](../Paper/Foundations/Packing/JoinBounds.lean#L17) | Via P516 · `join_rank`<br>Via II 23.1 · `padded_left`<br>Via P516 · `padded_right`<br>Via I 14.1 · `join_lower`<br>P155 · `join_tradeoff`<br>Via P201 · `join_cap`<br>P155 · `join_constant` |
| [JoinSoft](../Paper/Foundations/Packing/JoinSoft.lean#L18) | P084 · `separate_join`<br>Via I 14.1 · `join_radii`<br>I 14.1 · `join_window_bound` `soft_join` |
| [JoinStrict](../Paper/Foundations/Packing/JoinStrict.lean#L14) | Via I 14.1 · `exact_split`<br>P085 · `join_split_bound`<br>I 14.1 · `strict_join` |
| [JoinUnit](../Paper/Foundations/Packing/JoinUnit.lean#L13) | P048 · `Reaches.enlarge_rational`<br>Via P155 · `join_window`<br>P155 · `join_full`<br>I 25.2 · `unit_join` |
| [JointAtoms](../Paper/Foundations/Packing/JointAtoms.lean#L17) | Via P006 · `IsProjection.product` `contribution_add` `contribution_atom` `contribution_split` |
| [OddCycle](../Paper/Foundations/Packing/OddCycle.lean#L15) | P017 · `Cycle.independent_fits`<br>Via P019 · `Cycle.independent_bound`<br>Via I 3.1 · `Cycle.first_plateau`<br>Via P019 · `Cycle.double_bound`<br>P019 · `Cycle.cycle_upper` `Cycle.cycle_lower`<br>I 3.1 · `Cycle.odd_cycle`<br>Via I 3.1 · `Cycle.plateau`<br>I 3.1 · `Cycle.endpoints`<br>P017 · `Cycle.pentagon` |
| [ConstantWindow](../Paper/Foundations/Padded/ConstantWindow.lean#L17) | I 30.1 · `Saturation.Constant.window` `Saturation.Constant.endpoints` |
| [FourCopies](../Paper/Foundations/Padded/FourCopies.lean#L19) | Via I 30.1 · `Saturation.Constant.soft_yes`<br>I 29.1 · `Saturation.Constant.four` `Saturation.Constant.four_envelope` |
| [PaddedCap](../Paper/Foundations/Padded/PaddedCap.lean#L19) | P201 · `Saturation.padding_fraction` `Saturation.Constant.base_fraction`<br>Via P201 · `Saturation.Constant.octuple`<br>P201 · `Saturation.Constant.base_cap` `Saturation.Constant.padded_cap` |
| [PaddedHit](../Paper/Foundations/Padded/PaddedHit.lean#L17) | P201 · `Saturation.Constant.base_hit`<br>Via I 30.2 · `Saturation.Constant.base_hit_no`<br>I 30.2 · `Saturation.Constant.extend_hit` |
| [PaddedSignal](../Paper/Foundations/Padded/PaddedSignal.lean#L16) | I 30.2 · `Saturation.Constant.remove_near` `Saturation.Constant.base_signal` `Saturation.Constant.padded_signal` |
| [EntryCost](../Paper/Foundations/PreciseOrders/EntryCost.lean#L16) | I 9.1 · `OrderAudit.exact_denominator` `OrderAudit.least_integral_product`<br>I 10.2 · `OrderAudit.least_vertex_cost` |
| [FixedOrdering](../Paper/Foundations/PreciseOrders/FixedOrdering.lean#L15) | I 8.2 · `OrderAudit.rational_fixed_tendsto` `OrderAudit.both_orders` |
| [WitnessDivergence](../Paper/Foundations/PreciseOrders/WitnessDivergence.lean#L14) | I 6.2 · `OrderAudit.escape_iff_divergence` |
| [PriceToGap](../Paper/Foundations/PrimePacking/PriceToGap.lean#L19) | P091 · `RootTable.unit_program_join` |
| [PrimePacking](../Paper/Foundations/PrimePacking/PrimePacking.lean#L18) | I 25.2 · `RootTable.arbitrary_prime_program` |
| [ProgramPacking](../Paper/Foundations/PrimePacking/ProgramPacking.lean#L20) | P091 · `RootTable.unit_program_packing` |
| [CharacteristicNumerics](../Paper/Foundations/PrimeProgram/CharacteristicNumerics.lean#L14) | I 20.1 · `RootTable.characteristic_values` |
| [PrimeClock](../Paper/Foundations/PrimeProgram/PrimeClock.lean#L18) | I 25.1 · `RootTable.prime_clock`<br>Via I 25.2 · `RootTable.prime_small` |
| [PrimeLoss](../Paper/Foundations/PrimeProgram/PrimeLoss.lean#L15) | Via I 20.1 · `RootTable.prime_letters` `RootTable.prime_phase_val`<br>I 20.1 · `RootTable.prime_loss`<br>I 25.1 · `RootTable.prime_exact_price` |
| [CoordinateRows](../Paper/Foundations/PrintedCorrection/CoordinateRows.lean#L18) | Via I 28.1 · `PrintedCorrection.coordinate_rows` `PrintedCorrection.spare_line` `PrintedCorrection.spare_orthogonal` `PrintedCorrection.active_rank` |
| [CorrectionRows](../Paper/Foundations/PrintedCorrection/CorrectionRows.lean#L18) | Via I 28.1 · `PrintedCorrection.put_active` `PrintedCorrection.put_rows` `PrintedCorrection.put_fits` `PrintedCorrection.put_full` |
| [CorrectionUpper](../Paper/Foundations/PrintedCorrection/CorrectionUpper.lean#L15) | Via I 28.1 · `PrintedCorrection.envelope_bound` `PrintedCorrection.soft_bound` |
| [CorrectionWitness](../Paper/Foundations/PrintedCorrection/CorrectionWitness.lean#L13) | Via I 28.1 · `PrintedCorrection.full_count`<br>I 28.1 · `PrintedCorrection.order_witness` |
| [FrameRepair](../Paper/Foundations/PrintedCorrection/FrameRepair.lean#L19) | Via I 28.1 · `PrintedCorrection.close_edge` `PrintedCorrection.related_rows` `PrintedCorrection.arm_bound` |
| [PrintedValues](../Paper/Foundations/PrintedCorrection/PrintedValues.lean#L14) | Via I 28.1 · `PrintedCorrection.endpoints`<br>I 28.1 · `PrintedCorrection.rational_correction` |
| [WidthEstimate](../Paper/Foundations/PrintedCorrection/WidthEstimate.lean#L14) | Via I 28.1 · `PrintedCorrection.open_interval`<br>I 28.1 · `PrintedCorrection.positive_bound` |
| [ChosenForms](../Paper/Foundations/Quantifiers/ChosenForms.lean#L17) | Via I 19.1 · `Forms.metricLoss_bounded`<br>I 19.2 · `Forms.metricLoss_near`<br>I 19.1 · `Forms.near_totalLoss_of_metricLoss`<br>I 19.2 · `Forms.CentralPair.chosen_forms` |
| [PointCosts](../Paper/Foundations/Quantifiers/PointCosts.lean#L15) | Via I 11.1 · `rational_positive_cost` `gaussian_positive_cost`<br>I 11.1 · `point_costs` |
| [ResourceLaw](../Paper/Foundations/Quantifiers/ResourceLaw.lean#L16) | I 11.1 · `uniform_below_middle` `two_intervals` |
| [TargetInterval](../Paper/Foundations/Quantifiers/TargetInterval.lean#L17) | I 11.1 · `escape_endpoints` `escape_scores` `escape_width` `distinct_escape_scores` `upper_endpoint_not_escaping` |
| [FourRoots](../Paper/Foundations/Quartic/FourRoots.lean#L11) | I 16.1 · `RankCost.four_roots` |
| [RationalPrices](../Paper/Foundations/Quartic/RationalPrices.lean#L14) | Via I 24.4 · `RootTable.expense_identity` `RootTable.assigned_identity` `RootTable.any_upper`<br>I 24.4 · `RootTable.rational_price` |
| [MetricSubspace](../Paper/Foundations/RankObstruction/MetricSubspace.lean#L17) | I 17.1 · `Forms.cutoff_pair`<br>I 19.3 · `Forms.metric_pullback` |
| [AxisPauli](../Paper/Foundations/Reader/AxisPauli.lean#L16) | P128 · `Reader.Bases.flip_relations` `Reader.Bases.output` `Reader.realize` |
| [AxisShift](../Paper/Foundations/Reader/AxisShift.lean#L16) | Via P128 · `Reader.Bases.cross` `Reader.Bases.first` `Reader.Bases.second` `Reader.Bases.act` `Reader.Bases.shift_left` `Reader.Bases.shift_right` `Reader.Bases.shift_squared` `Reader.Bases.shift_symmetry` |
| [BinarySpectral](../Paper/Foundations/Reader/BinarySpectral.lean#L16) | Via P128 · `Reader.Resolution.symmetry` `Reader.Symmetry.product`<br>Via P250 · `Reader.Symmetry.flipped`<br>Via P128 · `Reader.Symmetry.spectral_left`<br>Via P254 · `Reader.Symmetry.spectral_right`<br>Via P250 · `Reader.Symmetry.spectral_proj` `Reader.Symmetry.disjoint` `Reader.spectral_total`<br>Via P128 · `Reader.spectral_difference` |
| [FieldExtension](../Paper/Foundations/Reader/FieldExtension.lean#L15) | Via I 21.2 · `Reader.realize_field`<br>I 21.2 · `Reader.reader_extend_field` |
| [GridRelations](../Paper/Foundations/Reader/GridRelations.lean#L16) | Via P128 · `Reader.middle_exchange` `Reader.double_exchange` `Reader.from_symmetries` |
| [JointEvents](../Paper/Foundations/Reader/JointEvents.lean#L15) | Via P250 · `Reader.spectral_commute`<br>Via P254 · `Reader.first_event`<br>Via P128 · `Reader.second_event`<br>Via P254 · `Reader.joint_first`<br>Via P128 · `Reader.joint_second`<br>Via P250 · `Reader.disjoint_spectral`<br>Via P254 · `Reader.joint_resolution`<br>Via P128 · `Reader.joint_of_answers` |
| [NativeRowList](../Paper/Foundations/Reader/NativeRowList.lean#L13) | I 21.1 · `Compiler.signed_expression` `Compiler.Row.expression` `Compiler.graph_of_rows` |
| [QuadraticReduction](../Paper/Foundations/Reader/QuadraticReduction.lean#L17) | I 21.1 · `Compiler.QuadraticInput.atom_is_unitary` `Compiler.QuadraticInput.extend_feasible` `Compiler.QuadraticInput.final_sum` `Compiler.QuadraticInput.product_error` `Compiler.QuadraticInput.extended_values` `Compiler.QuadraticInput.extended_charge` `Compiler.QuadraticInput.rank_restriction` `Compiler.QuadraticInput.fixed_graph` |
| [ReaderTables](../Paper/Foundations/Reader/ReaderTables.lean#L15) | Via I 21.2 · `Reader.extends_full` `Reader.extends_fits`<br>I 21.2 · `Reader.reader_read` `Reader.reader_extend` `Reader.reader_size` |
| [SeparateCliques](../Paper/Foundations/Reader/SeparateCliques.lean#L11) | I 21.2 · `Reader.cliques_alone` |
| [SharedCorner](../Paper/Foundations/Reader/SharedCorner.lean#L17) | Via I 21.2 · `Reader.read_full`<br>Via P254 · `Reader.Complete.at_prompt`<br>Via I 21.2 · `Reader.Complete.contact` `Reader.spares` `Reader.fill_right` `Reader.in_corner` `Reader.extended_clique` |
| [OrdinaryDecision](../Paper/Foundations/RealInput/OrdinaryDecision.lean#L13) | I 12.1 · `RealInput.real_decision` |
| [RealOrder](../Paper/Foundations/RealInput/RealOrder.lean#L14) | I 12.1 · `RealInput.finite_order` |
| [InterpreterInvariance](../Paper/Foundations/RefineClock/InterpreterInvariance.lean#L14) | I 30.2 · `Effective.busy_family_interpreters` |
| [ArithmeticLevels](../Paper/Foundations/RefineCuts/ArithmeticLevels.lean#L18) | I 13.1 · `Effective.rational_lower`<br>Via I 13.1 · `Effective.arithmetic_jump`<br>I 13.1 · `Effective.arithmetic_levels` |
| [CompiledSentences](../Paper/Foundations/RefineCuts/CompiledSentences.lean#L13) | I 27.1 · `Effective.MNYCompression.checkers` |
| [IndexedSaturation](../Paper/Foundations/RefineCuts/IndexedSaturation.lean#L15) | Via I 27.1 · `Effective.totality_level`<br>I 27.1 · `Effective.totality_specialization`<br>P175 · `Effective.totality_sentence`<br>I 27.1 · `Effective.MNYCompression.programs` |
| [RationalWitnesses](../Paper/Foundations/RefineCuts/RationalWitnesses.lean#L13) | I 13.1 · `Effective.Graph.arithmetic_ge` `Effective.Graph.arithmetic_le` |
| [PrescribedClipping](../Paper/Foundations/RefineOffset/PrescribedClipping.lean#L11) | I 29.2 · `Effective.UnitGraph.prescribed_clip` |
| [UniformCorrection](../Paper/Foundations/RefineOffset/UniformCorrection.lean#L11) | I 28.1 · `Effective.reader_endpoints` `Effective.uniform_correction` |
| [UniformOffsets](../Paper/Foundations/RefineOffset/UniformOffsets.lean#L12) | I 29.2 · `Effective.uniform_offsets` |
| [ClippingClass](../Paper/Foundations/RefineZone/ClippingClass.lean#L11) | I 29.2 · `Effective.clipping_class` |
| [PlateauComparisons](../Paper/Foundations/RefineZone/PlateauComparisons.lean#L10) | Via I 29.2 · `Effective.UnitGraph.upper_class` `Effective.UnitGraph.lower_class` `Effective.UnitGraph.equal_class` |
| [PlateauEquivalence](../Paper/Foundations/RefineZone/PlateauEquivalence.lean#L12) | I 29.2 · `Effective.positive_equivalences_direct` `Effective.zero_equivalences_direct` |
| [PlateauIndex](../Paper/Foundations/RefineZone/PlateauIndex.lean#L10) | I 29.2 · `Effective.UnitGraph.index_run` `Effective.UnitGraph.valid_input`<br>Via I 29.2 · `Effective.UnitGraph.class_reduction` |
| [Budget](../Paper/Foundations/Resources/Budget.lean#L15) | Via P464 · `Clears.gaussian`<br>Via III 11.1 · `Fits.clearing_denominator`<br>P464 · `Clears.lower`<br>Via III 11.1 · `budgetScores_bdd`<br>Via P050 · `budget_nonneg`<br>Via III 11.1 · `Fits.le_budget` `budget_le` `budget_mono`<br>P050 · `budget_exact`<br>Via I 9.4 · `close_budget_window` `release_dimension` `release_denominator`<br>Via III 11.1 · `unlimited_budget`<br>Via I 9.4 · `budget_without_denominator` |
| [DenominatorCost](../Paper/Foundations/Resources/DenominatorCost.lean#L14) | I 10.2 · `denominator_cost` |
| [Experiment](../Paper/Foundations/Resources/Experiment.lean#L11) | Via I 8.3 · `rational_after_doubling`<br>I 8.2 · `rational_fixed_limit` `rational_iterated_limit`<br>I 8.3 · `rational_middle` `rational_soft_iff`<br>Via I 11.1 · `bounded_below_middle`<br>I 11.1 · `arithmetic_interval` `limit_interval`<br>P047 · `complex_budget_real` |
| [FamilyEscape](../Paper/Foundations/Resources/FamilyEscape.lean#L14) | Via I 6.2 · `Family.uniform_witness`<br>I 6.2 · `Family.escape_interval` `Family.escape_diameter` `Family.two_targets` `Family.uniform_iff` |
| [FamilyUniform](../Paper/Foundations/Resources/FamilyUniform.lean#L12) | Via I 6.1 · `Family.gain_bdd` `Family.finite_cap_control` `Family.gain_lower`<br>I 6.1 · `Family.gain_limit` `Family.uniform_comparison` |
| [Interior](../Paper/Foundations/Resources/Interior.lean#L15) | Via I 11.3 · `optimum_nonnegative`<br>P064 · `strict_vertex`<br>I 11.3 · `mixed_supremum` `mixed_limit`<br>Via I 11.3 · `interior_value`<br>I 11.3 · `two_readings` |
| [Limits](../Paper/Foundations/Resources/Limits.lean#L12) | I 8.2 · `envelope_tendsto`<br>Via I 9.4 · `rational_cap_tendsto` `middle_budget_limit` `soft_budget_limit`<br>I 9.4 · `six_limits` |
| [Queries](../Paper/Foundations/Resources/Queries.lean#L13) | Via I 13.1 · `dyadic_pos` `dyadic_small`<br>Via III 18.3 · `optimum_le_envelope`<br>Via I 13.1 · `envelope_gt_iff`<br>I 13.1 · `envelope_ge_dyadic` `soft_ge_dyadic` `limit_gap_dyadic`<br>Via I 13.1 · `arithmetic_gap_dyadic` |
| [Stability](../Paper/Foundations/Resources/Stability.lean#L20) | P045 · `optimum_tendsto`<br>Via III 18.3 · `capped_le` `optimum_le_capped`<br>Via III 17.2 · `capped_le_envelope`<br>Via III 11.1 · `capped_tendsto`<br>Via III 17.2 · `bounded_window`<br>Via I 11.2 · `uniform_window` `windowGain_le` `le_windowGain` `fixed_gain_le` `cap_gain_le_fixed` `gap_le_cap_gain`<br>I 11.2 · `uniform_stability` `stable_iff` |
| [TrimCases](../Paper/Foundations/Retained/TrimCases.lean#L16) | Via I 27.1 · `Saturation.Arena.trimmed_partition`<br>I 27.1 · `Saturation.Arena.trimmed_saturation`<br>P178 · `Saturation.Arena.trimmed_unattained` |
| [TrimWindow](../Paper/Foundations/Retained/TrimWindow.lean#L18) | I 29.1 · `Saturation.Arena.vertex_comparison` `Saturation.Arena.trimmed_small` `Saturation.Arena.trimmed_constant` |
| [BareConstant](../Paper/Foundations/RetainedCode/BareConstant.lean#L21) | I 30.1 · `Effective.separate.dimensions` `Effective.PrintedGames.separated_listed` `Effective.MIPHalting.listed_gap_inputs`<br>I 29.1 · `Effective.MIPHalting.listed_inputs`<br>I 30.1 · `Effective.Games.retained_interval` |
| [BareFamily](../Paper/Foundations/RetainedCode/BareFamily.lean#L21) | I 30.2 · `Effective.MIPHalting.retained_with_gap` `Effective.MIPHalting.retained_family` |
| [PrintedSaturation](../Paper/Foundations/RetainedCode/PrintedSaturation.lean#L21) | I 27.1 · `Effective.Graph.fallback_scores` `Effective.PrintedGames.retained` `Effective.MNYCompression.retained_checkers` |
| [RationalUpperCut](../Paper/Foundations/RetainedCode/RationalUpperCut.lean#L14) | I 28.2 · `Effective.Run.upper_problem` `Effective.UnitGraph.upper_problem` |
| [CappedQuery](../Paper/Foundations/Safe/CappedQuery.lean#L20) | Via P079 · `Effective.envelope_le_test`<br>P079 · `Effective.cap_test` `Effective.cap_exists` |
| [DecisionQueries](../Paper/Foundations/Safe/DecisionQueries.lean#L16) | Via I 13.1 · `Effective.threshold_equal`<br>II 32.4 · `Effective.soft_jump_levels` |
| [JumpReadout](../Paper/Foundations/Safe/JumpReadout.lean#L16) | II 32.3 · `Effective.measures_jump`<br>Via II 32.3 · `Effective.strict_iff_jump` `Effective.Measures.soft_jump` |
| [LowReduction](../Paper/Foundations/Safe/LowReduction.lean#L14) | Via II 32.4 · `Effective.UnitGraph.low_graph`<br>II 32.4 · `Effective.UnitGraph.upper_cut_tests` `Effective.low_equality` `Effective.low_perfect` |
| [MeasureEnvelope](../Paper/Foundations/Safe/MeasureEnvelope.lean#L18) | Via P197 · `Effective.measure_envelope`<br>P197 · `Effective.measure_strict`<br>Via I 29.3 · `Effective.measure_dyadic` |
| [MultipleCopy](../Paper/Foundations/Safe/MultipleCopy.lean#L13) | Via I 29.3 · `Effective.UnitGraph.amplified` `Effective.division_error` |
| [OracleCriteria](../Paper/Foundations/Safe/OracleCriteria.lean#L17) | Via II 32.4 · `Effective.soft_co_low` `Effective.soft_co_perfect` `Effective.soft_co_equality` |
| [OrderSolver](../Paper/Foundations/Safe/OrderSolver.lean#L19) | Via I 29.1 · `Effective.Separated.four_order` `Effective.Separated.four_test` |
| [SafeEquivalence](../Paper/Foundations/Safe/SafeEquivalence.lean#L17) | Via I 29.3 · `Effective.safe_equivalence` |
| [SafetyReadout](../Paper/Foundations/Safe/SafetyReadout.lean#L16) | Via I 29.3 · `Effective.unit_read`<br>I 29.3 · `Effective.Safe.measure` |
| [SuppliedWindow](../Paper/Foundations/Safe/SuppliedWindow.lean#L18) | Via I 29.1 · `Effective.SuppliesCaps.unit` `Effective.UnitCaps.soft`<br>I 29.1 · `Effective.Separated.soft_solver`<br>Via I 29.1 · `Effective.supplied_window` |
| [UniformBounds](../Paper/Foundations/Safe/UniformBounds.lean#L17) | Via I 29.3 · `Effective.Graph.shrinks` `Effective.Graph.smaller` `Effective.all_graphs_shrink` |
| [UniformWindow](../Paper/Foundations/Safe/UniformWindow.lean#L16) | I 29.3 · `Effective.uniform_window`<br>Via I 29.3 · `Effective.Measures.safe` |
| [WindowFinal](../Paper/Foundations/Safe/WindowFinal.lean#L19) | I 29.1 · `Effective.supplied_window_degree`<br>I 29.3 · `Effective.safe_window` |
| [WindowLower](../Paper/Foundations/Safe/WindowLower.lean#L16) | P078 · `Effective.window_lower`<br>Via P080 · `Effective.lower_at`<br>P080 · `Effective.strict_lower` |
| [WindowSelection](../Paper/Foundations/Safe/WindowSelection.lean#L17) | I 29.1 · `Effective.cap_selection`<br>P079 · `Effective.supplied_upper` |
| [PositiveShift](../Paper/Foundations/SafeZone/PositiveShift.lean#L14) | Via I 29.2 · `Effective.clip_upper` `Effective.clip_lower` `Effective.UnitGraph.shifted_tests` |
| [PromiseDegree](../Paper/Foundations/SafeZone/PromiseDegree.lean#L18) | Via I 29.3 · `Effective.Measures.gap_solver`<br>I 29.3 · `Effective.promise_evaluation` |
| [PromiseEvaluation](../Paper/Foundations/SafeZone/PromiseEvaluation.lean#L14) | I 29.3 · `Effective.GapSolver.measure` |
| [PromiseLower](../Paper/Foundations/SafeZone/PromiseLower.lean#L13) | I 29.3 · `Effective.upper_promise` |
| [PromiseUpper](../Paper/Foundations/SafeZone/PromiseUpper.lean#L14) | Via I 29.3 · `Effective.large_multiplier`<br>I 29.3 · `Effective.lower_promise` |
| [SignedComparison](../Paper/Foundations/SafeZone/SignedComparison.lean#L14) | P196 · `Effective.signed_witness`<br>I 29.2 · `Effective.signed_signals` |
| [UniformBySize](../Paper/Foundations/SafeZone/UniformBySize.lean#L15) | I 29.1 · `Effective.SuppliesCaps.by_size` |
| [ZoneReadout](../Paper/Foundations/SafeZone/ZoneReadout.lean#L17) | I 29.2 · `Effective.UnitGraph.zone_structure` `Effective.UnitGraph.zone_order_one` |
| [FormalSaturation](../Paper/Foundations/Saturation/FormalSaturation.lean#L20) | I 27.1 · `Saturation.Arena.saturation`<br>Library · `Saturation.Arena.saturated_sentence` |
| [HaltingAlternative](../Paper/Foundations/Saturation/HaltingAlternative.lean#L22) | Via I 29.1 · `Saturation.Arena.constant`<br>Via I 28.3 · `Saturation.Arena.halting_signal` |
| [Nonattainment](../Paper/Foundations/Saturation/Nonattainment.lean#L25) | I 27.1 · `Saturation.Arena.attains_iff` `Saturation.Arena.no_attainment` |
| [ReverseGame](../Paper/Foundations/Saturation/ReverseGame.lean#L24) | I 27.1 · `Saturation.Arena.reverse_game`<br>I 29.1 · `Saturation.Arena.reverse_window` |
| [ScaleOrder](../Paper/Foundations/Scales/ScaleOrder.lean#L13) | I 24.3 · `Factor.scale_order` |
| [DataLimits](../Paper/Foundations/ScoreRecovery/DataLimits.lean#L16) | P165 · `Compiler.rank_window`<br>I 21.1 · `Compiler.near_saturation` |
| [ResidualQuota](../Paper/Foundations/ScoreRecovery/ResidualQuota.lean#L16) | I 21.1 · `Compiler.positive_remainder`<br>Via P141 · `Compiler.missing_payment` `Compiler.missing_trial` |
| [SameSequence](../Paper/Foundations/ScoreRecovery/SameSequence.lean#L16) | I 12.2 · `FiniteTest.read_sequence` |
| [SaturatedMarks](../Paper/Foundations/ScoreRecovery/SaturatedMarks.lean#L16) | P141 · `Compiler.all_control_full`<br>I 21.1 · `Compiler.full_representatives` |
| [TakenRows](../Paper/Foundations/ScoreRecovery/TakenRows.lean#L17) | I 12.2 · `FiniteTest.source_count` `FiniteTest.lift_read` |
| [TrialCount](../Paper/Foundations/ScoreRecovery/TrialCount.lean#L19) | Via P141 · `Compiler.data_bound_raw`<br>Via I 21.1 · `Compiler.trial_charges` |
| [GraphPrice](../Paper/Foundations/SingleCharge/GraphPrice.lean#L14) | I 4.1 · `Pricing.graph_price` |
| [JoinAtRadius](../Paper/Foundations/SingleProjection/JoinAtRadius.lean#L14) | I 14.1 · `OrderAudit.split_at_window` |
| [RoundedSupport](../Paper/Foundations/SingleProjection/RoundedSupport.lean#L15) | I 14.1 · `OrderAudit.round_in_support` |
| [WindowAtRadius](../Paper/Foundations/SingleProjection/WindowAtRadius.lean#L13) | Via I 14.1 · `OrderAudit.weighted_corner`<br>I 14.1 · `OrderAudit.join_envelope_at` |
| [IrrationalCut](../Paper/Foundations/SpectralExample/IrrationalCut.lean#L13) | Via I 10.1 · `SpectralExample.selected` `SpectralExample.removed_line`<br>I 10.1 · `SpectralExample.rational_obstruction` |
| [EtrSingleFamily](../Paper/Foundations/TapeComposition/EtrSingleFamily.lean#L10) | I 12.3 · `EtrInput.single_rows` `EtrInput.single_hard_family` |
| [EtrSingleMachine](../Paper/Foundations/TapeComposition/EtrSingleMachine.lean#L11) | I 12.3 · `EtrInput.single_complete` `EtrInput.single_formula` `EtrInput.single_reduction` |
| [GroupAngle](../Paper/Foundations/Unitary/GroupAngle.lean#L18) | Via I 18.2 · `VectorAction.mean_norm`<br>I 18.2 · `VectorAction.group_angle` |
| [AlongCorners](../Paper/Foundations/VariableTrace/AlongCorners.lean#L16) | I 12.2 · `Along.trace_corner` `Along.corner_cover` `Along.in_corner` `Along.reference_corner` |
| [AlongCriterion](../Paper/Foundations/VariableTrace/AlongCriterion.lean#L14) | Via I 12.2 · `Along.negligible_zero` `Along.negligible.add` `Along.negligible.adjoint` `Along.negligible.left` `Along.negligible.right`<br>I 12.2 · `Along.ideal_iff` `Along.quotient_eq`<br>Via I 12.2 · `Along.quotient_zero`<br>I 12.2 · `Along.polynomial_zero` |
| [AlongEntries](../Paper/Foundations/VariableTrace/AlongEntries.lean#L15) | Via I 12.2 · `Along.entry_negligible`<br>I 12.2 · `Along.entry_equivalence` `Along.insert_class` `Along.insert_injective`<br>Via I 12.2 · `Along.insert_add` `Along.insert_smul` `Along.insert_star` `Along.insert_multiply`<br>I 12.2 · `Along.insert_off` |
| [AlongLimit](../Paper/Foundations/VariableTrace/AlongLimit.lean#L14) | Via I 12.2 · `Along.negligible.mean_limit` `Along.mean_converges`<br>I 12.2 · `Along.tau_limit`<br>Via I 12.2 · `Along.tau_add` `Along.tau_cyclic` `Along.tau_linear` `Along.tau_adjoint` |
| [AlongModel](../Paper/Foundations/VariableTrace/AlongModel.lean#L13) | Via I 12.2 · `Along.trace_polynomial`<br>I 12.2 · `Along.original_model` |
| [AlongReference](../Paper/Foundations/VariableTrace/AlongReference.lean#L16) | I 12.2 · `Along.compressed_polynomial` `Along.model_corner` `Along.calibrated_reference` |
| [AlongSequence](../Paper/Foundations/VariableTrace/AlongSequence.lean#L18) | I 12.2 · `FiniteTest.read_quotient` |
| [AlongState](../Paper/Foundations/VariableTrace/AlongState.lean#L14) | I 12.2 · `Along.square_limit`<br>Via I 12.2 · `Along.faithful` `Along.positive` `Along.tau_one` `Along.nonzero`<br>I 12.2 · `Along.trace_properties` |
| [CostExchange](../Paper/Foundations/WindowPrices/CostExchange.lean#L16) | I 11.2 · `Pricing.order_tendsto` `Pricing.fixed_price`<br>I 10.3 · `Pricing.least_price` `Pricing.signed_exchange` |
| [EdgeTransfer](../Paper/Foundations/WindowPrices/EdgeTransfer.lean#L15) | I 10.2 · `Pricing.total_trace` `Pricing.cube_repair` |
| [PenaltyLevel](../Paper/Foundations/WindowPrices/PenaltyLevel.lean#L14) | I 25.2 · `Pricing.one_charge_level` |
| [RationalOutput](../Paper/Foundations/WindowSearch/RationalOutput.lean#L14) | Via I 12.1 · `Effective.margin_certificate`<br>I 12.1 · `Effective.margin_output` |
| [StrictTargets](../Paper/Foundations/WindowSearch/StrictTargets.lean#L13) | I 13.1 · `Effective.attained_cut`<br>I 12.1 · `Effective.margin_order` |

</details>

<details>
<summary>Volume II · 1,028 theorems</summary>

| Source | Declarations and uses |
| --- | --- |
| [ChargedPanels](../Paper/Inverse/ActualControls/ChargedPanels.lean#L15) | Via II 17.3 · `Compiler.saturated_marks` `Compiler.select_sharp` |
| [FullWitness](../Paper/Inverse/ActualControls/FullWitness.lean#L15) | II 17.3 · `Compiler.full_witness` |
| [OptimalPanels](../Paper/Inverse/ActualControls/OptimalPanels.lean#L15) | II 17.3 · `Compiler.optimal_panels` |
| [StrictSupremum](../Paper/Inverse/ActualControls/StrictSupremum.lean#L15) | P286 · `Compiler.light_unattained`<br>II 17.2 · `Compiler.light_example` |
| [TightColumns](../Paper/Inverse/ActualControls/TightColumns.lean#L14) | II 15.2 · `Compiler.Row.scaled_vertex` |
| [PrintedGirth](../Paper/Inverse/AlgebraicInput/PrintedGirth.lean#L14) | II 9.1 · `Isolator.diagram_components` `Isolator.finite_maximum` |
| [PrintedSwitch](../Paper/Inverse/AlgebraicInput/PrintedSwitch.lean#L17) | II 9.1 · `Isolator.printed_dyadic` `Isolator.arithmetic_near` `Isolator.limiting_near` `Isolator.layer_near` |
| [RootDiagram](../Paper/Inverse/AlgebraicInput/RootDiagram.lean#L15) | II 9.1 · `Isolator.effective_joint` |
| [RootProgram](../Paper/Inverse/AlgebraicInput/RootProgram.lean#L15) | II 4.2 · `Isolator.printed_cost` `Isolator.printed_rate`<br>Via II 9.1 · `Isolator.price_spec`<br>II 4.2 · `Isolator.effective_shared` |
| [AllUnitOrders](../Paper/Inverse/AllOrders/AllUnitOrders.lean#L14) | II 24.3 · `Phase.all_unit_orders` |
| [CoprimeSizes](../Paper/Inverse/AllOrders/CoprimeSizes.lean#L18) | II 24.3 · `Phase.coprime_orders` |
| [AmplifiedLimits](../Paper/Inverse/AmplifiedCorners/AmplifiedLimits.lean#L14) | Via II 32.2 · `Tracial.Blocks.larger_orders` `Tracial.Blocks.mean_blocks`<br>II 32.2 · `Tracial.Blocks.trace_blocks` `Tracial.Blocks.same_blocks` |
| [BlockCorner](../Paper/Inverse/AmplifiedCorners/BlockCorner.lean#L15) | II 32.2 · `Payment.amplified_payment` |
| [BlockPacking](../Paper/Inverse/AmplifiedCorners/BlockPacking.lean#L15) | II 32.2 · `Payment.amplified_soft` |
| [QuotientImage](../Paper/Inverse/AmplifiedCorners/QuotientImage.lean#L13) | Via II 32.2 · `Tracial.Blocks.representatives` `Tracial.Blocks.entrywise_star`<br>II 32.2 · `Tracial.Blocks.image_map` |
| [ValuationObstruction](../Paper/Inverse/Ancestors/ValuationObstruction.lean#L15) | II 26.3 · `Clock.Curve.valuation_obstruction` |
| [Assembly](../Paper/Inverse/Assembly/Assembly.lean#L18) | Via II 10.2 · `Reaches.exists_minimum`<br>Via P391 · `Minimum.eq_cost`<br>Via II 2.2 · `Minimum.unique`<br>II 2.1 · `Readings.add`<br>II 2.2 · `assemble_readings`<br>Via II 2.2 · `assemble_full_iff`<br>II 2.2 · `assemble_cost` `assemble_log`<br>P211 · `dominant_component` |
| [AttainedTransfer](../Paper/Inverse/Assembly/AttainedTransfer.lean#L14) | II 2.3 · `windowTransfer_iff_optima` `Minimum.maximizing_order` `three_parameter_maximum` |
| [FullDensity](../Paper/Inverse/Assembly/FullDensity.lean#L15) | Via II 11.1 · `tail_count`<br>II 11.1 · `tail_density` `residual_list` `score_deficit` `exact_period` |
| [Joint](../Paper/Inverse/Assembly/Joint.lean#L12) | Via II 31.1 · `envelope_to_complex`<br>II 2.3 · `three_parameter_cost`<br>II 9.1 · `strict_neutral_loss` |
| [Period](../Paper/Inverse/Assembly/Period.lean#L10) | P245 · `period_of_descent`<br>Via III 10.3 · `TailPeriod.iterate`<br>Via P245 · `TailPeriod.mod`<br>P245 · `period_of_subadditive`<br>P244 · `deficit_subadditive` `deficit_zero_iff`<br>P454 · `deficit_period` |
| [Star](../Paper/Inverse/Assembly/Star.lean#L15) | Via P212 · `Fits.addLeaves` `addLeaves_score`<br>P212 · `star_upper` `star_reaches`<br>II 8.1 · `star_cost` |
| [Sum](../Paper/Inverse/Assembly/Sum.lean#L14) | P083 · `fits_sum_iff`<br>Via II 2.1 · `score_sum`<br>Via P235 · `combine`<br>P211 · `combine_lcm`<br>II 2.1 · `optimum_sum` `envelope_sum`<br>I 14.1 · `strict_sum` `soft_sum`<br>II 2.1 · `full_sum_iff` |
| [Tolerance](../Paper/Inverse/Assembly/Tolerance.lean#L13) | I 8.1 · `grid_reaches`<br>II 10.1 · `no_saving` `two_tolerance_lower` `two_tolerance`<br>II 11.2 · `period_gcd` |
| [Transfer](../Paper/Inverse/Assembly/Transfer.lean#L14) | II 8.1 · `star_transfer`<br>II 2.3 · `WindowTransfer.sandwich` `WindowTransfer.strict_eq` `WindowTransfer.soft_eq` `WindowTransfer.readings`<br>Via II 10.2 · `Reaches.of_rational`<br>Via P362 · `WindowTransfer.minimum`<br>P212 · `three_parameter_readings` |
| [LeastMultiplier](../Paper/Inverse/AverageOrders/LeastMultiplier.lean#L15) | P291 · `Factor.least_continuous`<br>II 18.1 · `Factor.rational_average_lower` |
| [CorrectAxes](../Paper/Inverse/Balance/CorrectAxes.lean#L19) | P142 · `Compiler.Repairs.equalize` |
| [AtomRelations](../Paper/Inverse/BinaryContexts/AtomRelations.lean#L17) | Via P250 · `Binary.atom_projection` `Binary.absorb_atom` `Binary.atom_entries` `Binary.conflicting_atoms` |
| [ContextEquivalence](../Paper/Inverse/BinaryContexts/ContextEquivalence.lean#L17) | II 12.1 · `Binary.context_invert` `Binary.context_iff` |
| [ContextOperators](../Paper/Inverse/BinaryContexts/ContextOperators.lean#L16) | Via II 12.1 · `Binary.atom_on_answer` `Binary.atom_expansion` `Binary.read_atoms` |
| [ModelAssignments](../Paper/Inverse/BinaryContexts/ModelAssignments.lean#L16) | Via P250 · `Binary.atom_orthogonal`<br>P250 · `Binary.model_table` `Binary.model_total`<br>Via II 12.1 · `Binary.model_at_cap` |
| [SpelledCircuit](../Paper/Inverse/BinaryCost/SpelledCircuit.lean#L14) | II 14.2 · `Short.explicit_size` |
| [ControlRepair](../Paper/Inverse/Calibration/ControlRepair.lean#L23) | II 21.1 · `Free.matrix_repair` |
| [FullControl](../Paper/Inverse/Calibration/FullControl.lean#L23) | Via II 21.1 · `Free.scalar_star`<br>II 21.1 · `Free.factor_repair` |
| [MainRepair](../Paper/Inverse/Calibration/MainRepair.lean#L23) | P325 · `Free.Layout.cost_bound`<br>II 21.1 · `Free.Layout.Valid.repair` |
| [ReadTests](../Paper/Inverse/Calibration/ReadTests.lean#L22) | P282 · `Compiler.read_tests`<br>Via I 21.1 · `Compiler.split_permitted`<br>Via II 17.2 · `Compiler.mean_permitted` |
| [RecoverPorts](../Paper/Inverse/Calibration/RecoverPorts.lean#L22) | P143 · `Compiler.recover_ports` |
| [TestTable](../Paper/Inverse/Calibration/TestTable.lean#L23) | Via II 21.2 · `Free.Layout.materialize` |
| [BothTrajectoryRates](../Paper/Inverse/ClockAudit/BothTrajectoryRates.lean#L13) | II 6.2 · `Clock.Trajectory.both_rates` |
| [RationalSelection](../Paper/Inverse/ClockLift/RationalSelection.lean#L12) | II 6.2 · `Clock.Lift.rational_selection` |
| [ClockProgram](../Paper/Inverse/ClockProgram/ClockProgram.lean#L24) | Via P369 · `Controller.program_charge` `Controller.program_lower` |
| [MatrixLedger](../Paper/Inverse/ClockProgram/MatrixLedger.lean#L18) | Via P369 · `Controller.strict_lower` |
| [ProductLedger](../Paper/Inverse/ClockProgram/ProductLedger.lean#L16) | Via II 32.1 · `Controller.limit_charges` |
| [RepresentationLower](../Paper/Inverse/ClockProgram/RepresentationLower.lean#L19) | Via II 32.1 · `Controller.soft_lower` |
| [ClockProfile](../Paper/Inverse/ClockWindow/ClockProfile.lean#L18) | II 26.5 · `Joint.clock_window_lower` |
| [ClockValuation](../Paper/Inverse/ClockWindow/ClockValuation.lean#L18) | Via II 26.5 · `Joint.clock_depth` |
| [JointGraph](../Paper/Inverse/CommonKernel/JointGraph.lean#L19) | II 21.2 · `Common.common_kernel_graph` |
| [JointIdeal](../Paper/Inverse/CommonKernel/JointIdeal.lean#L20) | II 21.2 · `Common.root_payment`<br>Via II 21.2 · `Common.Wiring.ideal_scores` |
| [JointReader](../Paper/Inverse/CommonKernel/JointReader.lean#L20) | Via II 21.2 · `Common.Wiring.read`<br>II 21.2 · `Common.Wiring.terminal_ranges` |
| [JointSubspaces](../Paper/Inverse/CommonKernel/JointSubspaces.lean#L19) | II 21.2 · `Common.Wiring.joint_subspaces` |
| [JointWriter](../Paper/Inverse/CommonKernel/JointWriter.lean#L20) | Via II 21.2 · `Common.Columns.balanced`<br>II 21.2 · `Common.Wiring.write` |
| [KernelGraph](../Paper/Inverse/CommonKernel/KernelGraph.lean#L19) | II 21.2 · `Common.kernel_graph` |
| [SupportComparison](../Paper/Inverse/Comparison/SupportComparison.lean#L18) | II 20.2 · `RankRing.mapped_support` `RankRing.support_comparison` `RankRing.star_injective` |
| [LabeledCosts](../Paper/Inverse/CompilerEstimates/LabeledCosts.lean#L15) | II 7.1 · `CodeGraph.describe_bounds` `CodeGraph.Input.window_bounds` `CodeGraph.Input.compilation_estimates` |
| [ReturnExistence](../Paper/Inverse/CompilerEstimates/ReturnExistence.lean#L13) | II 19.2 · `Program.same_gap_graph` |
| [ComplementaryGaps](../Paper/Inverse/ContestSeries/ComplementaryGaps.lean#L16) | II 28.1 · `Discount.complementary_gaps` |
| [CostPattern](../Paper/Inverse/ContestSeries/CostPattern.lean#L19) | II 31.3 · `Discount.price_pattern` |
| [HaltingDegree](../Paper/Inverse/ContestSeries/HaltingDegree.lean#L15) | II 28.1 · `Discount.halting_degree` |
| [IndependentDegrees](../Paper/Inverse/ContestSeries/IndependentDegrees.lean#L17) | II 31.1 · `Discount.independent_degrees` |
| [PaidList](../Paper/Inverse/ContestSeries/PaidList.lean#L20) | II 31.3 · `Discount.paid_schedule` `Discount.paid_list` |
| [PaymentFormula](../Paper/Inverse/ContestSeries/PaymentFormula.lean#L19) | II 31.3 · `Discount.payment_tracks` |
| [PriceSelection](../Paper/Inverse/ContestSeries/PriceSelection.lean#L16) | II 28.1 · `Discount.price_selection` |
| [AnswerFrame](../Paper/Inverse/ContextGram/AnswerFrame.lean#L13) | II 12.1 · `Binary.answer_gram` |
| [FourAnswerCap](../Paper/Inverse/ContextGram/FourAnswerCap.lean#L14) | Via II 12.1 · `Coupled.four_answer_cap`<br>II 12.1 · `Coupled.four_answer_optimum` |
| [LightEndpoints](../Paper/Inverse/Continuity/LightEndpoints.lean#L26) | II 17.2 · `Compiler.light_strict` `Compiler.light_defect` `Compiler.light_soft` |
| [LightModels](../Paper/Inverse/Continuity/LightModels.lean#L22) | Via II 28.1 · `Compiler.same_envelope` `Compiler.same_endpoints`<br>II 17.2 · `Compiler.first_graph` |
| [LightReverse](../Paper/Inverse/Continuity/LightReverse.lean#L25) | II 17.2 · `Compiler.light_reverse`<br>Via II 17.2 · `Compiler.light_mean`<br>II 17.2 · `Compiler.light_minimum` |
| [SharpEndpoints](../Paper/Inverse/Continuity/SharpEndpoints.lean#L25) | II 7.1 · `Compiler.compiler_factor` `Compiler.compile_complex`<br>II 17.4 · `Compiler.compiled_endpoints` |
| [FactorPayment](../Paper/Inverse/CornerPayment/FactorPayment.lean#L21) | II 32.2 · `Payment.support_payment` |
| [JoinPressure](../Paper/Inverse/CornerPayment/JoinPressure.lean#L24) | Via II 32.2 · `Payment.soft_many`<br>II 32.2 · `Payment.soft_corner` |
| [LimitingPenalty](../Paper/Inverse/CornerPayment/LimitingPenalty.lean#L20) | II 32.2 · `Payment.product_corner` |
| [MatrixPayment](../Paper/Inverse/CornerPayment/MatrixPayment.lean#L15) | P394 · `Payment.finite_corner`<br>II 32.2 · `Payment.raw_payment` |
| [StrictPenalty](../Paper/Inverse/CornerPayment/StrictPenalty.lean#L15) | Via II 32.1 · `Payment.strict_payment` |
| [ComplementaryBranch](../Paper/Inverse/CostSwitching/ComplementaryBranch.lean#L19) | II 28.1 · `Joint.complementary_branch` |
| [ComplementaryProgram](../Paper/Inverse/CostSwitching/ComplementaryProgram.lean#L19) | II 28.1 · `Joint.complementary_program` |
| [IndependentBranch](../Paper/Inverse/CostSwitching/IndependentBranch.lean#L16) | Via II 28.1 · `Joint.independent_branch` `Joint.CostLayer.cap_room` |
| [IndependentPrograms](../Paper/Inverse/CostSwitching/IndependentPrograms.lean#L18) | II 31.1 · `Joint.independent_programs` |
| [LayerConversion](../Paper/Inverse/CostSwitching/LayerConversion.lean#L16) | Via II 31.1 · `Joint.CostLayer.shift` `Joint.CostLayer.cubic` |
| [LayerLaw](../Paper/Inverse/CostSwitching/LayerLaw.lean#L17) | II 31.1 · `Joint.CostLayer.interval`<br>Via II 31.1 · `Joint.CostLayer.all_soft` |
| [LayerSum](../Paper/Inverse/CostSwitching/LayerSum.lean#L16) | Via II 31.1 · `Joint.CostLayer.add` `Joint.CostLayer.lower` `Joint.Component.layer` |
| [ProgramLayers](../Paper/Inverse/CostSwitching/ProgramLayers.lean#L20) | II 31.1 · `Joint.arithmetic_layer`<br>II 28.1 · `Joint.limiting_layer` `Joint.quartic_layer` |
| [TwoSwitches](../Paper/Inverse/CostSwitching/TwoSwitches.lean#L19) | II 31.1 · `Joint.two_cost_layers` |
| [AllowedOrders](../Paper/Inverse/CoupledSquares/AllowedOrders.lean#L17) | II 25.1 · `Coupled.allowed_orders`<br>Via II 12.1 · `Coupled.orders_iff` `Coupled.endpoints` |
| [CornerPerturbation](../Paper/Inverse/CoupledSquares/CornerPerturbation.lean#L15) | II 25.1 · `Coupled.corner_distance` |
| [InputSquare](../Paper/Inverse/CoupledSquares/InputSquare.lean#L23) | Via P254 · `Coupled.square_complete` `Coupled.draw_res`<br>P254 · `Coupled.draw_entries`<br>Via P254 · `Coupled.draw_corner` `Coupled.draw_agrees` |
| [ModelRows](../Paper/Inverse/CoupledSquares/ModelRows.lean#L22) | P254 · `Coupled.fits_draw` `Coupled.complete_score`<br>II 12.1 · `Coupled.model`<br>II 25.1 · `Coupled.sufficient_order` |
| [ReadRows](../Paper/Inverse/CoupledSquares/ReadRows.lean#L17) | Via II 25.1 · `Coupled.small_tolerance`<br>II 25.1 · `Coupled.full_divides`<br>Via II 25.1 · `Coupled.necessary_order` |
| [RepairAnswers](../Paper/Inverse/CoupledSquares/RepairAnswers.lean#L19) | Via P350 · `Coupled.pad_answers`<br>P350 · `Coupled.four_answers`<br>Via II 25.1 · `Coupled.answer_cap` `Coupled.answer_resolution` |
| [ScoreRows](../Paper/Inverse/CoupledSquares/ScoreRows.lean#L18) | Via P254 · `Coupled.sum_rows`<br>Via II 25.1 · `Coupled.rank_cap` `Coupled.order_cap` `Coupled.full_rows` `Coupled.full_reading` |
| [StrictSquares](../Paper/Inverse/CoupledSquares/StrictSquares.lean#L16) | II 12.1 · `Coupled.period` `Coupled.coupled_squares` |
| [CubicConversion](../Paper/Inverse/Cubic/CubicConversion.lean#L21) | Via II 8.1 · `Cubic.cubic_girth`<br>II 8.1 · `Cubic.cubic_conversion` |
| [PathExpansion](../Paper/Inverse/Cubic/PathExpansion.lean#L18) | II 8.1 · `Cubic.path_expansion` |
| [PortCompletion](../Paper/Inverse/Cubic/PortCompletion.lean#L19) | II 8.1 · `Cubic.port_completion` |
| [ControllerConditions](../Paper/Inverse/DiagramInput/ControllerConditions.lean#L18) | II 32.1 · `Controller.graph_conditions`<br>II 28.1 · `Controller.contest_conditions` |
| [FiniteLower](../Paper/Inverse/DiagramInput/FiniteLower.lean#L21) | II 32.1 · `Controller.GraphPrint.finite` |
| [ProductLower](../Paper/Inverse/DiagramInput/ProductLower.lean#L22) | II 32.1 · `Controller.GraphPrint.product` |
| [SeriesAccounts](../Paper/Inverse/DiagramInput/SeriesAccounts.lean#L20) | II 32.1 · `Controller.graph_exact` `Controller.graph_limit` |
| [ClockBound](../Paper/Inverse/Discount/ClockBound.lean#L18) | P377 · `Controller.Law.clock_bound` |
| [OrderDivides](../Paper/Inverse/Divisibility/OrderDivides.lean#L17) | Via II 26.5 · `Compiler.full_data_at`<br>II 26.5 · `Compiler.order_divides` |
| [ProgramRealization](../Paper/Inverse/Divisibility/ProgramRealization.lean#L15) | Via II 31.1 · `Compiler.program_realization` |
| [RankEquality](../Paper/Inverse/Divisibility/RankEquality.lean#L16) | Via II 17.3 · `Compiler.full_data` |
| [HalfScale](../Paper/Inverse/DivisionBounds/HalfScale.lean#L15) | II 3.1 · `Program.half_scale_charge` |
| [MaximumScale](../Paper/Inverse/DivisionBounds/MaximumScale.lean#L16) | Via II 3.1 · `Program.divided_price_at`<br>II 3.1 · `Program.maximum_scale` |
| [PrimeAvoidance](../Paper/Inverse/Divisors/PrimeAvoidance.lean#L14) | II 24.2 · `Phase.prime_avoidance` |
| [CalibratedFamily](../Paper/Inverse/EdgePhases/CalibratedFamily.lean#L14) | II 23.1 · `Phase.calibrated_graphs` |
| [EdgeAccess](../Paper/Inverse/EdgePhases/EdgeAccess.lean#L15) | II 23.1 · `Phase.calibrated_edge` |
| [EdgePhases](../Paper/Inverse/EdgePhases/EdgePhases.lean#L16) | II 23.1 · `Phase.exact_word_edge` |
| [GlobalCross](../Paper/Inverse/EdgePhases/GlobalCross.lean#L15) | II 23.1 · `Phase.calibrated_score` |
| [GraphPhase](../Paper/Inverse/EdgePhases/GraphPhase.lean#L16) | II 23.1 · `Phase.calibrated_optimum` |
| [JoinPhase](../Paper/Inverse/EdgePhases/JoinPhase.lean#L14) | II 23.1 · `Phase.calibrated_join` |
| [SplitError](../Paper/Inverse/EdgePhases/SplitError.lean#L16) | II 23.1 · `Phase.split_word_edge` |
| [TestWidths](../Paper/Inverse/EdgePhases/TestWidths.lean#L12) | Via II 23.1 · `Phase.record_width` `Phase.quartic_width`<br>II 23.1 · `Phase.calibrated_rows` |
| [CubicAlgorithm](../Paper/Inverse/EffectiveCubic/CubicAlgorithm.lean#L12) | II 8.1 · `CodeGraph.Diagram.cubic_spec` |
| [CubicWindows](../Paper/Inverse/EffectiveCubic/CubicWindows.lean#L13) | II 8.1 · `CodeGraph.path_window` `CodeGraph.Diagram.cubic_parameters` |
| [NumberedPorts](../Paper/Inverse/EffectiveCubic/NumberedPorts.lean#L14) | II 8.1 · `CodeGraph.seal_spec` |
| [WeightedGaps](../Paper/Inverse/EffectiveDates/WeightedGaps.lean#L11) | II 32.1 · `Effective.weighted_gaps` |
| [LayerAlgorithm](../Paper/Inverse/EffectiveLayers/LayerAlgorithm.lean#L13) | II 31.1 · `CodeGraph.Diagram.layers_spec` |
| [LayerBounds](../Paper/Inverse/EffectiveLayers/LayerBounds.lean#L15) | II 31.1 · `CodeGraph.Diagram.layer_bounds` |
| [GateRecords](../Paper/Inverse/EffectiveOrder/GateRecords.lean#L12) | Via I 21.1 · `Compiler.gateRecord_value`<br>Via II 7.1 · `Compiler.numbered_row` |
| [NumberedBounds](../Paper/Inverse/EffectiveOrder/NumberedBounds.lean#L15) | Via II 31.1 · `Compiler.numbered_strict` `Compiler.numbered_values` |
| [NumericCompilation](../Paper/Inverse/EffectiveOrder/NumericCompilation.lean#L15) | Via II 31.1 · `Compiler.numbered_compiled` |
| [CodedEndpoints](../Paper/Inverse/EffectiveProgram/CodedEndpoints.lean#L13) | II 31.1 · `CodeGraph.Input.build_spec`<br>II 32.1 · `CodeGraph.Input.cubic_values` |
| [CodedGraphValues](../Paper/Inverse/EffectiveProgram/CodedGraphValues.lean#L14) | Via II 31.1 · `CodeGraph.describe_correct` `CodeGraph.Input.shorten_correct` |
| [DegreeAlgorithm](../Paper/Inverse/EffectiveProgram/DegreeAlgorithm.lean#L10) | II 31.1 · `CodeGraph.degree_algorithm` |
| [DegreeCompiler](../Paper/Inverse/EffectiveProgram/DegreeCompiler.lean#L13) | II 31.1 · `CodeGraph.assemble_spec` |
| [GraphCompiler](../Paper/Inverse/EffectiveProgram/GraphCompiler.lean#L12) | II 32.1 · `CodeGraph.printer_readings` |
| [IndependentInput](../Paper/Inverse/EffectiveProgram/IndependentInput.lean#L12) | II 31.3 · `CodeGraph.common_input`<br>II 31.1 · `CodeGraph.all_inputs` |
| [OnePrinter](../Paper/Inverse/EffectiveProgram/OnePrinter.lean#L13) | II 32.1 · `CodeGraph.series_spec` |
| [SeriesAlgorithm](../Paper/Inverse/EffectiveProgram/SeriesAlgorithm.lean#L9) | II 32.1 · `CodeGraph.series_algorithm` |
| [SharpOutput](../Paper/Inverse/EffectiveSharp/SharpOutput.lean#L11) | II 31.1 · `Compiler.SharpCode.budget_eq` `Compiler.SharpCode.order_eq` `Compiler.SharpCode.output_iso` `Compiler.SharpCode.output_scores` `Compiler.SharpCode.output_optimum` |
| [InputLayers](../Paper/Inverse/EffectiveSwitch/InputLayers.lean#L15) | II 31.1 · `CodeGraph.Input.arithmetic_layer` `CodeGraph.Input.limiting_layer` |
| [AssemblyMaximum](../Paper/Inverse/ExactOrders/AssemblyMaximum.lean#L13) | II 2.2 · `assemble_maximum`<br>II 10.1 · `slack_order` |
| [LightLedger](../Paper/Inverse/ExactOrders/LightLedger.lean#L14) | II 15.2 · `Compiler.light_joint` |
| [OrderedComparisons](../Paper/Inverse/ExactOrders/OrderedComparisons.lean#L15) | II 6.1 · `Clock.Curve.sorted_pairs` |
| [PhysicalLedger](../Paper/Inverse/ExactOrders/PhysicalLedger.lean#L11) | II 7.2 · `CodeGraph.Input.every_order`<br>II 7.1 · `CodeGraph.Input.physical_accounting` |
| [SharpLedger](../Paper/Inverse/ExactOrders/SharpLedger.lean#L14) | II 17.3 · `Compiler.sharp_joint_short`<br>II 18.3 · `Compiler.sharp_joint_long` |
| [SignedRowGraphs](../Paper/Inverse/ExactOrders/SignedRowGraphs.lean#L17) | II 15.2 · `Compiler.signed_row_graphs` |
| [CollapseFiber](../Paper/Inverse/FiberSum/CollapseFiber.lean#L15) | II 22.1 · `Minimum.collapse_table`<br>Via P334 · `Minimum.collapse_optimum` |
| [FiberMass](../Paper/Inverse/FiberSum/FiberMass.lean#L15) | Via II 22.1 · `Minimum.row_mass` |
| [LimitFiber](../Paper/Inverse/FiberSum/LimitFiber.lean#L15) | Via P334 · `Minimum.transpose_optimum`<br>Via II 22.1 · `Minimum.distortion_nonneg`<br>Library · `Minimum.leakage_nonneg` |
| [SumScore](../Paper/Inverse/FiberSum/SumScore.lean#L14) | Via II 22.1 · `Minimum.sum_mass` |
| [FieldCosts](../Paper/Inverse/FieldCounts/FieldCosts.lean#L20) | Via I 24.4 · `Compiler.global_field_write`<br>P300 · `Compiler.sharp_field_write` |
| [FieldWitness](../Paper/Inverse/FieldCounts/FieldWitness.lean#L18) | Via P300 · `Compiler.Row.contact_rank` `Compiler.field_witness` |
| [StrictComparison](../Paper/Inverse/FieldCounts/StrictComparison.lean#L23) | P298 · `Compiler.sharp_field_read`<br>Via II 17.3 · `Compiler.sharp_field_comparison`<br>I 24.2 · `Compiler.global_read_charge`<br>Via I 24.4 · `Compiler.global_field_read` |
| [StrictOptima](../Paper/Inverse/FieldCounts/StrictOptima.lean#L19) | Via I 24.2 · `Compiler.strict_of_comparisons`<br>I 24.2 · `Compiler.global_strict_comparison_on` `Compiler.global_strict_comparison`<br>II 18.3 · `Compiler.sharp_short_strict` `Compiler.original_strict_read` |
| [StrictPayment](../Paper/Inverse/FieldCounts/StrictPayment.lean#L25) | P298 · `Compiler.sharp_field_remainder`<br>Via P148 · `Compiler.remaining_weight`<br>P148 · `Compiler.global_field_remainder` |
| [FieldColumns](../Paper/Inverse/FieldFrames/FieldColumns.lean#L20) | Via P300 · `Compiler.field_columns` |
| [FieldControl](../Paper/Inverse/FieldFrames/FieldControl.lean#L18) | Via P300 · `Compiler.assigned_entries` `Compiler.control_field` |
| [FieldLayout](../Paper/Inverse/FieldFrames/FieldLayout.lean#L18) | Via P300 · `Compiler.attach_field` `Compiler.fill_field_layout` |
| [CompiledProgram](../Paper/Inverse/FieldList/CompiledProgram.lean#L14) | II 7.1 · `Compiler.compiled_program` |
| [FieldEnd](../Paper/Inverse/FieldList/FieldEnd.lean#L14) | Via II 7.1 · `Compiler.strict_long`<br>II 18.3 · `Compiler.strict_graph` |
| [StrictLong](../Paper/Inverse/FieldList/StrictLong.lean#L16) | Via II 18.3 · `Compiler.field_at_multiple` `Compiler.multiplier_positive` `Compiler.copies_dvd_multiplier`<br>II 18.3 · `Compiler.original_strict_write` |
| [FieldDecode](../Paper/Inverse/FieldRead/FieldDecode.lean#L23) | Via I 24.2 · `Compiler.field_decode` |
| [FieldInput](../Paper/Inverse/FieldRead/FieldInput.lean#L24) | Via I 24.2 · `Compiler.layout_bundle` `Compiler.input_at_order` |
| [StrictRecovery](../Paper/Inverse/FieldRead/StrictRecovery.lean#L22) | I 24.2 · `Compiler.strict_recovery`<br>Via P148 · `Compiler.strict_sum` |
| [ClosedUnit](../Paper/Inverse/FiniteTrace/ClosedUnit.lean#L14) | Via II 20.1 · `Tracial.tangent_two` `Tracial.unit_closed` |
| [CompleteBall](../Paper/Inverse/FiniteTrace/CompleteBall.lean#L16) | II 20.1 · `Tracial.complete_ball` |
| [DominantPart](../Paper/Inverse/FiniteTrace/DominantPart.lean#L15) | Via II 20.1 · `Tracial.inverse_cut` `Tracial.cut_lifts` `Tracial.equal_rank_zero` |
| [LeftAction](../Paper/Inverse/FiniteTrace/LeftAction.lean#L14) | Via II 20.1 · `Tracial.left_lift` `Tracial.left_bounded` `Tracial.right_bounded` |
| [SampleLimits](../Paper/Inverse/FiniteTrace/SampleLimits.lean#L15) | Via II 20.1 · `Tracial.rep_distance` `Tracial.rep_complete` |
| [SourceFactor](../Paper/Inverse/FiniteTrace/SourceFactor.lean#L16) | II 20.1 · `Tracial.fixed_factor` `Tracial.fixed_source` |
| [SuppressLarge](../Paper/Inverse/FiniteTrace/SuppressLarge.lean#L15) | Via II 20.1 · `Tracial.hidden_projection` `Tracial.unit_lift` |
| [TraceBounds](../Paper/Inverse/FiniteTrace/TraceBounds.lean#L15) | Via II 20.1 · `Tracial.energy_limit` `Tracial.trace_dominated` `Tracial.square_adjoint` |
| [TraceContinuity](../Paper/Inverse/FiniteTrace/TraceContinuity.lean#L14) | Via II 20.1 · `Tracial.two_left_limit` `Tracial.two_right_limit` `Tracial.trace_vanishes` |
| [TraceLinearity](../Paper/Inverse/FiniteTrace/TraceLinearity.lean#L14) | Via P316 · `Tracial.tau_sub`<br>Via II 20.1 · `Tracial.scalar_star` `Tracial.tau_linear`<br>Via II 20.5 · `Tracial.tau_adjoint` |
| [ClockInterpolation](../Paper/Inverse/FixedOrder/ClockInterpolation.lean#L15) | II 26.4 · `Clock.Curve.clock_interpolation` |
| [KernelWitness](../Paper/Inverse/FreeFrame/KernelWitness.lean#L15) | II 21.3 · `Orbit.finite_witness` |
| [UniversalColumn](../Paper/Inverse/FreeFrame/UniversalColumn.lean#L13) | II 22.2 · `Column.universal` |
| [CommonCost](../Paper/Inverse/GamesInput/CommonCost.lean#L19) | II 31.3 · `Controller.common_cost` |
| [FailureBound](../Paper/Inverse/GamesInput/FailureBound.lean#L20) | II 31.3 · `Controller.GamePrint.finite`<br>Via II 31.3 · `Controller.payments_unit` |
| [PerfectState](../Paper/Inverse/GamesInput/PerfectState.lean#L19) | Via II 31.3 · `Controller.Contest.orders` `Controller.perfect_segment` |
| [SupplyGame](../Paper/Inverse/GamesInput/SupplyGame.lean#L18) | II 31.3 · `Controller.GamePrint.supply` |
| [GaussianCongruence](../Paper/Inverse/GaussianResidues/GaussianCongruence.lean#L16) | II 24.2 · `Phase.gaussian_nonvanishing` `Phase.plane_nonvanishing` |
| [SupportSquares](../Paper/Inverse/GramSupport/SupportSquares.lean#L13) | II 18.1 · `Factor.supported_squares` |
| [CommonDimension](../Paper/Inverse/GraphMinimum/CommonDimension.lean#L15) | Via II 22.1 · `Minimum.meet_best_le` |
| [LimitUpper](../Paper/Inverse/GraphMinimum/LimitUpper.lean#L14) | Via II 22.1 · `Minimum.vanishing_errors` |
| [MeetBest](../Paper/Inverse/GraphMinimum/MeetBest.lean#L14) | Via II 22.1 · `Minimum.meet_best` |
| [MeetLimit](../Paper/Inverse/GraphMinimum/MeetLimit.lean#L15) | II 22.1 · `Minimum.meet_limit` |
| [MeetScore](../Paper/Inverse/GraphMinimum/MeetScore.lean#L15) | II 22.1 · `Minimum.meet_order` |
| [MinimumGraph](../Paper/Inverse/GraphMinimum/MinimumGraph.lean#L15) | II 22.1 · `Minimum.minimum_graph` |
| [PairedReader](../Paper/Inverse/GraphMinimum/PairedReader.lean#L15) | P334 · `Minimum.meet_read` |
| [PairedWriter](../Paper/Inverse/GraphMinimum/PairedWriter.lean#L16) | P335 · `Minimum.meet_write` |
| [ProjectionMirror](../Paper/Inverse/GraphMinimum/ProjectionMirror.lean#L15) | P335 · `Minimum.realize_slots` |
| [SlotBuild](../Paper/Inverse/GraphMinimum/SlotBuild.lean#L16) | II 22.1 · `Minimum.price_slots` |
| [SlotPrice](../Paper/Inverse/GraphMinimum/SlotPrice.lean#L15) | P334 · `Minimum.both_bills` |
| [TruncateGraph](../Paper/Inverse/GraphMinimum/TruncateGraph.lean#L17) | II 22.3 · `Minimum.truncate_graph` |
| [GateForward](../Paper/Inverse/GraphScore/GateForward.lean#L22) | Via II 17.2 · `Compiler.realized_count`<br>Via II 15.2 · `Compiler.light_price` `Compiler.sharp_price` |
| [LightPrice](../Paper/Inverse/GraphScore/LightPrice.lean#L21) | II 15.2 · `Compiler.light_realize`<br>Via II 15.2 · `Compiler.light_bound` |
| [LightScore](../Paper/Inverse/GraphScore/LightScore.lean#L19) | Via II 15.2 · `Compiler.cut_unchanged`<br>II 15.2 · `Compiler.cut_rank` |
| [LightTable](../Paper/Inverse/GraphScore/LightTable.lean#L16) | Via II 15.2 · `Compiler.cut_projections` `Compiler.cut_fits` |
| [SharpPrice](../Paper/Inverse/GraphScore/SharpPrice.lean#L24) | II 17.3 · `Compiler.sharp_realize`<br>Via II 15.2 · `Compiler.sharp_bound` |
| [SharpTable](../Paper/Inverse/GraphScore/SharpTable.lean#L16) | Via P134 · `Compiler.complement_edge` `Compiler.sharp_fits` |
| [SquarePrice](../Paper/Inverse/GraphScore/SquarePrice.lean#L24) | Via II 15.2 · `Compiler.light_square`<br>II 15.2 · `Compiler.direct_construction` |
| [BothComponents](../Paper/Inverse/ImaginaryTrace/BothComponents.lean#L14) | Via II 20.5 · `Moment.prescribed_joint_test`<br>II 20.5 · `Moment.factor_joint_test` |
| [BoundOrientation](../Paper/Inverse/ImaginaryTrace/BoundOrientation.lean#L14) | II 20.5 · `Moment.quotient_joint_corner` |
| [CommonOrientation](../Paper/Inverse/ImaginaryTrace/CommonOrientation.lean#L15) | Via II 20.5 · `Moment.oriented_rank_rows` `Moment.central_relations` |
| [CommonSample](../Paper/Inverse/ImaginaryTrace/CommonSample.lean#L13) | II 20.5 · `Moment.joint_rank_sample` |
| [ComplexDiagnostic](../Paper/Inverse/ImaginaryTrace/ComplexDiagnostic.lean#L14) | Via II 20.5 · `Moment.reassemble_trace`<br>II 20.5 · `Moment.factor_complex_test` |
| [CornerRank](../Paper/Inverse/ImaginaryTrace/CornerRank.lean#L15) | Via II 20.5 · `Moment.coordinate_corner_rank` `Moment.quotient_corner_rank` `Moment.read_zero` |
| [FiniteComponents](../Paper/Inverse/ImaginaryTrace/FiniteComponents.lean#L14) | Via II 20.5 · `Moment.imaginary_finite`<br>Via P322 · `Moment.joint_finite` |
| [ImaginaryExtension](../Paper/Inverse/ImaginaryTrace/ImaginaryExtension.lean#L15) | II 20.5 · `Moment.factor_imaginary_test` |
| [ImperfectCenter](../Paper/Inverse/ImaginaryTrace/ImperfectCenter.lean#L14) | II 20.5 · `Moment.approximate_center`<br>Via P322 · `Moment.joint_defects` |
| [MeanParts](../Paper/Inverse/ImaginaryTrace/MeanParts.lean#L15) | Via II 20.5 · `Moment.matrix_expression` `Moment.mean_component`<br>Via P322 · `Moment.joint_square` `Moment.joint_cross` |
| [RankWitnesses](../Paper/Inverse/ImaginaryTrace/RankWitnesses.lean#L14) | Via II 20.5 · `Moment.rank_trace_tail`<br>II 20.5 · `Moment.imaginary_rank_rows` |
| [SharedDiagnostic](../Paper/Inverse/ImaginaryTrace/SharedDiagnostic.lean#L15) | P322 · `Moment.joint_diagnostic` |
| [SourceComponent](../Paper/Inverse/ImaginaryTrace/SourceComponent.lean#L17) | II 20.5 · `Moment.factor_component_test` |
| [ClockOrders](../Paper/Inverse/JointCosts/ClockOrders.lean#L19) | Via II 10.2 · `Joint.clock_zero`<br>II 10.2 · `Joint.clock_component` |
| [CubicComponents](../Paper/Inverse/JointCosts/CubicComponents.lean#L16) | Via II 9.1 · `Joint.near_shift`<br>Via II 10.2 · `Joint.component_shift`<br>Via II 31.1 · `Joint.lower_shift`<br>Via II 10.2 · `Joint.regularize` |
| [JoinComponents](../Paper/Inverse/JointCosts/JoinComponents.lean#L17) | P235 · `Joint.near_sum`<br>Via II 31.1 · `Joint.upper_sum`<br>Via II 9.1 · `Joint.component_sum` `Joint.lower_sum` |
| [JointAssembly](../Paper/Inverse/JointCosts/JointAssembly.lean#L19) | Via II 31.1 · `Joint.clock_no_full`<br>II 9.1 · `Joint.realize_three` |
| [SwitchGraphs](../Paper/Inverse/JointCosts/SwitchGraphs.lean#L18) | Via II 9.1 · `Joint.arithmetic_graph` `Joint.limiting_graph` |
| [SwitchOrders](../Paper/Inverse/JointCosts/SwitchOrders.lean#L22) | II 24.3 · `Joint.limiting_orders` `Joint.arithmetic_orders`<br>Via II 9.1 · `Joint.switch_input` |
| [TwoStrict](../Paper/Inverse/JointCosts/TwoStrict.lean#L16) | Via P235 · `Joint.analytic_strict` `Joint.common_strict`<br>P235 · `Joint.common_near` |
| [UniformStrict](../Paper/Inverse/JointCosts/UniformStrict.lean#L18) | Via II 10.2 · `Joint.strict_target`<br>Via II 9.1 · `Joint.strict_path` `Joint.strict_both` |
| [Denominator](../Paper/Inverse/JointSlack/Denominator.lean#L16) | Via II 10.1 · `Joint.rational_lower`<br>II 10.1 · `Joint.rational_tolerance` |
| [IntegerThresholds](../Paper/Inverse/JointSlack/IntegerThresholds.lean#L16) | II 10.1 · `Joint.integer_slack`<br>II 11.1 · `Joint.integer_period` |
| [JointOrders](../Paper/Inverse/JointSlack/JointOrders.lean#L15) | Via II 9.1 · `Joint.joint_orders` |
| [JointSlackLaw](../Paper/Inverse/JointSlack/JointSlackLaw.lean#L19) | II 10.2 · `Joint.joint_slack_law` |
| [LittleSlack](../Paper/Inverse/JointSlack/LittleSlack.lean#L15) | II 10.2 · `Joint.no_gain` |
| [PowerCost](../Paper/Inverse/JointSlack/PowerCost.lean#L15) | II 10.2 · `Joint.power_cost` |
| [ReadExponent](../Paper/Inverse/JointSlack/ReadExponent.lean#L15) | II 9.1 · `Joint.read_exponent` |
| [SharedEndpoint](../Paper/Inverse/JointSlack/SharedEndpoint.lean#L16) | II 9.1 · `Joint.endpoint_example` |
| [ShiftedTarget](../Paper/Inverse/JointSlack/ShiftedTarget.lean#L15) | Via P236 · `Joint.maximum_of_envelope`<br>P236 · `Joint.aligned_minimum`<br>Via II 9.1 · `Joint.aligned_readings` |
| [StrictBarrier](../Paper/Inverse/JointSlack/StrictBarrier.lean#L15) | Via II 10.2 · `Joint.strict_barrier`<br>II 10.2 · `Joint.strict_infinite` |
| [WindowRelax](../Paper/Inverse/JointSlack/WindowRelax.lean#L15) | Via II 10.2 · `Joint.minimum_at_positive`<br>II 10.2 · `Joint.slack_shift`<br>P241 · `Joint.slack_joint` |
| [ZeroGapSlack](../Paper/Inverse/JointSlack/ZeroGapSlack.lean#L14) | II 10.2 · `Joint.zero_gap_slack` |
| [KernelAlgorithm](../Paper/Inverse/KernelDecision/KernelAlgorithm.lean#L17) | P330 · `KernelDecision.decide_kernel`<br>II 21.3 · `KernelDecision.sample_kernel` |
| [KernelLine](../Paper/Inverse/KernelDecision/KernelLine.lean#L15) | II 21.3 · `KernelDecision.diagonal_line` |
| [KernelReduction](../Paper/Inverse/KernelDecision/KernelReduction.lean#L16) | II 21.3 · `KernelDecision.kernel_reduction` |
| [PaddedInput](../Paper/Inverse/KernelDecision/PaddedInput.lean#L15) | II 21.3 · `KernelDecision.padded_get` `KernelDecision.rational_inputs` |
| [BothRewards](../Paper/Inverse/KnownAmount/BothRewards.lean#L15) | II 28.2 · `Controller.machine_rewards` |
| [ClockTargets](../Paper/Inverse/KnownAmount/ClockTargets.lean#L12) | II 10.2 · `CodeGraph.clock_quota` |
| [PairValues](../Paper/Inverse/KnownAmount/PairValues.lean#L15) | II 28.1 · `CodeGraph.Input.pair_values` |
| [PowerTapes](../Paper/Inverse/KnownAmount/PowerTapes.lean#L14) | II 27.1 · `CodeGraph.rateGraph_law` `CodeGraph.rate_outputs` |
| [PrintedPair](../Paper/Inverse/KnownAmount/PrintedPair.lean#L12) | II 28.1 · `CodeGraph.pair_algorithm` |
| [ProductMinimum](../Paper/Inverse/Limits/ProductMinimum.lean#L19) | P307 · `Program.support_lower`<br>Via II 19.4 · `Program.minimal_of_mass`<br>II 19.4 · `Program.common_optimizer`<br>Via II 19.4 · `Program.support_minimum` |
| [SupportEstimate](../Paper/Inverse/Limits/SupportEstimate.lean#L16) | Via P308 · `Program.right_high` `Program.high_miss` `Program.miss_swap` `Program.miss_cut`<br>P308 · `Program.support_comparison`<br>P307 · `Program.subspace_cost`<br>P308 · `Program.product_charge` |
| [SupportMass](../Paper/Inverse/Limits/SupportMass.lean#L16) | Via III 15.2 · `Program.threshold_range`<br>P308 · `Program.threshold_mass`<br>Via P307 · `Program.total_charge`<br>P307 · `Program.mass_bound`<br>Via II 19.4 · `Program.annihilator_bound` |
| [TraceNorm](../Paper/Inverse/Limits/TraceNorm.lean#L14) | Via III 12.3 · `Program.hs_op`<br>Via I 12.2 · `Program.hs_adj`<br>Via P308 · `Program.hs_left` `Program.hs_right` `Program.hs_left_le`<br>Via P311 · `Program.hs_right_le`<br>Via P308 · `Program.hs_sum_le`<br>Via P167 · `Program.hs_projection` |
| [AllFactors](../Paper/Inverse/MatrixDiagrams/AllFactors.lean#L14) | P315 · `RankRing.all_factors`<br>Via II 20.3 · `RankRing.restrict_factors` |
| [ProductUniversal](../Paper/Inverse/MatrixDiagrams/ProductUniversal.lean#L17) | Via II 20.3 · `RankRing.all_to_fixed` `RankRing.all_fail` |
| [SourceEmbedding](../Paper/Inverse/MatrixDiagrams/SourceEmbedding.lean#L16) | Via P316 · `RankRing.negligible_difference`<br>P316 · `RankRing.source_embedding` |
| [FiberLift](../Paper/Inverse/MatrixSlots/FiberLift.lean#L15) | II 20.5 · `RankRing.reserved_lift` |
| [ModelLift](../Paper/Inverse/MatrixSlots/ModelLift.lean#L13) | Via II 20.5 · `RankRing.model_from_filter` |
| [ReservedTrace](../Paper/Inverse/MatrixSlots/ReservedTrace.lean#L14) | Via II 20.5 · `RankRing.slot_limit` `RankRing.reserved_limit` |
| [SourceEquations](../Paper/Inverse/MatrixSlots/SourceEquations.lean#L16) | Via II 20.5 · `RankRing.lifted_model` |
| [SourceReading](../Paper/Inverse/MatrixSlots/SourceReading.lean#L15) | Via II 20.5 · `RankRing.projection_upper` `RankRing.quota_le` |
| [SourceSlots](../Paper/Inverse/MatrixSlots/SourceSlots.lean#L15) | II 20.5 · `RankRing.gate_model` |
| [TraceImage](../Paper/Inverse/MatrixSlots/TraceImage.lean#L16) | Via II 20.5 · `RankRing.representative_limit` `RankRing.same_class` |
| [PolynomialMeans](../Paper/Inverse/MixedApproximation/PolynomialMeans.lean#L15) | Via II 20.3 · `RankRing.word_mean_limit` `RankRing.polynomial_mean_limit` |
| [RectangularSupports](../Paper/Inverse/MixedApproximation/RectangularSupports.lean#L15) | Via II 20.3 · `RankRing.support_rank_limit` |
| [SimultaneousSample](../Paper/Inverse/MixedApproximation/SimultaneousSample.lean#L18) | II 20.3 · `RankRing.mixed_coordinate` `RankRing.finite_mixed_sample` |
| [ImaginarySource](../Paper/Inverse/MixedMoments/ImaginarySource.lean#L15) | Via II 20.5 · `Moment.scalar_i` `Moment.imaginary_eq` `Moment.imaginary_read` |
| [ImaginaryTest](../Paper/Inverse/MixedMoments/ImaginaryTest.lean#L14) | II 20.5 · `Moment.imaginary_test` |
| [MatrixTraceCharge](../Paper/Inverse/MixedMoments/MatrixTraceCharge.lean#L19) | Via II 20.5 · `Moment.dim_trace` `Moment.rank_trace` `Moment.rank_mean` |
| [MeanIdentities](../Paper/Inverse/MixedMoments/MeanIdentities.lean#L17) | Via II 20.5 · `Moment.orbit_mean` `Moment.mean_scalar` `Moment.term_norm` `Moment.residual_norm` |
| [MixedTests](../Paper/Inverse/MixedMoments/MixedTests.lean#L17) | II 20.5 · `Moment.mixed_test` `Moment.source_test` |
| [PolynomialCharge](../Paper/Inverse/MixedMoments/PolynomialCharge.lean#L17) | II 20.5 · `Moment.finite_trace_test` |
| [QuotientTest](../Paper/Inverse/MixedMoments/QuotientTest.lean#L15) | Via II 20.5 · `Moment.poly_rename` `Moment.poly_sum` `Moment.poly_test` |
| [QuotientWitness](../Paper/Inverse/MixedMoments/QuotientWitness.lean#L16) | II 20.5 · `Moment.source_witness` |
| [RankDiagnostic](../Paper/Inverse/MixedMoments/RankDiagnostic.lean#L17) | II 20.5 · `Moment.trace_diagnostic` |
| [ScalarLift](../Paper/Inverse/MixedMoments/ScalarLift.lean#L18) | Via II 20.5 · `Moment.map_residual` `Moment.residual_at` `Moment.quotient_residual` `Moment.unitary_seqs` |
| [SourceCenter](../Paper/Inverse/MixedMoments/SourceCenter.lean#L14) | II 20.5 · `Moment.rational_center` |
| [FactorMoment](../Paper/Inverse/MomentAverage/FactorMoment.lean#L17) | II 20.5 · `Moment.factor_center` `Moment.factor_mixed_test` `Moment.factor_source_test` |
| [AccumulatedAdvance](../Paper/Inverse/Moving/AccumulatedAdvance.lean#L15) | Via II 26.2 · `Clock.Curve.orbit_advance`<br>II 26.2 · `Clock.Curve.accumulated_advance` |
| [MovingComparison](../Paper/Inverse/Moving/MovingComparison.lean#L14) | II 26.1 · `Clock.Curve.moving_comparison` |
| [FiniteClock](../Paper/Inverse/Neutral/FiniteClock.lean#L17) | Via II 6.4 · `Clock.no_exact`<br>II 6.4 · `Clock.clock_lower` |
| [NeutralProgram](../Paper/Inverse/Neutral/NeutralProgram.lean#L15) | II 31.1 · `Clock.clock_parameters`<br>Via II 6.4 · `Clock.clock_ratio`<br>II 6.4 · `Clock.neutral_program` |
| [NeutralRate](../Paper/Inverse/Neutral/NeutralRate.lean#L18) | II 6.4 · `Clock.clock_upper`<br>Via II 6.4 · `Clock.least_order`<br>II 6.4 · `Clock.neutral_endpoints` |
| [MarkFractions](../Paper/Inverse/NormalizedReading/MarkFractions.lean#L16) | II 16.1 · `Compiler.mark_fractions` |
| [PanelEstimates](../Paper/Inverse/NormalizedReading/PanelEstimates.lean#L17) | II 16.1 · `Compiler.panel_estimates` |
| [ReadbackEstimates](../Paper/Inverse/NormalizedReading/ReadbackEstimates.lean#L15) | II 16.1 · `Compiler.normalized_readback` |
| [ConstantQuota](../Paper/Inverse/NumberedMinimum/ConstantQuota.lean#L16) | Via II 22.3 · `CodeGraph.priced_ones`<br>II 22.3 · `CodeGraph.ones_value`<br>Via II 22.3 · `CodeGraph.scalar_fraction`<br>II 22.3 · `CodeGraph.constant_spec` |
| [IsolatedShift](../Paper/Inverse/NumberedMinimum/IsolatedShift.lean#L15) | Via II 22.1 · `CodeGraph.Diagram.extra_order` `CodeGraph.Diagram.extra_endpoints` |
| [NumberedCharge](../Paper/Inverse/NumberedMinimum/NumberedCharge.lean#L15) | Via II 22.1 · `CodeGraph.described_same`<br>II 22.1 · `CodeGraph.Input.unchanged_window`<br>Via II 22.3 · `CodeGraph.Input.complex_ledger`<br>Via II 22.1 · `CodeGraph.Input.reserve_ledger` |
| [PrintedMinimum](../Paper/Inverse/NumberedMinimum/PrintedMinimum.lean#L15) | II 22.1 · `CodeGraph.Diagram.lower_spec` |
| [PrintedTruncation](../Paper/Inverse/NumberedMinimum/PrintedTruncation.lean#L14) | II 22.3 · `CodeGraph.Diagram.truncated_spec` |
| [GateGap](../Paper/Inverse/Obstruction/GateGap.lean#L14) | Via II 20.3 · `RankRing.gate_lower` |
| [ObstructionList](../Paper/Inverse/Obstruction/ObstructionList.lean#L17) | II 20.5 · `RankRing.finite_obstruction` |
| [OrientedList](../Paper/Inverse/Obstruction/OrientedList.lean#L14) | II 20.5 · `RankRing.oriented_obstruction` |
| [ProfilesGate](../Paper/Inverse/Obstruction/ProfilesGate.lean#L15) | Via II 20.3 · `RankRing.pins_have_model` |
| [StrictProfiles](../Paper/Inverse/Obstruction/StrictProfiles.lean#L15) | Via II 20.3 · `RankRing.transfer_graphs` |
| [TableCharge](../Paper/Inverse/Obstruction/TableCharge.lean#L14) | II 20.5 · `RankRing.price_bound` |
| [TraceObstruction](../Paper/Inverse/Obstruction/TraceObstruction.lean#L14) | II 20.3 · `RankRing.list_from_gap` |
| [CostAtZero](../Paper/Inverse/OrderWindow/CostAtZero.lean#L17) | II 9.1 · `Joint.strict_orders`<br>P234 · `Joint.attained_interval`<br>Via II 9.1 · `Joint.common_soft` |
| [FullWindow](../Paper/Inverse/OrderWindow/FullWindow.lean#L18) | Via II 26.5 · `Joint.upper_profile`<br>II 26.5 · `Joint.profile_law` |
| [JointTheorem](../Paper/Inverse/OrderWindow/JointTheorem.lean#L18) | II 9.1 · `Joint.joint_realization` |
| [LeastPeriod](../Paper/Inverse/OrderWindow/LeastPeriod.lean#L17) | II 11.2 · `Joint.period_upper`<br>Via II 11.2 · `Joint.exact_piece`<br>II 11.2 · `Joint.period_lower` |
| [LowerProfile](../Paper/Inverse/OrderWindow/LowerProfile.lean#L16) | Via II 26.5 · `Joint.full_complex` `Joint.lower_profile` |
| [NeutralSlack](../Paper/Inverse/OrderWindow/NeutralSlack.lean#L19) | II 10.2 · `Joint.neutral_slack` |
| [OrderRate](../Paper/Inverse/OrderWindow/OrderRate.lean#L16) | P234 · `Joint.dyadic_hit`<br>II 9.1 · `Joint.log_orders` |
| [TwoAdicLaw](../Paper/Inverse/OrderWindow/TwoAdicLaw.lean#L15) | II 11.2 · `Joint.two_adic_law` |
| [UpperProfile](../Paper/Inverse/OrderWindow/UpperProfile.lean#L16) | II 26.5 · `Joint.dense_upper` |
| [WindowTerms](../Paper/Inverse/OrderWindow/WindowTerms.lean#L15) | II 26.5 · `Joint.fixed_threshold`<br>Via P234 · `Joint.order_sufficient`<br>Via II 9.1 · `Joint.order_required`<br>Via II 10.2 · `Joint.attainable` |
| [EquationColumns](../Paper/Inverse/Paths/EquationColumns.lean#L19) | P131 · `Compiler.Row.columns`<br>Via P132 · `Compiler.Row.data_vertex`<br>P132 · `Compiler.Row.data_strict` |
| [GateSheet](../Paper/Inverse/Paths/GateSheet.lean#L19) | Via P163 · `Compiler.gate_row` `Compiler.gate_rows`<br>P163 · `Compiler.short_rows` |
| [PayGame](../Paper/Inverse/Payment/PayGame.lean#L15) | II 28.2 · `Payment.hard_payment` |
| [SharpPrefix](../Paper/Inverse/PaymentChecks/SharpPrefix.lean#L14) | II 31.3 · `Discount.Tracks.prefix_approximation` |
| [AxisSimilarity](../Paper/Inverse/Period/AxisSimilarity.lean#L22) | P151 · `Compiler.full_eleven` `Compiler.full_similarity`<br>I 24.4 · `Compiler.full_order` |
| [FullReaders](../Paper/Inverse/Period/FullReaders.lean#L18) | Via P151 · `Compiler.Layout.complete_frame`<br>Via P129 · `Compiler.Layout.read_field`<br>Via P151 · `Compiler.main_maps` `Compiler.private_maps` |
| [Saturation](../Paper/Inverse/Period/Saturation.lean#L22) | Via P151 · `Compiler.marks_full` `Compiler.charge_zero`<br>P151 · `Compiler.exact_control` |
| [StrictOrders](../Paper/Inverse/Period/StrictOrders.lean#L23) | I 24.4 · `Compiler.global_order_law` |
| [TriangleValue](../Paper/Inverse/Period/TriangleValue.lean#L19) | P129 · `Compiler.triangle_corner` `Compiler.triangle_third` |
| [MainBudgets](../Paper/Inverse/PhaseBudget/MainBudgets.lean#L18) | II 23.1 · `Phase.first_phase_budget` `Phase.unit_phase_budget` `Phase.join_phase_budget` |
| [MainProgramme](../Paper/Inverse/PhaseBudget/MainProgramme.lean#L16) | Via II 23.1 · `Phase.main_programme_rate` |
| [PhaseWindow](../Paper/Inverse/PhaseBudget/PhaseWindow.lean#L16) | Via II 23.1 · `Phase.common_order_bound` `Phase.phase_window` |
| [StrictFloors](../Paper/Inverse/PhaseBudget/StrictFloors.lean#L18) | Via II 23.1 · `Phase.first_floor_upper` `Phase.unit_floor_upper` `Phase.strict_below_cap` |
| [ThreeBudgets](../Paper/Inverse/PhaseBudget/ThreeBudgets.lean#L16) | II 23.1 · `Phase.three_phase_budgets` `Phase.phase_budget_examples` |
| [WindowOrders](../Paper/Inverse/PhaseBudget/WindowOrders.lean#L18) | Via II 23.1 · `Phase.physical_witness` `Phase.join_witness` |
| [WitnessInterval](../Paper/Inverse/PhaseBudget/WitnessInterval.lean#L17) | II 23.1 · `Phase.witness_interval` |
| [GateRate](../Paper/Inverse/PhaseRates/GateRate.lean#L16) | II 5.2 · `Phase.unit_program`<br>II 5.3 · `Phase.limiting_switch` |
| [PeriodRate](../Paper/Inverse/PhaseRates/PeriodRate.lean#L16) | Via II 23.1 · `Phase.window_order`<br>II 23.1 · `Phase.period_rate`<br>II 5.2 · `Phase.unit_rate` |
| [CompositePhase](../Paper/Inverse/Phases/CompositePhase.lean#L16) | II 23.1 · `Phase.composite_phase` |
| [GrassTables](../Paper/Inverse/Phases/GrassTables.lean#L14) | Via II 24.1 · `Phase.all_subspaces` `Phase.small_indices`<br>II 24.1 · `Phase.grass_tables` |
| [PhaseTables](../Paper/Inverse/Phases/PhaseTables.lean#L19) | Via II 23.1 · `Phase.Realizes.tables`<br>Via II 24.3 · `Phase.Realizes.tests` `Phase.available_assignment` |
| [SinglePhase](../Paper/Inverse/Phases/SinglePhase.lean#L14) | P338 · `Phase.single_period`<br>P337 · `Phase.product_periods`<br>Via II 23.1 · `Phase.prime_product` |
| [PhaseCharges](../Paper/Inverse/PlateauOrders/PhaseCharges.lean#L17) | II 23.2 · `Plateau.phase_graph_slopes` |
| [SingleReturn](../Paper/Inverse/PlateauOrders/SingleReturn.lean#L16) | II 19.1 · `Program.oriented_tests`<br>II 19.2 · `Program.single_return` |
| [SlopeBudget](../Paper/Inverse/PlateauOrders/SlopeBudget.lean#L17) | II 23.2 · `Plateau.first_orders_slope` |
| [UndirectedPlateau](../Paper/Inverse/PlateauOrders/UndirectedPlateau.lean#L15) | II 23.2 · `Plateau.graph_slope` |
| [PredualSeparation](../Paper/Inverse/PredualMetric/PredualSeparation.lean#L19) | Via II 20.3 · `Tracial.predual_iff`<br>II 20.3 · `Tracial.predual_two` |
| [NormalTraceCriterion](../Paper/Inverse/PredualNorm/NormalTraceCriterion.lean#L18) | II 20.3 · `Tracial.normal_trace_criterion` |
| [PredualFormula](../Paper/Inverse/PredualNorm/PredualFormula.lean#L19) | II 20.3 · `Tracial.TracePairing.formula` `Tracial.predual_separation` |
| [DyadicCutoff](../Paper/Inverse/PrimeBounds/DyadicCutoff.lean#L16) | II 24.3 · `Phase.dyadic_room` |
| [DyadicProduct](../Paper/Inverse/PrimeBounds/DyadicProduct.lean#L16) | II 23.1 · `Phase.cutoff_product` `Phase.first_power` |
| [DyadicTail](../Paper/Inverse/PrimeBounds/DyadicTail.lean#L20) | II 24.3 · `Phase.dyadic_tail` |
| [DiagramOrders](../Paper/Inverse/ProfileExamples/DiagramOrders.lean#L17) | II 26.5 · `Joint.diagram_orders` |
| [ThreeProfiles](../Paper/Inverse/ProfileExamples/ThreeProfiles.lean#L17) | II 26.5 · `Joint.dyadic_orders` `Joint.sparse_orders` `Joint.odd_orders` |
| [CostEndpoints](../Paper/Inverse/Programs/CostEndpoints.lean#L13) | II 17.4 · `Program.cost_endpoints`<br>II 7.2 · `Program.cost_to_table` `Program.table_to_cost` `Program.order_accounting` |
| [CyclicDivision](../Paper/Inverse/Programs/CyclicDivision.lean#L15) | Via II 22.3 · `Program.best_divided_read` `Program.best_divided_build` `Program.strict_division` `Program.limiting_division`<br>II 3.1 · `Program.cyclic_division` |
| [DivisionBuild](../Paper/Inverse/Programs/DivisionBuild.lean#L15) | Via II 3.1 · `Program.compression_count` `Program.embedding_count`<br>II 3.1 · `Program.cycle_cost`<br>Via II 4.2 · `Program.price_divided_build` |
| [DivisionRead](../Paper/Inverse/Programs/DivisionRead.lean#L18) | Via II 3.1 · `Program.cover_charge`<br>II 3.1 · `Program.divided_read`<br>Via II 3.1 · `Program.price_divided_read` |
| [OrderWindow](../Paper/Inverse/Programs/OrderWindow.lean#L18) | Via II 7.2 · `Program.read_cost`<br>Via II 17.4 · `Program.read_bound`<br>Via II 17.2 · `Program.build_bound`<br>Via II 17.4 · `Program.zero_reading`<br>II 17.4 · `Program.read_limiting` `Program.build_limiting` |
| [RankModels](../Paper/Inverse/Programs/RankModels.lean#L16) | P213 · `Program.rank_numerator`<br>Via II 14.2 · `Program.RankModel.zero_cost` `Program.rank_assignment`<br>II 14.2 · `Program.strict_iff_rank` |
| [ReturnList](../Paper/Inverse/Programs/ReturnList.lean#L13) | Via P334 · `Program.eval_minus` `Program.eval_vertex` `Program.eval_factor` `Program.return_numerator`<br>Via II 19.1 · `Program.return_isLeast`<br>II 19.1 · `Program.return_price` `Program.return_strict`<br>II 19.2 · `Program.return_endpoints` `Program.same_gap` |
| [Nonextending](../Paper/Inverse/RankExtent/Nonextending.lean#L17) | II 20.3 · `RankRing.scalar_nonextension` |
| [RankMaximum](../Paper/Inverse/RankExtent/RankMaximum.lean#L13) | II 20.1 · `RankRing.maximum_rk` |
| [SeparableWitness](../Paper/Inverse/RankExtent/SeparableWitness.lean#L16) | II 20.3 · `RankRing.separable_obstruction` |
| [ClockFloor](../Paper/Inverse/RateClock/ClockFloor.lean#L15) | II 27.1 · `Rates.clock_floor` |
| [ClockPrice](../Paper/Inverse/RateClock/ClockPrice.lean#L14) | II 27.1 · `Rates.ladder_price` |
| [LogAtRoot](../Paper/Inverse/RateExample/LogAtRoot.lean#L15) | II 27.1 · `Rates.log_at_root` |
| [PowerAtRoot](../Paper/Inverse/RateExample/PowerAtRoot.lean#L15) | II 27.1 · `Rates.power_at_root` |
| [RateComparison](../Paper/Inverse/RateExample/RateComparison.lean#L18) | II 27.1 · `Rates.root_example` |
| [FullGraph](../Paper/Inverse/RateGraph/FullGraph.lean#L19) | P362 · `Rates.graph_orders` |
| [LevelGraph](../Paper/Inverse/RateGraph/LevelGraph.lean#L17) | Via II 27.1 · `Rates.graph_endpoints` |
| [RatesExist](../Paper/Inverse/RateGraph/RatesExist.lean#L21) | Via II 27.1 · `Rates.power_graph` |
| [ScaleRead](../Paper/Inverse/RateGraph/ScaleRead.lean#L19) | Via P362 · `Rates.graph_read` |
| [ScaleWrite](../Paper/Inverse/RateGraph/ScaleWrite.lean#L19) | Via P362 · `Rates.graph_write` |
| [SlackGraph](../Paper/Inverse/RateGraph/SlackGraph.lean#L20) | II 27.1 · `Rates.joint_law` |
| [StrictGraph](../Paper/Inverse/RateGraph/StrictGraph.lean#L21) | P362 · `Rates.strict_levels` `Rates.strict_cover` |
| [TwoRates](../Paper/Inverse/RateGraph/TwoRates.lean#L19) | II 27.1 · `Rates.two_rates` |
| [ZeroGraph](../Paper/Inverse/RateGraph/ZeroGraph.lean#L19) | P362 · `Rates.graph_missing`<br>Via II 27.1 · `Rates.strict_cost` |
| [UpperGauge](../Paper/Inverse/RateLaw/UpperGauge.lean#L15) | II 27.1 · `Rates.clock_ceiling` |
| [SignalFormula](../Paper/Inverse/RateWriter/SignalFormula.lean#L13) | II 27.1 · `Rates.signal_linear` `Rates.signal_geometric` `Rates.signal_power` |
| [RebuildPanel](../Paper/Inverse/ReaderWriter/RebuildPanel.lean#L20) | Via II 21.1 · `Free.build_panel` |
| [RelabelPanel](../Paper/Inverse/ReaderWriter/RelabelPanel.lean#L20) | Via II 21.1 · `Free.transport_grid` |
| [AttachReader](../Paper/Inverse/Readers/AttachReader.lean#L17) | Via P272 · `Compiler.reader_frame` `Compiler.reader_frame_full` `Compiler.attach_reader` |
| [FullReader](../Paper/Inverse/Readers/FullReader.lean#L16) | Via P272 · `Compiler.install_fits` `Compiler.fill_layout` |
| [ReaderBlocks](../Paper/Inverse/Readers/ReaderBlocks.lean#L17) | Via P140 · `Compiler.Layout.reader_fits`<br>Via P136 · `Compiler.Layout.frame_fits` `Compiler.Layout.base_score`<br>Via P129 · `Compiler.Layout.first_score` `Compiler.Layout.first_left` `Compiler.Layout.first_right` `Compiler.Layout.at_port` `Compiler.Layout.read_full`<br>Via P272 · `Compiler.install_reader` |
| [TrackColumns](../Paper/Inverse/Readout/TrackColumns.lean#L22) | II 17.2 · `Compiler.track_rank` `Compiler.track_mean` |
| [ComputableWeights](../Paper/Inverse/RealWeights/ComputableWeights.lean#L14) | II 28.1 · `Digit.weighted_reading` |
| [CountableScores](../Paper/Inverse/RealWeights/CountableScores.lean#L14) | II 12.1 · `Digit.countable_pairs` |
| [ClockCrossing](../Paper/Inverse/Realization/ClockCrossing.lean#L14) | II 6.3 · `Clock.spectral_crossing` |
| [ClockPath](../Paper/Inverse/Realization/ClockPath.lean#L15) | II 6.3 · `Clock.matrix_path` `Clock.clock_obstruction` |
| [FormCompletion](../Paper/Inverse/Realization/FormCompletion.lean#L13) | Via I 24.1 · `Factor.coordinate_completion`<br>I 24.1 · `Factor.completion` |
| [PathRounding](../Paper/Inverse/Realization/PathRounding.lean#L13) | Via P378 · `Rounding.scalar_ceil`<br>P378 · `Rounding.last_site` `Rounding.carry_path` |
| [PlateauSlope](../Paper/Inverse/Realization/PlateauSlope.lean#L14) | II 23.2 · `Plateau.right_limit`<br>Via II 23.2 · `Plateau.positive_window`<br>II 23.2 · `Plateau.slope_at_plateau` |
| [SlopeMix](../Paper/Inverse/Realization/SlopeMix.lean#L15) | Via II 23.2 · `Plateau.mix_total` `Plateau.mix_expense` `Plateau.small_operator_window` `Plateau.mix_plateau`<br>II 23.2 · `Plateau.secant` |
| [SlopeUpper](../Paper/Inverse/Realization/SlopeUpper.lean#L14) | Via II 23.2 · `Plateau.readings_bdd`<br>Via P344 · `Plateau.readings_exist`<br>Via II 23.2 · `Plateau.full_quotient`<br>Via P344 · `Plateau.repair_bound`<br>P344 · `Plateau.slope_bounds` `Plateau.value_bound` |
| [TraceRounding](../Paper/Inverse/Realization/TraceRounding.lean#L16) | P378 · `Rounding.diagonal_five`<br>II 30.1 · `Rounding.five_effects` |
| [WholeColumn](../Paper/Inverse/Realization/WholeColumn.lean#L16) | II 17.1 · `Gauge.whole_column` |
| [WindowFees](../Paper/Inverse/Realization/WindowFees.lean#L16) | Via P466 · `Plateau.mem_edges`<br>Via P343 · `Plateau.worst_le` `Plateau.le_worst`<br>Via P466 · `Plateau.total_error`<br>Via P344 · `Plateau.nonnegative`<br>P343 · `Plateau.full_fee`<br>Via II 23.2 · `Plateau.full_score` `Plateau.fee_pos`<br>Via P466 · `Plateau.operator_bound`<br>Via II 23.2 · `Plateau.total_le` `Plateau.edge_exists` |
| [ZeroWindowSlope](../Paper/Inverse/Realization/ZeroWindowSlope.lean#L14) | II 23.2 · `Plateau.zero_expense_value` `Plateau.full_expense_value`<br>Via II 23.2 · `Plateau.value_from_secant`<br>II 23.2 · `Plateau.plateau_intercept` `Plateau.finite_right_slope_iff` |
| [BothDirections](../Paper/Inverse/Recovery/BothDirections.lean#L22) | I 21.1 · `Compiler.short_equations_on` `Compiler.short_equations` |
| [GlobalRecovery](../Paper/Inverse/Recovery/GlobalRecovery.lean#L25) | P148 · `Compiler.global_remainder` `Compiler.global_reverse`<br>I 21.1 · `Compiler.global_exact` |
| [RankRecovery](../Paper/Inverse/Recovery/RankRecovery.lean#L21) | I 21.1 · `Compiler.rank_recovery`<br>P147 · `Compiler.rank_sum` |
| [SharpRecovery](../Paper/Inverse/Recovery/SharpRecovery.lean#L25) | II 17.3 · `Compiler.sharp_remainder`<br>Via II 17.3 · `Compiler.sharp_reverse`<br>II 17.3 · `Compiler.sharp_comparison` |
| [RectangularLaws](../Paper/Inverse/RectangularCuts/RectangularLaws.lean#L14) | II 14.1 · `Program.rectangular_add` `Program.rectangular_contract` `Program.rectangular_scale` |
| [RectangularMinimum](../Paper/Inverse/RectangularCuts/RectangularMinimum.lean#L13) | II 14.1 · `Program.rectangular_minimum` |
| [PinBounds](../Paper/Inverse/RectangularPins/PinBounds.lean#L15) | II 20.4 · `RankRing.residual_distance`<br>Via II 20.4 · `RankRing.total_distance` |
| [RationalPin](../Paper/Inverse/RectangularPins/RationalPin.lean#L14) | II 20.4 · `RankRing.rational_support_pin` |
| [SlotEquivalence](../Paper/Inverse/RectangularPins/SlotEquivalence.lean#L16) | II 20.4 · `RankRing.interval_in_factor` |
| [TestBounds](../Paper/Inverse/RectangularPins/TestBounds.lean#L18) | Via II 20.4 · `RankRing.finite_pin_rows` `RankRing.finite_original` `RankRing.evaluate_rank_pin` |
| [AxisRanks](../Paper/Inverse/Repair/AxisRanks.lean#L19) | P140 · `Compiler.Repairs.reader_rank` `Compiler.Repairs.star_rank` |
| [CliqueRepair](../Paper/Inverse/Repair/CliqueRepair.lean#L17) | P136 · `Compiler.repair_clique`<br>P135 · `Compiler.clique_cap`<br>P278 · `Compiler.fill_clique` |
| [CorrectedGrid](../Paper/Inverse/Repair/CorrectedGrid.lean#L22) | Via P140 · `Compiler.Repairs.panel_full`<br>Via P143 · `Compiler.Repairs.panel_near`<br>Via P140 · `Compiler.Repairs.related` |
| [LocalLoss](../Paper/Inverse/Repair/LocalLoss.lean#L19) | P278 · `Compiler.local_repair`<br>Via P136 · `Compiler.reindex_repair` |
| [PartitionChoice](../Paper/Inverse/Repair/PartitionChoice.lean#L19) | Via P136 · `Compiler.Layout.label_fits`<br>P135 · `Compiler.mark_cap`<br>P136 · `Compiler.choose_repairs` `Compiler.Repairs.frame_near` |
| [ExactRegister](../Paper/Inverse/RewardModel/ExactRegister.lean#L16) | II 28.2 · `Payment.reward` |
| [HardComplete](../Paper/Inverse/RewardModel/HardComplete.lean#L15) | Via II 28.2 · `Payment.perfect_slot`<br>II 28.2 · `Payment.perfect_orders` |
| [HardSound](../Paper/Inverse/RewardModel/HardSound.lean#L16) | II 28.2 · `Payment.hard_bound` |
| [FieldMean](../Paper/Inverse/ScalarExtension/FieldMean.lean#L17) | Via II 18.3 · `Factor.field_mean`<br>II 18.1 · `Factor.minimum_mean` |
| [CoordinateScale](../Paper/Inverse/Separable/CoordinateScale.lean#L15) | P311 · `Tracial.flag_trace`<br>Via P316 · `Tracial.flag_gap` |
| [GeneratedFactor](../Paper/Inverse/Separable/GeneratedFactor.lean#L19) | II 20.3 · `Tracial.generated_factor` |
| [SeparableImage](../Paper/Inverse/Separable/SeparableImage.lean#L16) | P316 · `RankRing.subsolution` |
| [SeparableTransfer](../Paper/Inverse/Separable/SeparableTransfer.lean#L17) | II 20.3 · `RankRing.separable_transfer` |
| [TraceContinuum](../Paper/Inverse/Separable/TraceContinuum.lean#L15) | P316 · `Tracial.flag_seed` |
| [SeriesCollapse](../Paper/Inverse/SeriesDegrees/SeriesCollapse.lean#L21) | II 32.4 · `Effective.series_collapse` |
| [SeriesEvaluation](../Paper/Inverse/SeriesDegrees/SeriesEvaluation.lean#L20) | II 32.3 · `Effective.series_evaluation` |
| [UniformGraphSoft](../Paper/Inverse/SeriesDegrees/UniformGraphSoft.lean#L21) | II 32.3 · `Effective.series_soft` |
| [UniformGraphStrict](../Paper/Inverse/SeriesDegrees/UniformGraphStrict.lean#L22) | II 32.3 · `Effective.series_strict` |
| [CostedTable](../Paper/Inverse/SeriesGraph/CostedTable.lean#L15) | Via II 32.1 · `Controller.cubic_prices` |
| [OneGraph](../Paper/Inverse/SeriesGraph/OneGraph.lean#L19) | II 32.1 · `Controller.one_graph` |
| [SeparateReadings](../Paper/Inverse/SeriesGraph/SeparateReadings.lean#L17) | II 32.3 · `Discount.evaluation_graph`<br>II 32.4 · `Discount.criteria_graph` |
| [UniversalReading](../Paper/Inverse/SeriesGraph/UniversalReading.lean#L15) | P400 · `Discount.universal_reading` |
| [UniversalSeries](../Paper/Inverse/SeriesGraph/UniversalSeries.lean#L19) | II 32.1 · `Controller.universal_series` |
| [SharedCost](../Paper/Inverse/Shared/SharedCost.lean#L16) | II 4.2 · `Program.translated_rate`<br>Via II 4.2 · `Program.translated_cost`<br>II 4.2 · `Program.shared_cost` |
| [FrameWrite](../Paper/Inverse/SharedFrame/FrameWrite.lean#L21) | II 21.1 · `Free.Frame.write` |
| [FreshFrame](../Paper/Inverse/SharedFrame/FreshFrame.lean#L20) | Via II 21.2 · `Free.Frame.private_at` |
| [GlobalCap](../Paper/Inverse/SharedScore/GlobalCap.lean#L23) | P141 · `Compiler.global_account`<br>Via I 21.1 · `Compiler.global_order_cap`<br>I 21.1 · `Compiler.global_cap` |
| [GlobalPrice](../Paper/Inverse/SharedScore/GlobalPrice.lean#L26) | I 21.1 · `Compiler.global_threshold`<br>Via I 21.1 · `Compiler.global_price` |
| [GlobalWitness](../Paper/Inverse/SharedScore/GlobalWitness.lean#L25) | Via I 12.2 · `Compiler.global_irrefl`<br>I 21.1 · `Compiler.global_simple`<br>P134 · `Compiler.global_realize`<br>Via I 21.1 · `Compiler.global_bound` |
| [GateLength](../Paper/Inverse/Shortening/GateLength.lean#L14) | P262 · `Short.length_bound`<br>Via P166 · `Short.one_product`<br>II 14.2 · `Short.row_identity` |
| [ShortModels](../Paper/Inverse/Shortening/ShortModels.lean#L16) | Via II 17.2 · `Short.strict_best` `Short.same_rank` |
| [Shortening](../Paper/Inverse/Shortening/Shortening.lean#L16) | II 14.2 · `Short.short_size` `Short.shortening` |
| [ExactSigns](../Paper/Inverse/SignRepair/ExactSigns.lean#L14) | II 25.1 · `Pauli.exact_signs` |
| [PermutationTrace](../Paper/Inverse/SignedAverages/PermutationTrace.lean#L13) | P311 · `Tracial.perm_entry_sum` |
| [SignConjugation](../Paper/Inverse/SignedAverages/SignConjugation.lean#L14) | P311 · `Tracial.signed_conjugation` |
| [SignedVariance](../Paper/Inverse/SignedAverages/SignedVariance.lean#L14) | II 20.1 · `Tracial.signed_variance` |
| [TraceCross](../Paper/Inverse/SignedAverages/TraceCross.lean#L13) | Via II 20.1 · `Tracial.commutator_term` `Tracial.scalar_cross` |
| [FactorSandwich](../Paper/Inverse/SimultaneousTests/FactorSandwich.lean#L19) | II 22.1 · `Simultaneous.product_costs` `Simultaneous.limiting_value` |
| [SimultaneousGraph](../Paper/Inverse/SimultaneousTests/SimultaneousGraph.lean#L16) | II 22.1 · `Simultaneous.simultaneous_graph` |
| [LimitingCoefficients](../Paper/Inverse/SoftFields/LimitingCoefficients.lean#L14) | II 18.3 · `Program.limiting_invariant` |
| [JointReward](../Paper/Inverse/SoftRegisters/JointReward.lean#L17) | II 31.2 · `Payment.rational_reward` |
| [RationalReward](../Paper/Inverse/SoftRegisters/RationalReward.lean#L15) | II 31.2 · `Payment.rational_payment` |
| [RealAnswers](../Paper/Inverse/SoftReward/RealAnswers.lean#L16) | II 31.2 · `Payment.rational_answers` |
| [UpperProgram](../Paper/Inverse/StackClock/UpperProgram.lean#L17) | Via P369 · `Controller.upper_with_mean` `Controller.program_upper` |
| [BoundComputes](../Paper/Inverse/StrictBudget/BoundComputes.lean#L16) | Via P391 · `Effective.bound_computes`<br>P391 · `Effective.unbounded_strict_cost` `Effective.finite_strict_order` `Effective.strict_orders_frequent` |
| [DegreeBarrier](../Paper/Inverse/StrictBudget/DegreeBarrier.lean#L16) | P391 · `Effective.degree_barrier` |
| [StrictApproximation](../Paper/Inverse/StrictBudget/StrictApproximation.lean#L16) | Via P391 · `Effective.cap_accuracy`<br>P391 · `Effective.reads_from_order` |
| [ArithmeticSwitch](../Paper/Inverse/Switches/ArithmeticSwitch.lean#L15) | Via II 5.1 · `Program.arithmetic_best`<br>II 24.3 · `Program.arithmetic_free`<br>II 5.1 · `Program.arithmetic_switch` |
| [LimitSwitch](../Paper/Inverse/Switches/LimitSwitch.lean#L20) | II 5.3 · `Program.limit_switch_price`<br>Via II 31.1 · `Program.limit_switch_best`<br>Via II 5.3 · `Program.limit_switch_vanishes` `Program.limit_switch_values` |
| [RepairFormula](../Paper/Inverse/TerminalValues/RepairFormula.lean#L23) | II 21.2 · `Free.terminal_formula` |
| [TerminalLimit](../Paper/Inverse/TerminalValues/TerminalLimit.lean#L27) | II 21.2 · `Free.terminal_limit` |
| [TerminalMaximum](../Paper/Inverse/TerminalValues/TerminalMaximum.lean#L25) | II 21.2 · `Free.Terminals.ideal_value` |
| [TerminalOrder](../Paper/Inverse/TerminalValues/TerminalOrder.lean#L24) | II 21.2 · `Free.terminal_order` |
| [EndArcs](../Paper/Inverse/Tests/EndArcs.lean#L19) | P272 · `Compiler.signs_obey` |
| [FourAxes](../Paper/Inverse/Tests/FourAxes.lean#L19) | P130 · `Compiler.copy_obey` |
| [GraphColumns](../Paper/Inverse/Tests/GraphColumns.lean#L23) | Via P272 · `Compiler.satisfies_contacts` `Compiler.all_contacts`<br>P272 · `Compiler.graph_columns`<br>II 15.2 · `Compiler.graph_witness` |
| [PrivateFrames](../Paper/Inverse/Tests/PrivateFrames.lean#L17) | Via P272 · `Compiler.test_edges` `Compiler.fill_control` |
| [RunArcs](../Paper/Inverse/Tests/RunArcs.lean#L20) | P271 · `Compiler.transported_step`<br>Via P272 · `Compiler.fixed_step` `Compiler.arc_obey`<br>P272 · `Compiler.path_obey` |
| [ThreeAxes](../Paper/Inverse/Tests/ThreeAxes.lean#L18) | P129 · `Compiler.triangle_obey` |
| [FreeQuota](../Paper/Inverse/ThresholdWriter/FreeQuota.lean#L19) | Via II 22.1 · `Minimum.extra_vertices`<br>Via II 22.3 · `Minimum.extra_endpoints` |
| [SameWriter](../Paper/Inverse/ThresholdWriter/SameWriter.lean#L17) | II 22.1 · `Minimum.same_writer` |
| [ShiftedCompiler](../Paper/Inverse/ThresholdWriter/ShiftedCompiler.lean#L16) | Via II 22.1 · `Minimum.shifted_writer` |
| [FactorRun](../Paper/Inverse/Timetable/FactorRun.lean#L19) | Via II 32.1 · `Controller.factor_run` |
| [MatrixRun](../Paper/Inverse/Timetable/MatrixRun.lean#L19) | Via P369 · `Controller.matrix_run` |
| [PrintedProgram](../Paper/Inverse/Timetable/PrintedProgram.lean#L18) | Via P369 · `Controller.printed_upper` |
| [SeriesPrice](../Paper/Inverse/Timetable/SeriesPrice.lean#L21) | P369 · `Controller.printed_exact`<br>Via II 32.1 · `Controller.printed_limit` |
| [DiffuseTrace](../Paper/Inverse/TraceAlgebra/DiffuseTrace.lean#L16) | Via II 20.1 · `Tracial.prescribed_rank`<br>Via P311 · `Tracial.approaching_rank`<br>Via II 20.1 · `Tracial.projection_trace`<br>II 20.1 · `Tracial.finite_isometry` |
| [MeanTrace](../Paper/Inverse/TraceAlgebra/MeanTrace.lean#L18) | Via I 12.2 · `Tracial.column_energy` `Tracial.mean_bound`<br>Via II 20.5 · `Tracial.mean_norm`<br>Via I 12.2 · `Tracial.mean_sub`<br>Via P311 · `Tracial.mean_projection`<br>Via II 20.5 · `Tracial.null.mean_limit` |
| [PermutationSum](../Paper/Inverse/TraceAlgebra/PermutationSum.lean#L15) | P311 · `Tracial.sum_zero`<br>Via P311 · `Tracial.exists_negative` `Tracial.hs_displacement`<br>P311 · `Tracial.traceless_witness` |
| [ProductLifts](../Paper/Inverse/TraceAlgebra/ProductLifts.lean#L12) | P307 · `Tracial.unitary_lift`<br>Via II 20.5 · `Tracial.hermitian_lift`<br>P167 · `Tracial.projection_lift`<br>Via II 19.4 · `Tracial.unitary_tuple`<br>Via II 20.1 · `Tracial.unitary_image` |
| [ProductModels](../Paper/Inverse/TraceAlgebra/ProductModels.lean#L13) | Via II 20.1 · `Tracial.positive_trace` `Tracial.Supports.trace_nonneg` `Tracial.Supports.zero_of_trace` `Tracial.support_zero` `Tracial.tau_zero`<br>II 20.1 · `Tracial.equations_iff` |
| [QuotientSupport](../Paper/Inverse/TraceAlgebra/QuotientSupport.lean#L14) | Via II 22.1 · `Tracial.Supports.le` `Tracial.Supports.unique`<br>Via P309 · `Tracial.projection_image`<br>Via II 19.4 · `Tracial.image_fix` `Tracial.support_iff`<br>Via P167 · `Tracial.trace_square_limit`<br>P167 · `Tracial.faithful` `Tracial.rank_limit` |
| [ScalarCenter](../Paper/Inverse/TraceAlgebra/ScalarCenter.lean#L16) | P311 · `Tracial.centered_commutator`<br>Via II 20.1 · `Tracial.central_deviation` `Tracial.center` |
| [Signs](../Paper/Inverse/TraceAlgebra/Signs.lean#L20) | Via P311 · `Tracial.sign_star` `Tracial.sign_unitary` `Tracial.signs_cancel`<br>P311 · `Tracial.sign_average` |
| [SupportFormula](../Paper/Inverse/TraceAlgebra/SupportFormula.lean#L14) | P167 · `Tracial.total_trace`<br>II 19.4 · `Tracial.support_representatives` `Tracial.support_formula` |
| [TraceClass](../Paper/Inverse/TraceAlgebra/TraceClass.lean#L14) | Via II 20.5 · `Tracial.mean_converges` `Tracial.tau_limit`<br>Via II 20.1 · `Tracial.tau_add` `Tracial.tau_cyclic`<br>Via I 12.2 · `Tracial.scalar_limit` |
| [TraceIdeal](../Paper/Inverse/TraceAlgebra/TraceIdeal.lean#L16) | Via II 20.5 · `Tracial.bounded_norm`<br>Via I 12.2 · `Tracial.null_zero` `Tracial.null.add` `Tracial.null.adjoint` `Tracial.null.left` `Tracial.null.right`<br>Via P167 · `Tracial.quotient_eq`<br>P305 · `Tracial.quotient_zero`<br>Via I 12.2 · `Tracial.quotient_out` `Tracial.quotient_onto` `Tracial.quotient_star` |
| [TraceProduct](../Paper/Inverse/TraceAlgebra/TraceProduct.lean#L12) | Via II 19.4 · `Tracial.polynomial_image` `Tracial.evaluate_at` |
| [TraceRoundingLemmas](../Paper/Inverse/TraceAlgebra/TraceRoundingLemmas.lean#L16) | Via P167 · `Tracial.round_half` `Tracial.resolve_hs` `Tracial.round_selfadjoint`<br>Via P307 · `Tracial.round_unitary` |
| [IntervalGate](../Paper/Inverse/TraceGate/IntervalGate.lean#L13) | II 20.4 · `RankRing.interval_gate` |
| [EqualOnProjections](../Paper/Inverse/TraceNormalization/EqualOnProjections.lean#L16) | Via II 20.5 · `RankRing.scalar_rank_limit`<br>Via II 20.3 · `RankRing.projection_rank` `RankRing.projection_means` |
| [MetricRepresentatives](../Paper/Inverse/TraceNormalization/MetricRepresentatives.lean#L14) | Via II 20.3 · `RankRing.cross_trace` `RankRing.injective_metric`<br>II 20.3 · `RankRing.metric_scale`<br>Via II 20.3 · `RankRing.metric_scalar` |
| [NormalizedEmbedding](../Paper/Inverse/TraceNormalization/NormalizedEmbedding.lean#L15) | Via II 20.3 · `RankRing.embedding_from_rows`<br>II 20.3 · `RankRing.normalize_embedding` |
| [SourceMeans](../Paper/Inverse/TraceNormalization/SourceMeans.lean#L15) | Via II 20.3 · `RankRing.mean_adj` `RankRing.mean_scale` `RankRing.source_mean_functional` `RankRing.source_mean_properties` |
| [TraceLimitsRank](../Paper/Inverse/TraceNormalization/TraceLimitsRank.lean#L17) | Via II 20.3 · `RankRing.controlled_mean_limit` `RankRing.controlled_null_mean` `RankRing.controlled_mean_congr` `RankRing.hs_mean_re`<br>II 20.3 · `RankRing.controlled_negligible` |
| [TracePreserved](../Paper/Inverse/TraceNormalization/TracePreserved.lean#L16) | II 20.3 · `RankRing.oriented_trace` |
| [LiftUpper](../Paper/Inverse/TracePacking/LiftUpper.lean#L18) | P309 · `Free.packed_upper` |
| [ProductOptimum](../Paper/Inverse/TracePacking/ProductOptimum.lean#L18) | II 21.2 · `Free.product_maximum` |
| [SlowOptimal](../Paper/Inverse/TracePacking/SlowOptimal.lean#L19) | Via P309 · `Free.slowly_maximizing` |
| [TotalLift](../Paper/Inverse/TracePacking/TotalLift.lean#L19) | Via P309 · `Free.lifted_overlap` `Free.lifted_error` |
| [TraceVanishing](../Paper/Inverse/TracePacking/TraceVanishing.lean#L20) | Via P309 · `Free.score_limit` `Free.vanishing_pair` |
| [TracialImage](../Paper/Inverse/TracePacking/TracialImage.lean#L17) | P309 · `Free.packed_witness` |
| [LinearCounter](../Paper/Inverse/TracePadding/LinearCounter.lean#L14) | II 19.1 · `Program.linear_counter` |
| [SlowSpectra](../Paper/Inverse/TracePadding/SlowSpectra.lean#L15) | II 19.3 · `Program.slow_spectra` |
| [FiveAssertions](../Paper/Inverse/Transfer/FiveAssertions.lean#L14) | II 20.3 · `RankRing.five_equivalent` |
| [GraphTransfer](../Paper/Inverse/Transfer/GraphTransfer.lean#L16) | P315 · `RankRing.graph_transfer` |
| [PolynomialMap](../Paper/Inverse/Transfer/PolynomialMap.lean#L16) | Via II 20.3 · `RankRing.source_value` `RankRing.source_transfer` |
| [RankFailure](../Paper/Inverse/Transfer/RankFailure.lean#L14) | P316 · `RankRing.source_fails` |
| [RankTarget](../Paper/Inverse/Transfer/RankTarget.lean#L13) | Via P316 · `RankRing.transfer_by_map` |
| [RejectGraphs](../Paper/Inverse/Transfer/RejectGraphs.lean#L14) | Via II 20.3 · `RankRing.graphs_fail` |
| [RejectModels](../Paper/Inverse/Transfer/RejectModels.lean#L15) | Via II 20.3 · `RankRing.three_obstructions` |
| [SeparableFailure](../Paper/Inverse/Transfer/SeparableFailure.lean#L15) | Via II 20.3 · `RankRing.separable_fails` |
| [SeparationWitness](../Paper/Inverse/Transfer/SeparationWitness.lean#L19) | Via II 20.3 · `RankRing.first_hs`<br>II 20.3 · `RankRing.first_no_rank`<br>Via P316 · `RankRing.models_fail` |
| [TransferResult](../Paper/Inverse/Transfer/TransferResult.lean#L13) | II 20.3 · `RankRing.universal_transfer` |
| [CapFormula](../Paper/Inverse/Window/CapFormula.lean#L22) | P275 · `Compiler.control_sum`<br>Via II 17.2 · `Compiler.light_account`<br>Via P358 · `Compiler.sharp_account`<br>Via I 21.1 · `Compiler.score_ceiling`<br>Via P287 · `Compiler.score_saturation` |
| [FullScore](../Paper/Inverse/Window/FullScore.lean#L22) | Via P287 · `Compiler.no_large_values`<br>P287 · `Compiler.full_threshold`<br>P274 · `Compiler.light_threshold`<br>P358 · `Compiler.no_control_loss` |
| [PrivateCap](../Paper/Inverse/Window/PrivateCap.lean#L23) | P140 · `Compiler.substitute_loss` `Compiler.trial_rank` `Compiler.data_rank` |
| [SmallWindow](../Paper/Inverse/Window/SmallWindow.lean#L21) | Via P287 · `Compiler.sharp_order_cap`<br>P287 · `Compiler.sharp_cap`<br>Via II 17.2 · `Compiler.light_cap` |
| [CubicConstants](../Paper/Inverse/WorkedValues/CubicConstants.lean#L14) | II 8.1 · `Cubic.recorded_transfer` |

</details>

<details>
<summary>Volume III · 833 theorems</summary>

| Source | Declarations and uses |
| --- | --- |
| [AffineSupport](../Paper/Bounds/AffineReadings/AffineSupport.lean#L16) | Via III 5.1 · `Bounds.Reduction.extend_affine`<br>III 5.1 · `Bounds.Reduction.real_affine_support` `Bounds.Reduction.complex_affine_support` |
| [AlgebraicCompression](../Paper/Bounds/AlgebraicFrames/AlgebraicCompression.lean#L19) | III 3.1 · `Bounds.AlgFrame.algebraic_witness` `Bounds.AlgFrame.algebraic_common_frames` |
| [ContractionSigns](../Paper/Bounds/AnchorLength/ContractionSigns.lean#L15) | III 22.2 · `Bounds.Anchor.contraction_signs` |
| [FramePrice](../Paper/Bounds/AnchorLength/FramePrice.lean#L20) | III 22.3 · `Bounds.Anchor.Represents.anchor_penalty` `Bounds.Anchor.bounded_profiles` |
| [JointErrors](../Paper/Bounds/AnchorLength/JointErrors.lean#L15) | III 22.2 · `Bounds.Anchor.both_error_models` |
| [LengthMinima](../Paper/Bounds/AnchorLength/LengthMinima.lean#L14) | III 22.2 · `Bounds.Anchor.relative_minima` |
| [OrderEnclosures](../Paper/Bounds/AnchorLength/OrderEnclosures.lean#L15) | Via III 22.2 · `Bounds.Anchor.small_error` `Bounds.Anchor.large_error` |
| [AnchorScale](../Paper/Bounds/Anchors/AnchorScale.lean#L20) | III 22.1 · `Bounds.Anchor.labels_simplex` |
| [BuildPoints](../Paper/Bounds/Anchors/BuildPoints.lean#L15) | III 22.2 · `Bounds.Anchor.build_points` |
| [EveryPair](../Paper/Bounds/Anchors/EveryPair.lean#L20) | Via III 22.1 · `Bounds.Anchor.aspect_input` |
| [ExactSubtraction](../Paper/Bounds/Anchors/ExactSubtraction.lean#L14) | Via III 22.2 · `Bounds.Anchor.minimum_shift`<br>III 22.2 · `Bounds.Anchor.exact_subtraction` |
| [FlatLabels](../Paper/Bounds/Anchors/FlatLabels.lean#L20) | III 22.1 · `Bounds.Anchor.flat_labels` |
| [GramEquivalence](../Paper/Bounds/Anchors/GramEquivalence.lean#L17) | Via III 22.2 · `Bounds.Anchor.scaled_test` `Bounds.Anchor.point_to_gram` `Bounds.Anchor.gram_to_point`<br>III 22.2 · `Bounds.Anchor.orders_iff` |
| [JointConversion](../Paper/Bounds/Anchors/JointConversion.lean#L20) | III 22.1 · `Bounds.Anchor.joint_conversion` |
| [LabelChart](../Paper/Bounds/Anchors/LabelChart.lean#L20) | P533 · `Bounds.Anchor.anchor_pair` `Bounds.Anchor.anchor_data` |
| [LabelSystem](../Paper/Bounds/Anchors/LabelSystem.lean#L17) | III 22.1 · `Bounds.Anchor.label_system` |
| [ReadPoints](../Paper/Bounds/Anchors/ReadPoints.lean#L14) | III 22.2 · `Bounds.Anchor.read_points` |
| [AlgElimination](../Paper/Bounds/Arithmetic/AlgElimination.lean#L17) | Via III 14.3 · `Bounds.Spectral.alg_row` `Bounds.Spectral.alg_factor` `Bounds.Spectral.alg_frame` |
| [AlgTable](../Paper/Bounds/Arithmetic/AlgTable.lean#L19) | III 14.3 · `Bounds.Spectral.alg_ratio` `Bounds.Spectral.alg_input`<br>Via III 14.3 · `Bounds.Spectral.alg_bounded` `Bounds.Spectral.alg_unit` |
| [HeightFamilies](../Paper/Bounds/Arithmetic/HeightFamilies.lean#L36) | Via III 14.3 · `Bounds.Spectral.alg_nonempty` `Bounds.Spectral.alg_positive` `Bounds.Spectral.alg_zero_mass` |
| [HeightLaw](../Paper/Bounds/Arithmetic/HeightLaw.lean#L19) | III 14.3 · `Bounds.Spectral.rational_price` `Bounds.Spectral.algebraic_price` `Bounds.Spectral.rational_price_floor` `Bounds.Spectral.algebraic_price_floor` |
| [MaskBound](../Paper/Bounds/Arithmetic/MaskBound.lean#L17) | Via P476 · `Bounds.Spectral.pair_sum`<br>P477 · `Bounds.Spectral.mask_bound` `Bounds.Spectral.mask_shift` |
| [MaskCorrection](../Paper/Bounds/Arithmetic/MaskCorrection.lean#L17) | P477 · `Bounds.Spectral.clean_field` `Bounds.Spectral.clean_diagonal` `Bounds.Spectral.clean_edges`<br>P476 · `Bounds.Spectral.clean_high` |
| [PriceLimits](../Paper/Bounds/Arithmetic/PriceLimits.lean#L14) | III 14.3 · `Bounds.Spectral.algebraic_readings` `Bounds.Spectral.price_liminf` `Bounds.Spectral.rational_price_liminf` `Bounds.Spectral.algebraic_price_liminf` |
| [RealAlgField](../Paper/Bounds/Arithmetic/RealAlgField.lean#L20) | Via III 14.3 · `Bounds.Spectral.RealAlg.rational` `Bounds.Spectral.RealAlg.conj` `Bounds.Spectral.RealAlg.mul` `Bounds.Spectral.RealAlg.sub` `Bounds.Spectral.RealAlg.inv` `Bounds.Spectral.RealAlg.root` `Bounds.Spectral.RealAlg.product` `Bounds.Spectral.stack_algebraic` |
| [SharpShift](../Paper/Bounds/Arithmetic/SharpShift.lean#L17) | III 13.2 · `Bounds.Spectral.normalized_cap` `Bounds.Spectral.normalized_cost` `Bounds.Spectral.cap_attained` |
| [BridgeBounds](../Paper/Bounds/Bridge/BridgeBounds.lean#L19) | Via III 21.1 · `Bounds.Bridge.input_gram`<br>III 21.1 · `Bounds.Bridge.common_bounds` `Bounds.Bridge.common_scale` |
| [FixedDistance](../Paper/Bounds/Bridge/FixedDistance.lean#L16) | III 21.2 · `Bounds.Port.fixed_distance` |
| [FreeLabels](../Paper/Bounds/Bridge/FreeLabels.lean#L15) | III 21.1 · `Bounds.Bridge.arbitrary_labels` |
| [LowerGram](../Paper/Bounds/Bridge/LowerGram.lean#L14) | Via P529 · `Bounds.Bridge.read_gram`<br>P529 · `Bounds.Bridge.read_orders` |
| [PortGraph](../Paper/Bounds/Bridge/PortGraph.lean#L19) | Via III 21.2 · `Bounds.Port.soft_degree` `Bounds.Port.matched_positive` |
| [ReservePoints](../Paper/Bounds/Bridge/ReservePoints.lean#L16) | III 21.1 · `Bounds.Bridge.original_points` |
| [TraceCost](../Paper/Bounds/Bridge/TraceCost.lean#L20) | III 21.2 · `Bounds.Port.scalar_lower` `Bounds.Port.scalar_upper` |
| [UpperPoints](../Paper/Bounds/Bridge/UpperPoints.lean#L16) | P529 · `Bounds.Bridge.raise_orders` |
| [WeightedMetric](../Paper/Bounds/Bridge/WeightedMetric.lean#L21) | III 21.2 · `Bounds.Port.weighted_metric` |
| [CalibratedRead](../Paper/Bounds/Calibration/CalibratedRead.lean#L20) | P490 · `Bounds.Panels.calibrated_read` |
| [CalibratedWrite](../Paper/Bounds/Calibration/CalibratedWrite.lean#L19) | P490 · `Bounds.Panels.calibrated_write` |
| [AlgebraicRows](../Paper/Bounds/CertifiedFrames/AlgebraicRows.lean#L14) | Via III 11.1 · `Bounds.FrameCode.ready` `Bounds.FrameCode.from_trial`<br>III 11.1 · `Bounds.FrameCode.from_input` |
| [AlgebraicTable](../Paper/Bounds/CertifiedFrames/AlgebraicTable.lean#L16) | III 11.1 · `Bounds.FrameCode.algebraic_table` |
| [FullSearch](../Paper/Bounds/CertifiedFrames/FullSearch.lean#L14) | Via III 11.1 · `Bounds.FrameCode.full_path` `Bounds.FrameCode.sweep_sound` |
| [PivotResult](../Paper/Bounds/CertifiedFrames/PivotResult.lean#L15) | Via III 11.1 · `Bounds.FrameCode.no_pivot` `Bounds.FrameCode.pivot_result` `Bounds.FrameCode.root_square` `Bounds.FrameCode.normalized_real` |
| [RowStack](../Paper/Bounds/CertifiedFrames/RowStack.lean#L15) | Via III 11.1 · `Bounds.FrameCode.prepend_records` `Bounds.FrameCode.prepend_algebraic` `Bounds.FrameCode.prepend_recovers` |
| [ApplyBudget](../Paper/Bounds/ChargedPacking/ApplyBudget.lean#L25) | Via P510 · `Bounds.Budget.apply_budget` |
| [PositivePacking](../Paper/Bounds/ChargedPacking/PositivePacking.lean#L24) | P510 · `Bounds.Budget.positive_packing` |
| [ExactFill](../Paper/Bounds/ColumnPlacement/ExactFill.lean#L14) | III 15.3 · `Bounds.Capacity.exact_fill` |
| [PackedColumns](../Paper/Bounds/ColumnPlacement/PackedColumns.lean#L15) | Via III 15.3 · `Bounds.Capacity.packed_columns` |
| [SoftFill](../Paper/Bounds/ColumnPlacement/SoftFill.lean#L14) | III 15.3 · `Bounds.Capacity.soft_fill` |
| [CompletionCriterion](../Paper/Bounds/CompleteGrams/CompletionCriterion.lean#L14) | III 2.1 · `Bounds.Reduction.joint_completion` `Bounds.Reduction.no_triangle_completion` |
| [LostPhase](../Paper/Bounds/CompleteGrams/LostPhase.lean#L13) | III 2.1 · `Bounds.phase_flip` `Bounds.lost_phase` |
| [LocalSmithExistence](../Paper/Bounds/CompleteSmith/LocalSmithExistence.lean#L13) | Via III 11.1 · `Bounds.LocalIndex.depths_unchanged`<br>III 11.1 · `Bounds.LocalIndex.local_smith` |
| [OrthogonalApproximation](../Paper/Bounds/Congruence/OrthogonalApproximation.lean#L14) | III 15.4 · `Bounds.Congruence.orthogonal_approximation` |
| [ApproxLetters](../Paper/Bounds/CongruenceSeries/ApproxLetters.lean#L17) | Via P494 · `Bounds.Capacity.closed_energy`<br>P494 · `Bounds.Capacity.local_energy` |
| [LocalLimit](../Paper/Bounds/CongruenceSeries/LocalLimit.lean#L15) | III 15.1 · `Bounds.Capacity.transfer_mass` |
| [ReadDiagram](../Paper/Bounds/Diagram/ReadDiagram.lean#L18) | P490 · `Bounds.Panels.read_diagram` |
| [WriteDiagram](../Paper/Bounds/Diagram/WriteDiagram.lean#L19) | P490 · `Bounds.Panels.write_diagram` |
| [PrescribedWidths](../Paper/Bounds/DoubleWidths/PrescribedWidths.lean#L15) | III 13.2 · `Bounds.Spectral.prescribed_widths` |
| [AxisBasis](../Paper/Bounds/EdgeCapacity/AxisBasis.lean#L16) | III 15.1 · `Bounds.Capacity.basis_of_fixed` `Bounds.Capacity.mask_basis` `Bounds.Capacity.equal_contribution` `Bounds.Capacity.scaled_axis_basis` |
| [DecodeCompression](../Paper/Bounds/EdgeCapacity/DecodeCompression.lean#L19) | III 15.1 · `Bounds.Capacity.decode_at_order`<br>P490 · `Bounds.Capacity.decode_compression` |
| [DirectRead](../Paper/Bounds/EdgeCapacity/DirectRead.lean#L14) | III 15.1 · `Bounds.Capacity.axes_from_left` `Bounds.Capacity.read_at_order` |
| [PivotAxis](../Paper/Bounds/EdgeCapacity/PivotAxis.lean#L15) | III 15.1 · `Bounds.Capacity.left_contribution` `Bounds.Capacity.pivot_gram` `Bounds.Capacity.pivot_basis` |
| [RealizeLocal](../Paper/Bounds/EdgeCapacity/RealizeLocal.lean#L18) | Via P492 · `Bounds.Capacity.local_measure`<br>P492 · `Bounds.Capacity.realize_local` |
| [RealizeStrict](../Paper/Bounds/EdgeCapacity/RealizeStrict.lean#L18) | Via P492 · `Bounds.Capacity.strict_measure`<br>P492 · `Bounds.Capacity.realize_strict` |
| [VisibleAmp](../Paper/Bounds/EdgeCapacity/VisibleAmp.lean#L17) | Via P492 · `Bounds.Capacity.realize_pair` |
| [BlockNormalize](../Paper/Bounds/EdgeCorrection/BlockNormalize.lean#L16) | Via III 13.2 · `Bounds.Spectral.cell_compress` `Bounds.Spectral.block_compress` `Bounds.Spectral.block_normalize` `Bounds.Spectral.block_offdiag` |
| [CorrectedGram](../Paper/Bounds/EdgeCorrection/CorrectedGram.lean#L16) | Via III 13.2 · `Bounds.Spectral.corrected_positive` `Bounds.Spectral.corrected_diagonal` `Bounds.Spectral.corrected_edges` |
| [CorrectionSum](../Paper/Bounds/EdgeCorrection/CorrectionSum.lean#L17) | P476 · `Bounds.Spectral.block_positive` `Bounds.Spectral.block_norm_bound` |
| [CorrectionTrace](../Paper/Bounds/EdgeCorrection/CorrectionTrace.lean#L15) | Via P476 · `Bounds.Spectral.mask_trace_zero` `Bounds.Spectral.roots_trace`<br>P476 · `Bounds.Spectral.addition_trace_bound` |
| [DirectionalRoot](../Paper/Bounds/EdgeCorrection/DirectionalRoot.lean#L16) | Via P476 · `Bounds.Spectral.cells_disjoint`<br>Via III 13.2 · `Bounds.Spectral.row_sides`<br>Via P476 · `Bounds.Spectral.directed_zero`<br>Via III 13.2 · `Bounds.Spectral.roots_commute`<br>Via P476 · `Bounds.Spectral.roots_positive` `Bounds.Spectral.roots_le` |
| [EdgePairLaw](../Paper/Bounds/EdgeCorrection/EdgePairLaw.lean#L15) | III 13.2 · `Bounds.Spectral.edge_pair` |
| [HighCut](../Paper/Bounds/EdgeCorrection/HighCut.lean#L16) | Via P476 · `Bounds.Spectral.cut_contraction`<br>P476 · `Bounds.Spectral.high_degree`<br>Via P476 · `Bounds.Spectral.rank_sum_le`<br>Via P487 · `Bounds.Spectral.trace_above` |
| [NormalizedAddition](../Paper/Bounds/EdgeCorrection/NormalizedAddition.lean#L17) | III 13.2 · `Bounds.Spectral.edgewise_reconstruction` `Bounds.Spectral.edgewise_graph` |
| [OrientationSum](../Paper/Bounds/EdgeCorrection/OrientationSum.lean#L17) | Via III 13.2 · `Bounds.Spectral.edge_number_eq`<br>III 13.2 · `Bounds.Spectral.oriented_sum` |
| [TraceCut](../Paper/Bounds/EdgeCorrection/TraceCut.lean#L15) | P476 · `Bounds.Spectral.high_trace`<br>Via III 13.2 · `Bounds.Spectral.almost_gram` |
| [CapacityPrice](../Paper/Bounds/EdgeValue/CapacityPrice.lean#L20) | Via III 15.5 · `Bounds.Capacity.Schedule.included_iff` `Bounds.Capacity.Schedule.term` |
| [DiminishingCost](../Paper/Bounds/EdgeValue/DiminishingCost.lean#L19) | Via P496 · `Bounds.Capacity.coordinate_window`<br>P496 · `Bounds.Capacity.bounded_approach_iff`<br>III 15.5 · `Bounds.Capacity.fee_growth` |
| [EdgePrice](../Paper/Bounds/EdgeValue/EdgePrice.lean#L16) | III 15.5 · `Bounds.Capacity.edge_price` |
| [PriceComparison](../Paper/Bounds/EdgeValue/PriceComparison.lean#L18) | Via III 15.5 · `Bounds.Capacity.squeeze_price`<br>III 15.5 · `Bounds.Capacity.price_comparison` |
| [PriceCriterion](../Paper/Bounds/EdgeValue/PriceCriterion.lean#L16) | III 15.5 · `Bounds.Capacity.price_criterion` |
| [CapacityComparison](../Paper/Bounds/EndpointTest/CapacityComparison.lean#L15) | III 15.1 · `Bounds.Capacity.capacity_comparison` |
| [LowerMoney](../Paper/Bounds/EndpointTest/LowerMoney.lean#L16) | P494 · `Bounds.Capacity.lower_rank` |
| [RankComparison](../Paper/Bounds/EndpointTest/RankComparison.lean#L16) | III 15.1 · `Bounds.Capacity.rank_comparison` |
| [SmallTrace](../Paper/Bounds/EndpointTest/SmallTrace.lean#L19) | P487 · `Bounds.Capacity.count_small_positive` `Bounds.Capacity.small_trace_large_rank` |
| [SoftPrice](../Paper/Bounds/EndpointTest/SoftPrice.lean#L19) | Via P494 · `Bounds.Capacity.fill_energy` `Bounds.Capacity.soft_mass_bound` |
| [SpectralRatio](../Paper/Bounds/EndpointTest/SpectralRatio.lean#L17) | P494 · `Bounds.Capacity.trace_barrier` `Bounds.Capacity.recover_soft` |
| [TraceComparison](../Paper/Bounds/EndpointTest/TraceComparison.lean#L16) | Via P496 · `Bounds.Capacity.trace_nonnegative`<br>P494 · `Bounds.Capacity.soft_trace`<br>III 15.1 · `Bounds.Capacity.trace_comparison` |
| [UpperMoney](../Paper/Bounds/EndpointTest/UpperMoney.lean#L16) | Via III 15.1 · `Bounds.Capacity.match_score` `Bounds.Capacity.measured_nonempty` `Bounds.Capacity.coord_upper` |
| [EnumerateEdges](../Paper/Bounds/ExpanderSearch/EnumerateEdges.lean#L11) | III 6.1 · `Bounds.Expanders.searchEdges_spec` |
| [WordDecode](../Paper/Bounds/Expansion/WordDecode.lean#L18) | P488 · `Bounds.Capacity.word_decode` |
| [WordEncode](../Paper/Bounds/Expansion/WordEncode.lean#L18) | P488 · `Bounds.Capacity.word_encode` |
| [FiniteGramTest](../Paper/Bounds/FiniteGram/FiniteGramTest.lean#L18) | Via III 13.2 · `Bounds.Spectral.gram_cost_le`<br>III 13.2 · `Bounds.Spectral.finite_diagonal` |
| [AttainedDifference](../Paper/Bounds/FiniteReadings/AttainedDifference.lean#L15) | P516 · `Bounds.Budget.attained_difference` `Bounds.Budget.scalar_difference` |
| [AttainedGapTimes](../Paper/Bounds/FiniteReadings/AttainedGapTimes.lean#L12) | III 18.3 · `Bounds.Budget.half_gap_times` |
| [ExactGapTimes](../Paper/Bounds/FiniteReadings/ExactGapTimes.lean#L12) | III 18.3 · `Bounds.Budget.unit_gap_times` |
| [IndependentRun](../Paper/Bounds/FiniteReadings/IndependentRun.lean#L16) | P516 · `Bounds.Budget.independent_run` |
| [OneRead](../Paper/Bounds/FiniteReadings/OneRead.lean#L13) | III 18.2 · `Bounds.Budget.single_loss`<br>Via P516 · `Bounds.Budget.scalar_balanced` |
| [OriginalRows](../Paper/Bounds/FiniteReadings/OriginalRows.lean#L16) | P497 · `Bounds.Budget.half_chart` `Bounds.Budget.unit_chart` |
| [JointLogSpread](../Paper/Bounds/FlagMotion/JointLogSpread.lean#L15) | Via III 18.2 · `Bounds.Flow.spread_from_motion`<br>III 18.2 · `Bounds.Flow.log_spread` |
| [LogLength](../Paper/Bounds/FlagMotion/LogLength.lean#L15) | III 18.2 · `Bounds.Flow.flag_unit_speed` `Bounds.Flow.log_length` |
| [Dissipation](../Paper/Bounds/Flow/Dissipation.lean#L19) | III 16.1 · `Bounds.Flow.dissipates` `Bounds.Flow.flow_exists` |
| [GlobalPath](../Paper/Bounds/Flow/GlobalPath.lean#L19) | III 16.1 · `Bounds.Flow.global_path` |
| [LiftPacking](../Paper/Bounds/Flow/LiftPacking.lean#L21) | III 17.1 · `Bounds.Flow.lift_table` `Bounds.Flow.lift_packing` |
| [MaskFactor](../Paper/Bounds/Flow/MaskFactor.lean#L21) | Via III 17.1 · `Bounds.Flow.factor_mask` |
| [MovingEdge](../Paper/Bounds/Flow/MovingEdge.lean#L17) | P500 · `Bounds.Flow.moving_edge` `Bounds.Flow.loss_of_orthogonality` |
| [CostBarrier](../Paper/Bounds/FlowLimits/CostBarrier.lean#L21) | Via III 18.4 · `Bounds.Flow.delay_positive` `Bounds.Flow.probe_obstruction` |
| [FiniteCap](../Paper/Bounds/FlowLimits/FiniteCap.lean#L21) | Via III 17.2 · `Bounds.Flow.restricted_lower` `Bounds.Flow.restricted_upper`<br>III 17.2 · `Bounds.Flow.restricted_limit`<br>Via III 17.2 · `Bounds.Flow.Run.limit_bounded` |
| [GapExample](../Paper/Bounds/FlowLimits/GapExample.lean#L21) | Via P507 · `Bounds.Flow.fixed_window_readings`<br>P507 · `Bounds.Flow.unit_dynamics` |
| [LiftAtTime](../Paper/Bounds/FlowLimits/LiftAtTime.lean#L21) | III 17.2 · `Bounds.Flow.approximate_start` |
| [MinimumOrder](../Paper/Bounds/FlowLimits/MinimumOrder.lean#L22) | Via III 18.4 · `Bounds.Flow.observe_strict` `Bounds.Flow.least_observes`<br>P517 · `Bounds.Flow.cap_below` `Bounds.Flow.order_barrier` |
| [ObservationCost](../Paper/Bounds/FlowLimits/ObservationCost.lean#L22) | III 18.4 · `Bounds.Flow.observation_cost` |
| [ObservationLimit](../Paper/Bounds/FlowLimits/ObservationLimit.lean#L23) | III 17.2 · `Bounds.Flow.envelope_reading` `Bounds.Flow.soft_le_best`<br>Via III 18.3 · `Bounds.Flow.best_upper`<br>III 17.2 · `Bounds.Flow.best_limit` |
| [OrderExchange](../Paper/Bounds/FlowLimits/OrderExchange.lean#L22) | III 17.2 · `Bounds.Flow.terminal_eq` `Bounds.Flow.dynamical_gap` |
| [Paths](../Paper/Bounds/FlowLimits/Paths.lean#L22) | P501 · `Bounds.Flow.Run.converges`<br>Via III 17.2 · `Bounds.Flow.remainder_tendsto`<br>Via P517 · `Bounds.Flow.Run.upper` |
| [Starts](../Paper/Bounds/FlowLimits/Starts.lean#L20) | Via III 18.2 · `Bounds.Flow.Run.bounds`<br>Via III 17.2 · `Bounds.Flow.start_run`<br>III 17.2 · `Bounds.Flow.rank_of_positive_score`<br>Via III 17.2 · `Bounds.Flow.optimal_run`<br>Via III 18.2 · `Bounds.Flow.Run.le_best`<br>Via III 17.2 · `Bounds.Flow.Run.le_restricted` |
| [FrameDistances](../Paper/Bounds/FrameAngles/FrameDistances.lean#L14) | III 11.1 · `Bounds.FrameCode.frame_distances` |
| [OracleRank](../Paper/Bounds/FrameReconstruction/OracleRank.lean#L16) | Via P462 · `Bounds.FrameCode.rank_error`<br>P462 · `Bounds.FrameCode.rank_read`<br>III 11.1 · `Bounds.FrameCode.input_ready` |
| [RankCertificate](../Paper/Bounds/FrameReconstruction/RankCertificate.lean#L15) | Via III 11.1 · `Bounds.FrameCode.encoded_algebraic`<br>III 11.1 · `Bounds.FrameCode.rank_certificate` |
| [ReadingTable](../Paper/Bounds/FrameReconstruction/ReadingTable.lean#L17) | III 11.1 · `Bounds.FrameCode.computed_frame` |
| [CommonApproximation](../Paper/Bounds/FrameRounding/CommonApproximation.lean#L14) | III 11.1 · `Bounds.ApproximateFrame.approximate_table` |
| [CompleteVariation](../Paper/Bounds/Frames/CompleteVariation.lean#L14) | III 3.4 · `Bounds.weight_isUnit` `Bounds.move_ortho_nonneg` `Bounds.move_cross_nonneg` `Bounds.exact_variation` `Bounds.direction_variation` |
| [ExactDistance](../Paper/Bounds/Frames/ExactDistance.lean#L15) | Via III 5.2 · `Bounds.Reduction.distance_gram`<br>III 5.2 · `Bounds.Reduction.distances` |
| [ExactFrames](../Paper/Bounds/Frames/ExactFrames.lean#L16) | III 5.2 · `Bounds.Reduction.real_frames` `Bounds.Reduction.complex_frames` |
| [GroupBudget](../Paper/Bounds/Frames/GroupBudget.lean#L15) | III 3.5 · `Bounds.uniform_error`<br>P417 · `Bounds.compress`<br>III 3.5 · `Bounds.error_at_budget`<br>Via P417 · `Bounds.bounded_frames` |
| [PointFrames](../Paper/Bounds/Frames/PointFrames.lean#L15) | III 4.2 · `Bounds.radial_points`<br>Via III 4.2 · `Bounds.exact_color_points`<br>III 4.2 · `Bounds.no_contraction` |
| [Separator](../Paper/Bounds/Frames/Separator.lean#L13) | Via III 20.1 · `Bounds.insert_bag` `Bounds.glue_factors` |
| [SymmetricFrames](../Paper/Bounds/Frames/SymmetricFrames.lean#L14) | P409 · `Bounds.reverse_cross`<br>III 3.1 · `Bounds.symmetric_frames`<br>Via III 9.1 · `Bounds.grouped_blocks`<br>III 4.1 · `Bounds.hard_group_frames` |
| [TestDegree](../Paper/Bounds/Frames/TestDegree.lean#L16) | Via III 5.2 · `Bounds.Reduction.count_endpoints` `Bounds.Reduction.block_bounds`<br>III 5.2 · `Bounds.Reduction.uniform_real` `Bounds.Reduction.uniform_complex` |
| [ZeroMultiplier](../Paper/Bounds/Frames/ZeroMultiplier.lean#L13) | P410 · `Bounds.zero_multiplier` |
| [OneBag](../Paper/Bounds/GramTree/OneBag.lean#L18) | III 20.2 · `Bounds.Bag.one_bag` |
| [SharpOneBag](../Paper/Bounds/GramTree/SharpOneBag.lean#L16) | III 20.1 · `Bounds.Bag.sharp_one_bag` |
| [SharpUnitBag](../Paper/Bounds/GramTree/SharpUnitBag.lean#L16) | III 20.1 · `Bounds.Bag.sharp_unit_bag` |
| [TreeGram](../Paper/Bounds/GramTree/TreeGram.lean#L19) | Via III 20.1 · `Bounds.Bag.common_rows`<br>III 20.1 · `Bounds.Bag.tree_gram` |
| [ComponentTests](../Paper/Bounds/HardComponents/ComponentTests.lean#L13) | III 2.1 · `Bounds.Worst.component_test` `Bounds.Worst.labels_iff` |
| [ExactWindows](../Paper/Bounds/HardComponents/ExactWindows.lean#L13) | III 2.1 · `Bounds.Worst.gram_window` `Bounds.Worst.metric_window` |
| [EmptySpectrum](../Paper/Bounds/HeightExamples/EmptySpectrum.lean#L17) | III 13.2 · `Bounds.Spectral.empty_optimum`<br>III 14.1 · `Bounds.Spectral.empty_log` |
| [OneRow](../Paper/Bounds/HeightExamples/OneRow.lean#L15) | Via III 14.1 · `Bounds.Spectral.one_row` `Bounds.Spectral.single_value` |
| [PriceNormalization](../Paper/Bounds/HeightExamples/PriceNormalization.lean#L13) | III 14.3 · `Bounds.LogPotential.absolute_prices` |
| [InertiaFactor](../Paper/Bounds/Inertia/InertiaFactor.lean#L19) | III 18.1 · `Bounds.Inertia.factor_inertia` |
| [AlternatingLimits](../Paper/Bounds/JointBudgets/AlternatingLimits.lean#L14) | III 11.1 · `Bounds.JointBudget.alternating` |
| [ChooseStage](../Paper/Bounds/JointBudgets/ChooseStage.lean#L15) | Via III 11.1 · `Bounds.JointBudget.choose_stage` |
| [ExactSchedule](../Paper/Bounds/JointBudgets/ExactSchedule.lean#L16) | III 11.1 · `Bounds.JointBudget.strict_schedule` `Bounds.JointBudget.middle_schedule` |
| [GridSchedule](../Paper/Bounds/JointBudgets/GridSchedule.lean#L17) | III 11.1 · `Bounds.JointBudget.allowance_eq` `Bounds.JointBudget.rounded_allowed`<br>Via III 11.1 · `Bounds.JointBudget.joint_upper`<br>III 11.1 · `Bounds.JointBudget.middle_value` |
| [InterleavedCaps](../Paper/Bounds/JointBudgets/InterleavedCaps.lean#L15) | III 11.1 · `Bounds.JointBudget.interleaved_caps` |
| [LayerLimits](../Paper/Bounds/JointBudgets/LayerLimits.lean#L15) | Via III 11.1 · `Bounds.JointBudget.isolated_sequence`<br>III 11.1 · `Bounds.JointBudget.isolated_limit` |
| [RisingBounds](../Paper/Bounds/JointBudgets/RisingBounds.lean#L10) | Via III 11.1 · `Bounds.JointBudget.decay` `Bounds.JointBudget.positive_sum` |
| [SoftSchedule](../Paper/Bounds/JointBudgets/SoftSchedule.lean#L16) | Via III 11.1 · `Bounds.JointBudget.soft_allowed` `Bounds.JointBudget.any_upper`<br>III 11.1 · `Bounds.JointBudget.soft_schedule` |
| [KernelStrict](../Paper/Bounds/KernelPacking/KernelStrict.lean#L14) | III 15.2 · `Bounds.Capacity.kernel_strict` |
| [LocalCut](../Paper/Bounds/KernelPacking/LocalCut.lean#L15) | III 15.2 · `Bounds.Capacity.small_spectrum` |
| [SoftSubspace](../Paper/Bounds/KernelPacking/SoftSubspace.lean#L14) | III 15.2 · `Bounds.Capacity.soft_subspace` |
| [IntegratedCharge](../Paper/Bounds/LayerPrice/IntegratedCharge.lean#L27) | P511 · `Bounds.Budget.integrated_charge` |
| [PointwiseCharge](../Paper/Bounds/LayerPrice/PointwiseCharge.lean#L25) | Via P513 · `Bounds.Budget.at_empty`<br>III 18.2 · `Bounds.Budget.pointwise_charge` |
| [StrictCharge](../Paper/Bounds/LayerPrice/StrictCharge.lean#L31) | P511 · `Bounds.Budget.Trial.upper` |
| [RationalCoordinateSearch](../Paper/Bounds/LengthSearch/RationalCoordinateSearch.lean#L13) | III 20.2 · `Bounds.Bag.coordinate_search` |
| [BoolLoss](../Paper/Bounds/LineLoss/BoolLoss.lean#L12) | Via III 12.1 · `Bounds.Loss.line_edges` `Bounds.Loss.line_score` `Bounds.Loss.line_soft` `Bounds.Loss.line_price` `Bounds.Loss.line_free` |
| [ExactRank](../Paper/Bounds/LineLoss/ExactRank.lean#L12) | Via III 12.1 · `Bounds.Loss.line_rank` |
| [MovingLoss](../Paper/Bounds/LineLoss/MovingLoss.lean#L12) | III 12.1 · `Bounds.Loss.line_losses` `Bounds.Loss.free_alternative` `Bounds.Loss.no_reverse_constant` |
| [PairOverlap](../Paper/Bounds/LineLoss/PairOverlap.lean#L13) | Via III 12.1 · `Bounds.Loss.line_norm` `Bounds.Loss.line_trace` `Bounds.Loss.line_zero` |
| [SmithIndex](../Paper/Bounds/LocalIndex/SmithIndex.lean#L16) | III 11.1 · `Bounds.LocalIndex.smith_index` `Bounds.LocalIndex.diagonal_poles`<br>Via III 11.1 · `Bounds.LocalIndex.index_bounds`<br>III 11.1 · `Bounds.LocalIndex.index_support` `Bounds.LocalIndex.index_price` |
| [LinearMaps](../Paper/Bounds/LocalMaps/LinearMaps.lean#L18) | III 9.2 · `Bounds.Local.local_maps` |
| [LocalEstimate](../Paper/Bounds/LocalMaps/LocalEstimate.lean#L24) | III 9.1 · `Bounds.Local.close_output` |
| [LocalLift](../Paper/Bounds/LocalMaps/LocalLift.lean#L22) | III 9.1 · `Bounds.Local.sampled_output` |
| [TwoDegrees](../Paper/Bounds/LocalMaps/TwoDegrees.lean#L21) | III 9.1 · `Bounds.Local.two_degrees` |
| [CloseConstruction](../Paper/Bounds/LocalScale/CloseConstruction.lean#L17) | III 9.1 · `Bounds.Local.sharp_close_output` |
| [ColorSimplex](../Paper/Bounds/LocalScale/ColorSimplex.lean#L15) | III 9.1 · `Bounds.Local.equilateral` |
| [SmithChanges](../Paper/Bounds/LocalSmith/SmithChanges.lean#L15) | III 11.1 · `Bounds.LocalIndex.smith_changes` |
| [EntryFactor](../Paper/Bounds/MarkedErrors/EntryFactor.lean#L17) | III 22.3 · `Bounds.Anchor.constant_norm` |
| [FullMarkedChange](../Paper/Bounds/MarkedErrors/FullMarkedChange.lean#L19) | III 22.3 · `Bounds.Anchor.marked_change` |
| [FixedProfile](../Paper/Bounds/MarkedFrames/FixedProfile.lean#L23) | III 22.3 · `Bounds.Anchor.fixed_profile` |
| [NormalizedTrace](../Paper/Bounds/MarkedFrames/NormalizedTrace.lean#L23) | III 22.3 · `Bounds.Anchor.Represents.sum_trace`<br>P537 · `Bounds.Anchor.Represents.sum_rank`<br>Via III 22.3 · `Bounds.Anchor.Represents.positive_dimension` |
| [PlotFrame](../Paper/Bounds/MarkedFrames/PlotFrame.lean#L21) | III 22.3 · `Bounds.Anchor.plot_frame` |
| [ProfileInput](../Paper/Bounds/MarkedFrames/ProfileInput.lean#L26) | III 22.3 · `Bounds.Anchor.profile_input` |
| [ReadFrame](../Paper/Bounds/MarkedFrames/ReadFrame.lean#L23) | III 22.3 · `Bounds.Anchor.read_frame` |
| [IntegratedCost](../Paper/Bounds/MetricCuts/IntegratedCost.lean#L23) | III 17.2 · `Bounds.Flow.integrated_cost`<br>P504 · `Bounds.Flow.average_bound` |
| [SpectralHeight](../Paper/Bounds/MetricCuts/SpectralHeight.lean#L25) | Via P511 · `Bounds.Flow.frame_edges`<br>P504 · `Bounds.Flow.spectral_height` |
| [TimeCap](../Paper/Bounds/MetricCuts/TimeCap.lean#L19) | P501 · `Bounds.Flow.value_antitone`<br>P504 · `Bounds.Flow.last_le_mean`<br>III 17.2 · `Bounds.Flow.time_cap` |
| [FlowAverage](../Paper/Bounds/MetricEndpoints/FlowAverage.lean#L18) | P501 · `Bounds.Flow.mean_tail`<br>III 16.1 · `Bounds.Flow.Run.mean_converges` |
| [LayerExact](../Paper/Bounds/MetricEndpoints/LayerExact.lean#L19) | Via III 16.2 · `Bounds.Flow.shifted_integral`<br>III 16.2 · `Bounds.Flow.metric_layer`<br>Via III 16.2 · `Bounds.Flow.log_ceiling_of_band`<br>III 16.2 · `Bounds.Flow.column_layer` |
| [TwoLines](../Paper/Bounds/MetricEndpoints/TwoLines.lean#L12) | III 16.1 · `Bounds.Flow.repeated_line` |
| [BoundedObservation](../Paper/Bounds/NeutralReading/BoundedObservation.lean#L14) | P517 · `Bounds.Flow.bounded_observation` |
| [NeutralProfile](../Paper/Bounds/NeutralReading/NeutralProfile.lean#L17) | III 18.4 · `Bounds.Flow.neutral_profile_observation` |
| [SpanningOrder](../Paper/Bounds/NeutralReading/SpanningOrder.lean#L16) | III 18.4 · `Bounds.Flow.least_on_span` `Bounds.Flow.spanning_observation` |
| [BalancedRate](../Paper/Bounds/Observation/BalancedRate.lean#L24) | Via III 18.3 · `Bounds.Budget.balanced_velocity` `Bounds.Budget.balanced_value`<br>III 18.3 · `Bounds.Budget.balanced_rate` |
| [CostCap](../Paper/Bounds/Observation/CostCap.lean#L28) | Via III 18.2 · `Bounds.Budget.corrected_upper` `Bounds.Budget.Trial.le_corrected`<br>Via III 18.3 · `Bounds.Budget.Trial.lower` |
| [DecayBound](../Paper/Bounds/Observation/DecayBound.lean#L28) | P513 · `Bounds.Budget.Trial.decay` |
| [NeutralFlow](../Paper/Bounds/Observation/NeutralFlow.lean#L18) | III 18.4 · `Bounds.Flow.neutral_observation` |
| [PositiveStart](../Paper/Bounds/Observation/PositiveStart.lean#L26) | P515 · `Bounds.Budget.span_run` |
| [StartValue](../Paper/Bounds/Observation/StartValue.lean#L25) | Via III 18.2 · `Bounds.Budget.trial_of_table` `Bounds.Budget.trial_cap`<br>III 18.2 · `Bounds.Budget.unadjusted_eq` |
| [TimeDifference](../Paper/Bounds/Observation/TimeDifference.lean#L28) | III 18.2 · `Bounds.Budget.corrected_limit` `Bounds.Budget.simultaneous_optimizations` |
| [TimeEstimate](../Paper/Bounds/Observation/TimeEstimate.lean#L28) | Via III 18.3 · `Bounds.Budget.attained_rate`<br>III 18.3 · `Bounds.Budget.finite_time_estimates` |
| [TimeRate](../Paper/Bounds/Observation/TimeRate.lean#L24) | Via III 18.3 · `Bounds.Budget.cap_window`<br>III 18.3 · `Bounds.Budget.cap_rate` |
| [GroupPrices](../Paper/Bounds/OneTarget/GroupPrices.lean#L17) | III 15.5 · `Bounds.Capacity.half_spread` `Bounds.Capacity.unit_spread` |
| [JointPrice](../Paper/Bounds/OneTarget/JointPrice.lean#L17) | P498 · `Bounds.Capacity.joint_spread` |
| [KernelWitness](../Paper/Bounds/OneTarget/KernelWitness.lean#L16) | III 15.5 · `Bounds.Capacity.zero_cost_witness` `Bounds.Capacity.trace_pos_of_missing` |
| [NoZeroPrice](../Paper/Bounds/OneTarget/NoZeroPrice.lean#L15) | P499 · `Bounds.Capacity.zero_bill` |
| [TargetPrice](../Paper/Bounds/OneTarget/TargetPrice.lean#L17) | III 15.5 · `Bounds.Capacity.at_limit` `Bounds.Capacity.target_growth` |
| [ContractionEndpoint](../Paper/Bounds/OrientedCut/ContractionEndpoint.lean#L18) | Via III 12.3 · `Bounds.Oriented.value_ceiling` `Bounds.Oriented.all_upper` `Bounds.Oriented.all_lower` `Bounds.Oriented.all_soft`<br>III 12.3 · `Bounds.Oriented.oriented_endpoints` |
| [ContractionTest](../Paper/Bounds/OrientedCut/ContractionTest.lean#L16) | Via III 12.3 · `Bounds.Oriented.readings_nonempty` `Bounds.Oriented.upper_reading` `Bounds.Oriented.value_upper` `Bounds.Oriented.value_lower`<br>III 12.3 · `Bounds.Oriented.oriented_inequalities` |
| [OrientationGap](../Paper/Bounds/OrientedExamples/OrientationGap.lean#L13) | III 12.3 · `Bounds.Oriented.orientation_gap` |
| [CommonOrientation](../Paper/Bounds/PairedDirections/CommonOrientation.lean#L13) | III 3.1 · `Bounds.orientation_unique` `Bounds.orientation_choice` `Bounds.symmetric_local_frames` |
| [AttachPair](../Paper/Bounds/Panel/AttachPair.lean#L17) | Via III 15.1 · `Bounds.Panels.attach_basis`<br>III 15.1 · `Bounds.Panels.attach_pair` `Bounds.Panels.decode_pair` |
| [RankPair](../Paper/Bounds/Panel/RankPair.lean#L14) | III 15.1 · `Bounds.Panels.rank_pair` |
| [IncidencePositive](../Paper/Bounds/Petersen/IncidencePositive.lean#L14) | III 8.1 · `Bounds.Petersen.incidence_form` `Bounds.Petersen.incidence_positive` |
| [PetersenLength](../Paper/Bounds/Petersen/PetersenLength.lean#L12) | III 21.2 · `Bounds.Petersen.tensor_metric` |
| [PetersenPorts](../Paper/Bounds/Petersen/PetersenPorts.lean#L13) | III 8.1 · `Bounds.Petersen.tensor_ports` |
| [PetersenRatio](../Paper/Bounds/Petersen/PetersenRatio.lean#L13) | Via III 8.1 · `Bounds.Petersen.realized_ratio`<br>III 8.1 · `Bounds.Petersen.clique_gap` |
| [TestOrder](../Paper/Bounds/Petersen/TestOrder.lean#L14) | Via III 21.2 · `Bounds.Petersen.order_witness` `Bounds.Petersen.row_card` `Bounds.Petersen.port_order` `Bounds.Petersen.tensor_window_threshold`<br>III 21.2 · `Bounds.Petersen.precise_threshold` |
| [ColumnParameters](../Paper/Bounds/PortCounting/ColumnParameters.lean#L17) | III 21.2 · `Bounds.Port.fixed_weighted_columns` |
| [MatchingFibres](../Paper/Bounds/PortCounting/MatchingFibres.lean#L15) | Via III 8.1 · `Bounds.Weighted.matching_fibre` `Bounds.Weighted.matching_sum` |
| [MatchingNumber](../Paper/Bounds/PortCounting/MatchingNumber.lean#L15) | Via III 8.1 · `Bounds.Weighted.twice_matching`<br>III 8.1 · `Bounds.Weighted.matching_count`<br>Via III 8.1 · `Bounds.Weighted.copy_row` `Bounds.Weighted.label_total` |
| [MateIncidence](../Paper/Bounds/PortCounting/MateIncidence.lean#L16) | Via III 8.1 · `Bounds.Weighted.mate_self_iff` `Bounds.Weighted.off_label` `Bounds.Weighted.mate_mem` `Bounds.Weighted.hard_neighbor_iff` `Bounds.Weighted.edge_labels` |
| [PortGrowth](../Paper/Bounds/PortCounting/PortGrowth.lean#L14) | III 8.1 · `Bounds.Weighted.constant_ports` `Bounds.Weighted.port_growth` |
| [PortSizes](../Paper/Bounds/PortCounting/PortSizes.lean#L16) | Via III 8.1 · `Bounds.Weighted.active_label` `Bounds.Weighted.hard_degree` `Bounds.Weighted.zero_row` `Bounds.Weighted.hard_rows`<br>III 8.1 · `Bounds.Weighted.weighted_degrees` |
| [PrescribedMetric](../Paper/Bounds/PortCounting/PrescribedMetric.lean#L18) | III 21.2 · `Bounds.Port.distance_from_cuts` |
| [WeightedParameters](../Paper/Bounds/PortCounting/WeightedParameters.lean#L16) | P433 · `Bounds.Weighted.weighted_row`<br>III 8.1 · `Bounds.Weighted.matching_multiplicity` `Bounds.Weighted.graph_parameters` |
| [GramFromCuts](../Paper/Bounds/PortEstimates/GramFromCuts.lean#L14) | III 6.4 · `Bounds.cluster_from_cuts` `Bounds.gram_from_cuts` |
| [LabelCertificate](../Paper/Bounds/PortEstimates/LabelCertificate.lean#L15) | III 8.1 · `Bounds.Weighted.label_certificate` |
| [LabelDegree](../Paper/Bounds/PortEstimates/LabelDegree.lean#L18) | III 8.1 · `Bounds.Weighted.label_degree` |
| [MatchingOverlap](../Paper/Bounds/PortEstimates/MatchingOverlap.lean#L16) | P427 · `Bounds.small_block_energy`<br>III 6.4 · `Bounds.ClusterTests.matching_overlap` |
| [MinimalPolynomial](../Paper/Bounds/PrimitivePrice/MinimalPolynomial.lean#L20) | Via III 14.3 · `Bounds.LogPotential.generator_height` `Bounds.LogPotential.polynomial_height`<br>III 14.3 · `Bounds.LogPotential.integral_formula` |
| [CloneAverage](../Paper/Bounds/Profiles/CloneAverage.lean#L15) | Via III 12.3 · `Bounds.Loss.edge_sum` `Bounds.Loss.edges_copies` `Bounds.Loss.choices_edges` `Bounds.Loss.score_copies` `Bounds.Loss.duplicate_profile` `Bounds.Loss.choices_score` |
| [CloneLaw](../Paper/Bounds/Profiles/CloneLaw.lean#L16) | Via III 12.3 · `Bounds.Loss.top_price_copies`<br>III 12.2 · `Bounds.Loss.top_face_minimum`<br>III 12.3 · `Bounds.Loss.clone_law` `Bounds.Loss.loss_remainder` `Bounds.Loss.unique_minimum` |
| [CloneOptimum](../Paper/Bounds/Profiles/CloneOptimum.lean#L17) | Via III 12.3 · `Bounds.Loss.copy_feasible` `Bounds.Loss.select_feasible` `Bounds.Loss.copy_value_le`<br>III 12.3 · `Bounds.Loss.copies_at_order`<br>P467 · `Bounds.Loss.copies_envelope`<br>III 12.3 · `Bounds.Loss.copies_soft`<br>P467 · `Bounds.Loss.copies_gap` |
| [CloneRegion](../Paper/Bounds/Profiles/CloneRegion.lean#L14) | Via III 12.3 · `Bounds.Loss.duplicate_limit` `Bounds.Loss.average_profile` `Bounds.Loss.shrink_finite` `Bounds.Loss.shrink_limit`<br>III 12.3 · `Bounds.Loss.region_copies` |
| [FaceExample](../Paper/Bounds/Profiles/FaceExample.lean#L12) | Library · `Bounds.Loss.strict_face_example` |
| [InverseCost](../Paper/Bounds/Profiles/InverseCost.lean#L10) | Via III 10.1 · `Bounds.Experiment.score_le_value`<br>P450 · `Bounds.Experiment.actual_le_cost`<br>Via III 10.1 · `Bounds.Experiment.value_iff` `Bounds.Experiment.closed_le_actual`<br>III 10.1 · `Bounds.Experiment.inverse_slack` `Bounds.Experiment.attained_inverse` `Bounds.Experiment.inverse_closure`<br>III 19.1 · `Bounds.Experiment.certificate` |
| [LossBounds](../Paper/Bounds/Profiles/LossBounds.lean#L17) | Via P466 · `Bounds.Loss.price_eq` `Bounds.Loss.price_bounds` `Bounds.Loss.zero_price`<br>Via III 12.3 · `Bounds.Loss.price_correction`<br>III 12.1 · `Bounds.Loss.region_iff`<br>Via III 12.3 · `Bounds.Loss.region_le`<br>Via III 12.2 · `Bounds.Loss.region_closed`<br>P466 · `Bounds.Loss.region_box`<br>Via III 12.1 · `Bounds.Loss.region_compact` |
| [LossMixture](../Paper/Bounds/Profiles/LossMixture.lean#L16) | Via III 12.1 · `Bounds.Loss.mixed_price` `Bounds.Loss.mixed_error` `Bounds.Loss.weighted_pair` `Bounds.Loss.ratio_set` `Bounds.Loss.convex_profiles` `Bounds.Loss.region_convex` |
| [OriginMember](../Paper/Bounds/Profiles/OriginMember.lean#L14) | P466 · `Bounds.Loss.origin_member` |
| [PaddedProfile](../Paper/Bounds/Profiles/PaddedProfile.lean#L15) | Via P469 · `Bounds.Loss.scaled_reading` `Bounds.Loss.padded_sample` `Bounds.Loss.place_sample`<br>P469 · `Bounds.Loss.every_order`<br>III 12.1 · `Bounds.Loss.prescribed_orders` |
| [Padding](../Paper/Bounds/Profiles/Padding.lean#L12) | Via III 10.3 · `Bounds.rank_at_zero` `Bounds.optimum_mul_order` `Bounds.padding_rank`<br>III 10.3 · `Bounds.padding`<br>Via III 10.3 · `Bounds.order_remainder`<br>III 10.3 · `Bounds.budget_remainder` |
| [SingleFace](../Paper/Bounds/Profiles/SingleFace.lean#L11) | III 12.2 · `Bounds.Loss.single_face_example` |
| [TwoLosses](../Paper/Bounds/Profiles/TwoLosses.lean#L15) | Via III 12.2 · `Bounds.Loss.soft_member` `Bounds.Loss.strict_member`<br>III 12.1 · `Bounds.Loss.region_theorem`<br>III 12.2 · `Bounds.Loss.two_losses` `Bounds.Loss.minimum_face` |
| [UnitCopies](../Paper/Bounds/Profiles/UnitCopies.lean#L13) | III 12.2 · `Bounds.Loss.oriented_unit_graph` `Bounds.Loss.oriented_copies` `Bounds.Loss.unit_copy_extrema` |
| [OrderIsolation](../Paper/Bounds/RankPatterns/OrderIsolation.lean#L17) | Via III 11.1 · `Bounds.Patterns.isolated`<br>III 11.1 · `Bounds.Patterns.uniform_isolation`<br>Via III 11.1 · `Bounds.Patterns.value_of_isolation` |
| [TotalSpectrum](../Paper/Bounds/RankPatterns/TotalSpectrum.lean#L17) | III 10.3 · `Bounds.Patterns.totals` `Bounds.Patterns.optimum_total` |
| [TupleFrontier](../Paper/Bounds/RankPatterns/TupleFrontier.lean#L16) | Via III 10.3 · `Bounds.Patterns.field_closed` `Bounds.Patterns.at_window`<br>III 10.3 · `Bounds.Patterns.frontier` `Bounds.Patterns.rational_sandwich` `Bounds.Patterns.rational_threshold` |
| [WeightedRank](../Paper/Bounds/RankPatterns/WeightedRank.lean#L17) | Via III 10.3 · `Bounds.Patterns.supporting_tuple`<br>III 10.3 · `Bounds.Patterns.finite_maximum` `Bounds.Patterns.convex_support` `Bounds.Patterns.homogeneous_support` `Bounds.Patterns.all_ones` |
| [WindowCount](../Paper/Bounds/RankPatterns/WindowCount.lean#L16) | III 10.3 · `Bounds.Patterns.window_count` `Bounds.Patterns.strict_increases` |
| [AffineResource](../Paper/Bounds/ResourceOrder/AffineResource.lean#L11) | III 10.1 · `Bounds.Experiment.affine_lower`<br>Via III 10.1 · `Bounds.Experiment.affine_upper`<br>III 10.1 · `Bounds.Experiment.affine_reverse`<br>Via P451 · `Bounds.Experiment.read_bound` |
| [BudgetExamples](../Paper/Bounds/ResourceOrder/BudgetExamples.lean#L8) | III 10.1 · `Bounds.Experiment.inverse_counterexample` `Bounds.Experiment.all_order_counterexample`<br>III 19.1 · `Bounds.Experiment.open_certificate` |
| [CapFrontier](../Paper/Bounds/ResourceOrder/CapFrontier.lean#L11) | III 10.1 · `Bounds.Experiment.joint_caps`<br>Via III 10.1 · `Bounds.Experiment.two_caps`<br>III 10.1 · `Bounds.Experiment.conflicting_minima` |
| [IntegerInverse](../Paper/Bounds/ResourceOrder/IntegerInverse.lean#L12) | III 10.1 · `Bounds.Experiment.integer_inverse`<br>Via III 10.1 · `Bounds.Experiment.no_solution`<br>III 10.1 · `Bounds.Experiment.transfer_minimum` `Bounds.Experiment.transfer_obstruction` |
| [OpenProfiles](../Paper/Bounds/ResourceOrder/OpenProfiles.lean#L11) | Via III 10.1 · `Bounds.Experiment.approaching_fails` `Bounds.Experiment.approaching_scores` `Bounds.Experiment.unit_sup` `Bounds.Experiment.unit_closed` `Bounds.Experiment.one_exact`<br>Via III 19.1 · `Bounds.Experiment.open_cost_actual` |
| [RealAffine](../Paper/Bounds/ResourceOrder/RealAffine.lean#L13) | III 10.1 · `Bounds.Experiment.affine_upper_real` `Bounds.Experiment.affine_reverse_real` |
| [SharpExponents](../Paper/Bounds/ResourceOrder/SharpExponents.lean#L11) | III 10.1 · `Bounds.Experiment.price_scale` `Bounds.Experiment.price_minimum` `Bounds.Experiment.sharp_scales` |
| [ShiftedScale](../Paper/Bounds/ResourceOrder/ShiftedScale.lean#L11) | Via P451 · `Bounds.Experiment.eleven_lower`<br>P451 · `Bounds.Experiment.square_scale` `Bounds.Experiment.linear_scale` |
| [TransferRates](../Paper/Bounds/ResourceOrder/TransferRates.lean#L14) | P451 · `Bounds.Experiment.squared_rates` `Bounds.Experiment.linear_rates` |
| [CommonResidual](../Paper/Bounds/RowTransfer/CommonResidual.lean#L12) | P520 · `Bounds.Experiment.residual_recovery`<br>III 19.1 · `Bounds.Experiment.repeated_cost` |
| [PhysicalTuple](../Paper/Bounds/RowTransfer/PhysicalTuple.lean#L12) | III 19.1 · `Bounds.Experiment.row_transfer` |
| [SchurMinors](../Paper/Bounds/Schur/SchurMinors.lean#L14) | III 11.1 · `Bounds.Schur.sweep_ratio` |
| [ArithmeticBounds](../Paper/Bounds/SchurArithmetic/ArithmeticBounds.lean#L15) | P070 · `Bounds.Schur.work_size`<br>Via III 11.1 · `Bounds.Schur.update_trace` |
| [CertifiedElimination](../Paper/Bounds/SchurArithmetic/CertifiedElimination.lean#L16) | III 11.1 · `Bounds.Schur.certified_inspect` `Bounds.Schur.certified_check` |
| [StageLengths](../Paper/Bounds/SchurArithmetic/StageLengths.lean#L17) | Via III 11.1 · `Bounds.Schur.cleared_estimate`<br>III 11.1 · `Bounds.Schur.minor_factorial` `Bounds.Schur.stage_lengths` |
| [IntermediateSize](../Paper/Bounds/SchurBits/IntermediateSize.lean#L15) | III 11.1 · `Bounds.Schur.intermediate_size`<br>Via III 11.1 · `Bounds.Schur.state_bound` |
| [EnumeratedEdge](../Paper/Bounds/SchurResidual/EnumeratedEdge.lean#L15) | III 11.1 · `Bounds.Schur.grid_edge` |
| [GridCorrect](../Paper/Bounds/SchurResidual/GridCorrect.lean#L13) | Via III 11.1 · `Bounds.Schur.digits_embed` `Bounds.Schur.digits_boxed` `Bounds.Schur.grid_accepted` `Bounds.Schur.grid_reward` `Bounds.Schur.grid_eq` |
| [RealSchur](../Paper/Bounds/SchurResidual/RealSchur.lean#L14) | Via III 11.1 · `Bounds.Schur.edge_real`<br>III 11.1 · `Bounds.Schur.test_real`<br>P070 · `Bounds.Schur.reject_real` |
| [SchurComplexity](../Paper/Bounds/SchurResidual/SchurComplexity.lean#L14) | III 11.1 · `Bounds.Schur.edge_certificate` |
| [SchurEnumeration](../Paper/Bounds/SchurResidual/SchurEnumeration.lean#L17) | III 11.1 · `Bounds.Schur.grid_enumeration` |
| [SchurResidual](../Paper/Bounds/SchurResidual/SchurResidual.lean#L13) | III 11.1 · `Bounds.Schur.residual_correct`<br>Via III 11.1 · `Bounds.Schur.edge_correct` |
| [TraceAndSchur](../Paper/Bounds/SchurResidual/TraceAndSchur.lean#L17) | I 12.1 · `Bounds.Schur.same_edge_test` `Bounds.Schur.rejection_certificate` |
| [PositiveBlock](../Paper/Bounds/SchurTest/PositiveBlock.lean#L15) | III 11.1 · `Bounds.Schur.positive_block` `Bounds.Schur.pivot_cases` |
| [RealScreen](../Paper/Bounds/SchurTest/RealScreen.lean#L12) | Via III 11.1 · `Bounds.Schur.pack_real` `Bounds.Schur.real_hermitian` `Bounds.Schur.rational_quad` `Bounds.Schur.check_iff`<br>III 11.1 · `Bounds.Schur.rational_rejection` |
| [ScreenCorrect](../Paper/Bounds/SchurTest/ScreenCorrect.lean#L18) | Via III 11.1 · `Bounds.Schur.reject_coordinates`<br>III 11.1 · `Bounds.Schur.inspect_iff` |
| [CommonOrder](../Paper/Bounds/SerialBounds/CommonOrder.lean#L13) | III 19.1 · `Bounds.Experiment.independent_orders` `Bounds.Experiment.repetition_bound` |
| [Exchange](../Paper/Bounds/SerialBounds/Exchange.lean#L11) | III 19.1 · `Bounds.Experiment.serial_witness` `Bounds.Experiment.near_cost` `Bounds.Experiment.open_budget` |
| [IndependentPath](../Paper/Bounds/SerialBounds/IndependentPath.lean#L14) | III 20.1 · `Bounds.Bag.pair_criterion` `Bounds.Bag.path_dimension` `Bounds.Bag.all_path_orders` `Bounds.Bag.triangle_inconsistent` |
| [LocalGram](../Paper/Bounds/SerialBounds/LocalGram.lean#L14) | III 6.4 · `Bounds.Sparse.edge_by_edge`<br>III 7.2 · `Bounds.Sparse.edgeless` |
| [OnRight](../Paper/Bounds/SerialBounds/OnRight.lean#L13) | III 19.1 · `Bounds.Experiment.right_budget` `Bounds.Experiment.integer_minimum` |
| [SeparateOrders](../Paper/Bounds/SerialBounds/SeparateOrders.lean#L16) | III 19.1 · `Bounds.Experiment.separate_orders` `Bounds.Experiment.sharing_cost` |
| [SharedUnitary](../Paper/Bounds/SerialBounds/SharedUnitary.lean#L13) | P522 · `Bounds.Experiment.opposite_lower`<br>III 19.1 · `Bounds.Experiment.opposite_attained` |
| [SixPorts](../Paper/Bounds/SerialBounds/SixPorts.lean#L14) | P402 · `Bounds.Sparse.identity_cross`<br>III 6.4 · `Bounds.Sparse.full_clusters` `Bounds.Sparse.six_ports` |
| [AxisLength](../Paper/Bounds/SharedSharpness/AxisLength.lean#L15) | III 11.1 · `Bounds.LocalIndex.coordinate_length`<br>Via III 11.1 · `Bounds.LocalIndex.coordinate_support` |
| [SharpInputs](../Paper/Bounds/SharedSharpness/SharpInputs.lean#L13) | III 11.1 · `Bounds.LocalIndex.shared_extremes` |
| [SupportIndex](../Paper/Bounds/SharedSharpness/SupportIndex.lean#L17) | Via III 11.1 · `Bounds.LocalIndex.independent_inputs`<br>III 11.1 · `Bounds.LocalIndex.independent_length`<br>P458 · `Bounds.LocalIndex.repeated_length` |
| [ChargeDecay](../Paper/Bounds/SharpCharge/ChargeDecay.lean#L15) | III 18.2 · `Bounds.Budget.Trial.sharp_decay` |
| [SharpFeeIntegral](../Paper/Bounds/SharpCharge/SharpFeeIntegral.lean#L17) | Via III 18.2 · `Bounds.Budget.absolute_spread`<br>III 18.2 · `Bounds.Budget.Trial.fee_deviation` |
| [JointSample](../Paper/Bounds/SharpLoss/JointSample.lean#L18) | III 9.2 · `Bounds.Local.simultaneous_loss` |
| [FiniteDescent](../Paper/Bounds/ShiftChains/FiniteDescent.lean#L14) | III 5.1 · `Bounds.Reduction.real_descent` `Bounds.Reduction.complex_descent` |
| [NullDirection](../Paper/Bounds/ShiftChains/NullDirection.lean#L14) | III 5.1 · `Bounds.Reduction.null_direction` `Bounds.Reduction.real_shift_exists` `Bounds.Reduction.complex_shift_exists` |
| [SixEquationCount](../Paper/Bounds/SixCounts/SixEquationCount.lean#L15) | III 5.2 · `Bounds.Sparse.six_minimum` `Bounds.Sparse.six_floor`<br>Via III 5.2 · `Bounds.Sparse.six_strict_slack`<br>III 5.2 · `Bounds.Sparse.six_count_bound` |
| [ClusterBuild](../Paper/Bounds/Sparse/ClusterBuild.lean#L14) | III 6.1 · `Bounds.Expanders.on_subset` `Bounds.Expanders.clusters` |
| [FiniteExpander](../Paper/Bounds/Sparse/FiniteExpander.lean#L16) | Via III 6.1 · `Bounds.Expanders.outside_count`<br>III 6.1 · `Bounds.Expanders.internal_graph` |
| [MetricTests](../Paper/Bounds/Sparse/MetricTests.lean#L16) | Via III 7.2 · `Bounds.Sparse.label_unit` `Bounds.Sparse.port_simplex` `Bounds.Sparse.internal_link`<br>III 7.2 · `Bounds.Sparse.metric_witness` |
| [OrdinaryEdges](../Paper/Bounds/Sparse/OrdinaryEdges.lean#L16) | III 6.2 · `Bounds.incident_card` `Bounds.crossing_card`<br>III 8.1 · `Bounds.count_of_degree`<br>III 6.2 · `Bounds.expansion_from_cuts` `Bounds.scalar_from_cuts` `Bounds.scalar_graph`<br>III 8.1 · `Bounds.poincare_of_card_le_one` |
| [PortLinks](../Paper/Bounds/Sparse/PortLinks.lean#L15) | Via P424 · `Bounds.Sparse.adjacent_iff`<br>P424 · `Bounds.Sparse.port_iff`<br>Via III 6.4 · `Bounds.Sparse.port_symm` `Bounds.Sparse.port_valid`<br>Via P402 · `Bounds.Sparse.internal_count`<br>P402 · `Bounds.Sparse.port_degree` |
| [ProjectionMoment](../Paper/Bounds/Sparse/ProjectionMoment.lean#L16) | III 6.3 · `Bounds.projection_moment` `Bounds.moment_graph` |
| [SignedSimplex](../Paper/Bounds/Sparse/SignedSimplex.lean#L13) | III 7.1 · `Bounds.Simplex.signed_simplex` |
| [SparseInput](../Paper/Bounds/Sparse/SparseInput.lean#L14) | III 7.2 · `Bounds.Sparse.metric_obstruction`<br>III 6.4 · `Bounds.Sparse.gram_obstruction` |
| [CapWitness](../Paper/Bounds/Spectra/CapWitness.lean#L16) | Via P474 · `Bounds.Spectral.score_conversion`<br>P474 · `Bounds.Spectral.ratio_fraction`<br>Via P481 · `Bounds.Spectral.recover_bound`<br>III 13.2 · `Bounds.Spectral.normalized_input` `Bounds.Spectral.capped_input`<br>P478 · `Bounds.Spectral.cap_pos`<br>Via III 13.2 · `Bounds.Spectral.cap_fraction` `Bounds.Spectral.le_cap_fraction` |
| [FixedMass](../Paper/Bounds/Spectra/FixedMass.lean#L22) | Via P474 · `Bounds.Spectral.le_mass_sup` `Bounds.Spectral.sup_mass_le`<br>P478 · `Bounds.Spectral.nonempty`<br>Via III 15.5 · `Bounds.Spectral.strict_pos`<br>P474 · `Bounds.Spectral.fixed_mass` |
| [FrameInput](../Paper/Bounds/Spectra/FrameInput.lean#L15) | Via III 17.1 · `Bounds.Spectral.cross_control`<br>Via III 13.2 · `Bounds.Spectral.frame_input` |
| [GramBase](../Paper/Bounds/Spectra/GramBase.lean#L18) | III 14.1 · `Bounds.Spectral.field_factor`<br>P472 · `Bounds.Spectral.expanded_blocks`<br>P474 · `Bounds.Spectral.strict_table` `Bounds.Spectral.strict_ratio` |
| [GramCells](../Paper/Bounds/Spectra/GramCells.lean#L16) | Via P476 · `Bounds.Spectral.cell_projection`<br>Via P477 · `Bounds.Spectral.cell_mul` `Bounds.Spectral.cell_miss` `Bounds.Spectral.edge_norm` `Bounds.Spectral.cell_sum` `Bounds.Spectral.masked_at` |
| [GramInput](../Paper/Bounds/Spectra/GramInput.lean#L19) | Via III 13.2 · `Bounds.Spectral.input_witness`<br>Via P478 · `Bounds.Spectral.trivial_input`<br>III 13.2 · `Bounds.Spectral.positive_optimizer`<br>Via III 17.2 · `Bounds.Spectral.degree_upper`<br>P474 · `Bounds.Spectral.strict_input` |
| [MovingMass](../Paper/Bounds/Spectra/MovingMass.lean#L19) | Via P481 · `Bounds.Spectral.cut_mass` `Bounds.Spectral.rational_window`<br>P481 · `Bounds.Spectral.window_mass` `Bounds.Spectral.all_orders` |
| [PairShift](../Paper/Bounds/Spectra/PairShift.lean#L16) | Via P476 · `Bounds.Spectral.small_right` `Bounds.Spectral.unit_pair`<br>P476 · `Bounds.Spectral.pair_shift` |
| [SpectralCap](../Paper/Bounds/Spectra/SpectralCap.lean#L18) | III 13.2 · `Bounds.Spectral.spectral_cap` `Bounds.Spectral.spectral_cost` `Bounds.Spectral.strict_cap` `Bounds.Spectral.strict_cost` |
| [TwoReadings](../Paper/Bounds/Spectra/TwoReadings.lean#L17) | III 14.1 · `Bounds.Spectral.finite_reading` `Bounds.Spectral.spectral_readings` `Bounds.Spectral.gap_conversion` |
| [PairCorrection](../Paper/Bounds/StackedInputs/PairCorrection.lean#L13) | III 11.1 · `Bounds.LocalIndex.pair_correction` |
| [PermutedFifths](../Paper/Bounds/StackedInputs/PermutedFifths.lean#L13) | III 11.1 · `Bounds.LocalIndex.reciprocal_swap` |
| [PhaseCosts](../Paper/Bounds/StackedInputs/PhaseCosts.lean#L16) | III 11.1 · `Bounds.LocalIndex.iterate_zero` `Bounds.LocalIndex.iterate_positive` |
| [ProjectedIndex](../Paper/Bounds/StackedInputs/ProjectedIndex.lean#L15) | III 11.1 · `Bounds.LocalIndex.repeated_projection` `Bounds.LocalIndex.projected_index` |
| [ScaledIdentity](../Paper/Bounds/StackedInputs/ScaledIdentity.lean#L13) | Via III 11.1 · `Bounds.LocalIndex.reciprocal_display`<br>III 11.1 · `Bounds.LocalIndex.scalar_cost` |
| [SharedLattice](../Paper/Bounds/StackedInputs/SharedLattice.lean#L13) | Via III 11.1 · `Bounds.LocalIndex.index_power`<br>III 11.1 · `Bounds.LocalIndex.shared_lattice` |
| [StackedDenominator](../Paper/Bounds/StackedInputs/StackedDenominator.lean#L14) | III 11.1 · `Bounds.LocalIndex.denominator_lcm` `Bounds.LocalIndex.shared_depth` |
| [ExactTreeRank](../Paper/Bounds/TreeOrder/ExactTreeRank.lean#L17) | III 20.1 · `Bounds.Bag.exact_tree_rank` |
| [FiniteGramTree](../Paper/Bounds/TreeOrder/FiniteGramTree.lean#L17) | Via III 20.1 · `Bounds.Bag.visit_height`<br>III 20.1 · `Bounds.Bag.finite_tree_gram` `Bounds.Bag.tree_width` |
| [PartialMinimum](../Paper/Bounds/TreeOrder/PartialMinimum.lean#L17) | P524 · `Bounds.Bag.tested_minimum` `Bounds.Bag.tested_continuous` |
| [EnumeratedValue](../Paper/Bounds/TriangularGrid/EnumeratedValue.lean#L21) | Via III 11.1 · `Bounds.TriangleGrid.search_le`<br>III 11.1 · `Bounds.TriangleGrid.search_exact` `Bounds.TriangleGrid.enumeration` |
| [EdgeNull](../Paper/Bounds/TwoIdeals/EdgeNull.lean#L19) | Via III 12.3 · `Bounds.TwoIdeals.edge_limits` `Bounds.TwoIdeals.trace_sum` |
| [EndpointIdeals](../Paper/Bounds/TwoIdeals/EndpointIdeals.lean#L19) | III 12.3 · `Bounds.TwoIdeals.ideal_endpoints` |
| [FadingRank](../Paper/Bounds/TwoIdeals/FadingRank.lean#L14) | III 12.3 · `Bounds.TwoIdeals.fading_rank` |
| [GraphLifts](../Paper/Bounds/TwoIdeals/GraphLifts.lean#L17) | III 12.3 · `Bounds.TwoIdeals.graph_lifts` |
| [LiftedClasses](../Paper/Bounds/TwoIdeals/LiftedClasses.lean#L15) | Via III 12.3 · `Bounds.TwoIdeals.reverse_error` `Bounds.TwoIdeals.compose_error` `Bounds.TwoIdeals.product_error` `Bounds.TwoIdeals.lift_class` |
| [MeasuredLift](../Paper/Bounds/TwoIdeals/MeasuredLift.lean#L18) | Via III 12.3 · `Bounds.TwoIdeals.measured_lift` `Bounds.TwoIdeals.lifted_edges` |
| [RankEdges](../Paper/Bounds/TwoIdeals/RankEdges.lean#L17) | III 12.3 · `Bounds.TwoIdeals.rank_criterion`<br>Via III 12.3 · `Bounds.TwoIdeals.same_order_repair`<br>III 12.3 · `Bounds.TwoIdeals.rank_limit` |
| [RankInclusion](../Paper/Bounds/TwoIdeals/RankInclusion.lean#L16) | Via III 12.3 · `Bounds.TwoIdeals.hs_rank` `Bounds.TwoIdeals.of_rank` |
| [TraceClosure](../Paper/Bounds/TwoIdeals/TraceClosure.lean#L16) | Via III 12.3 · `Bounds.TwoIdeals.trace_zero` `Bounds.TwoIdeals.TraceNull.add` `Bounds.TwoIdeals.TraceNull.adjoint` `Bounds.TwoIdeals.TraceNull.left` `Bounds.TwoIdeals.TraceNull.right` `Bounds.TwoIdeals.TraceNull.means` |
| [TraceEdges](../Paper/Bounds/TwoIdeals/TraceEdges.lean#L19) | III 12.3 · `Bounds.TwoIdeals.trace_criterion`<br>Via III 12.3 · `Bounds.TwoIdeals.upper_score`<br>III 12.3 · `Bounds.TwoIdeals.trace_realization` |
| [TraceProductsAtOrder](../Paper/Bounds/TwoIdeals/TraceProductsAtOrder.lean#L14) | III 12.3 · `Bounds.TwoIdeals.lift_words` |
| [TwoSided](../Paper/Bounds/TwoIdeals/TwoSided.lean#L14) | III 12.3 · `Bounds.TwoIdeals.two_ideals` |
| [UniformApproximation](../Paper/Bounds/TwoIdeals/UniformApproximation.lean#L15) | Via III 12.3 · `Bounds.TwoIdeals.cutoff`<br>III 12.3 · `Bounds.TwoIdeals.strict_ideals` |
| [MaximalCosts](../Paper/Bounds/UniversalCosts/MaximalCosts.lean#L14) | III 2.1 · `Bounds.Worst.gram_maximum` `Bounds.Worst.metric_maximum` `Bounds.Worst.universal_costs` |
| [MovingMetric](../Paper/Bounds/Volume/MovingMetric.lean#L21) | III 16.2 · `Bounds.Flow.ambient_volume` `Bounds.Flow.column_volumes` `Bounds.Flow.two_volumes` |
| [CopyGraph](../Paper/Bounds/Weights/CopyGraph.lean#L17) | Via P436 · `Bounds.Weighted.linked_iff`<br>Via III 21.2 · `Bounds.Weighted.linked_degree`<br>Via P436 · `Bounds.Weighted.adjacent_iff`<br>Via III 21.2 · `Bounds.Weighted.adjacent_symm`<br>Via P436 · `Bounds.Weighted.same_mate`<br>Via III 21.2 · `Bounds.Weighted.test_graph` |
| [CopyProjection](../Paper/Bounds/Weights/CopyProjection.lean#L14) | Via III 8.1 · `Bounds.Weighted.op_trace`<br>Via P436 · `Bounds.Weighted.projection_error` `Bounds.Weighted.trace_obstruction` |
| [CopyTests](../Paper/Bounds/Weights/CopyTests.lean#L17) | P436 · `Bounds.Weighted.rows_lower`<br>Via III 8.1 · `Bounds.Weighted.input_lower` |
| [NegativeExample](../Paper/Bounds/Weights/NegativeExample.lean#L17) | III 8.1 · `Bounds.Weighted.one_copy` `Bounds.Weighted.negative_budget` `Bounds.Weighted.negative_constant` |
| [RowCopies](../Paper/Bounds/Weights/RowCopies.lean#L16) | Via III 8.1 · `Bounds.Weighted.off_weights` `Bounds.Weighted.symm_weights`<br>Via P433 · `Bounds.Weighted.row_count`<br>Via III 8.1 · `Bounds.Weighted.label_count` `Bounds.Weighted.row_nonempty` `Bounds.Weighted.in_row` `Bounds.Weighted.in_labels`<br>III 8.1 · `Bounds.Weighted.internal_oriented` |
| [SuppliedRows](../Paper/Bounds/Weights/SuppliedRows.lean#L16) | III 8.1 · `Bounds.Weighted.zero_edge_budget` `Bounds.Weighted.for_internal_graphs` |
| [WeightWindow](../Paper/Bounds/Weights/WeightWindow.lean#L15) | Via III 21.2 · `Bounds.Weighted.parameter` `Bounds.Weighted.weighted_scale`<br>Via III 8.1 · `Bounds.Weighted.exact_cost`<br>P436 · `Bounds.Weighted.matching_upper` |
| [WeightedInstance](../Paper/Bounds/Weights/WeightedInstance.lean#L15) | III 8.1 · `Bounds.Weighted.oriented_graph` `Bounds.Weighted.fixed_graph` |
| [WeightedRealization](../Paper/Bounds/Weights/WeightedRealization.lean#L18) | III 8.1 · `Bounds.Weighted.realized_graph` `Bounds.Weighted.certified_graph` |
| [WholeMoment](../Paper/Bounds/Weights/WholeMoment.lean#L16) | III 8.1 · `Bounds.Weighted.whole_moment` |
| [FixedGridPad](../Paper/Bounds/WindowPadding/FixedGridPad.lean#L17) | Via III 10.3 · `Bounds.WindowPadding.grid_upper` `Bounds.WindowPadding.grid_nonnegative` `Bounds.WindowPadding.grid_below_budget` `Bounds.WindowPadding.witness_error` |
| [IntegerDeficit](../Paper/Bounds/WindowPadding/IntegerDeficit.lean#L14) | III 10.3 · `Bounds.WindowPadding.deficit_formula` `Bounds.WindowPadding.residue_values` `Bounds.WindowPadding.full_cap` |
| [RationalOrderLoss](../Paper/Bounds/WindowPadding/RationalOrderLoss.lean#L16) | III 10.3 · `Bounds.WindowPadding.rational_loss` |
| [JointObservables](../Paper/Bounds/WordControl/JointObservables.lean#L14) | III 11.1 · `Bounds.Words.joint_observables` |
| [MovingLines](../Paper/Bounds/WordControl/MovingLines.lean#L14) | III 11.1 · `Bounds.Words.moving_lines` |
| [GramWitness](../Paper/Bounds/WorstCase/GramWitness.lean#L17) | Via P431 · `Bounds.Worst.gram_witness`<br>P431 · `Bounds.Worst.gram_lower` |
| [InstanceBounds](../Paper/Bounds/WorstCase/InstanceBounds.lean#L18) | P403 · `Bounds.Worst.finite_groups`<br>P417 · `Bounds.Worst.gram_budget`<br>III 4.2 · `Bounds.Worst.metric_output` `Bounds.Worst.metric_budget`<br>Via III 2.1 · `Bounds.Worst.real_exact` `Bounds.Worst.complex_exact`<br>Via P406 · `Bounds.Worst.metric_exact` |
| [MaxCost](../Paper/Bounds/WorstCase/MaxCost.lean#L13) | Via III 2.1 · `Bounds.Worst.real_values` `Bounds.Worst.complex_values` `Bounds.Worst.metric_values`<br>P405 · `Bounds.Worst.maximum_sandwich` |
| [MetricWitness](../Paper/Bounds/WorstCase/MetricWitness.lean#L18) | Via P431 · `Bounds.Worst.reverse_link` `Bounds.Worst.link_member` `Bounds.Worst.hard_link` `Bounds.Worst.metric_witness_large` |
| [SameRadius](../Paper/Bounds/WorstCase/SameRadius.lean#L15) | III 2.1 · `Bounds.Worst.fresh_radius` `Bounds.Worst.same_radius` |
| [TwoScales](../Paper/Bounds/WorstCase/TwoScales.lean#L13) | P406 · `Bounds.Worst.two_scales` `Bounds.Worst.square_scale` `Bounds.Worst.gram_scale` `Bounds.Worst.metric_scale` |
| [WorstDimension](../Paper/Bounds/WorstCase/WorstDimension.lean#L18) | P431 · `Bounds.Worst.metric_lower`<br>III 2.1 · `Bounds.Worst.real_gram` `Bounds.Worst.complex_gram` `Bounds.Worst.metric` |

</details>

### Supporting results

<details>
<summary>Volume I · 3,265 theorems</summary>

| Source | Declarations and uses |
| --- | --- |
| [HalvingIntervals](../Theoretical/Foundations/AdaptiveQueries/HalvingIntervals.lean#L12) | Via I 12.1 · `FiniteTest.parallel_rank` `FiniteTest.probes_interval` `FiniteTest.adaptive_rank` |
| [RankThresholds](../Theoretical/Foundations/AdaptiveQueries/RankThresholds.lean#L13) | Via I 12.1 · `FiniteTest.integer_formula` `FiniteTest.peak_top` |
| [ShiftCoefficients](../Theoretical/Foundations/AdaptiveQueries/ShiftCoefficients.lean#L14) | Via I 12.1 · `FiniteTest.shifted_product`<br>I 12.1 · `FiniteTest.trace_determinant` |
| [BooleanSize](../Theoretical/Foundations/Alternation/BooleanSize.lean#L17) | Via P008 · `Flips.literal_correct` `Flips.match_correct` `Flips.matches_correct`<br>P008 · `Flips.circuit_correct`<br>Via P010 · `Flips.match_size` `Flips.matches_size`<br>P010 · `Flips.circuit_size` |
| [ClockEdges](../Theoretical/Foundations/Alternation/ClockEdges.lean#L14) | Via P008 · `Flips.test_history` `Flips.record_comparison`<br>P008 · `Flips.start_comparison` `Flips.start_stop` `Flips.stop_start` `Flips.stop_stop` |
| [ClockOrder](../Theoretical/Foundations/Alternation/ClockOrder.lean#L14) | Via P010 · `Flips.slot_count` `Flips.acyclic`<br>P008 · `Flips.clock_space`<br>Via P008 · `Flips.clock_step` `Flips.earlier`<br>Via P009 · `Flips.start_injective` |
| [Distinguished](../Theoretical/Foundations/Alternation/Distinguished.lean#L16) | Via P008 · `Flips.recognized`<br>Via P010 · `Flips.rejected`<br>P010 · `Flips.endpoint_bits`<br>Via P008 · `Flips.paired` `Flips.forward_pair`<br>P008 · `Flips.section_map` |
| [FiberSums](../Theoretical/Foundations/Alternation/FiberSums.lean#L14) | Via P009 · `Flips.reflect_clash` `Flips.fiber_eq`<br>Via I 2.1 · `Flips.fiber_pair` `Flips.fiber_edge`<br>P009 · `Flips.push_fits` `Flips.push_rank` `Flips.push_measurements` |
| [Opening](../Theoretical/Foundations/Alternation/Opening.lean#L16) | Via P009 · `Flips.opening` `Flips.opening_lt` `Flips.opening_nonedge`<br>P009 · `Flips.opening_map` `Flips.retract` |
| [OrthogonalFamily](../Theoretical/Foundations/Alternation/OrthogonalFamily.lean#L18) | Via I 2.1 · `Flips.family_projection`<br>P007 · `Flips.family_rank`<br>Via I 2.1 · `Flips.family_cross` `Flips.family_entries` |
| [QuantumNumber](../Theoretical/Foundations/Alternation/QuantumNumber.lean#L16) | Via I 2.1 · `Flips.size_bound`<br>I 2.1 · `Flips.quantum_maximum` |
| [ReindexGame](../Theoretical/Foundations/Alternation/ReindexGame.lean#L17) | Via I 25.2 · `Flips.by_number`<br>Via I 5.1 · `Flips.label_optimum` |
| [RowBound](../Theoretical/Foundations/Alternation/RowBound.lean#L17) | Via P025 · `Flips.row_clique`<br>Via I 5.1 · `Flips.game_fits`<br>Via P025 · `Flips.row_cap` `Flips.game_total`<br>P025 · `Flips.game_cap` `Flips.game_complete`<br>Via I 5.1 · `Flips.game_threshold` |
| [Transfer](../Theoretical/Foundations/Alternation/Transfer.lean#L16) | Via I 2.1 · `Flips.independent_le` `Flips.quantum_le` `Flips.packing_le` `Flips.three_parameters` |
| [BeforeTransport](../Theoretical/Foundations/Attained/BeforeTransport.lean#L17) | Via I 5.1 · `Attained.Aligned.before` `Attained.Aligned.injective` |
| [CircuitEval](../Theoretical/Foundations/Attained/CircuitEval.lean#L17) | Via P027 · `Attained.test_accepts` `Attained.observe` `Attained.arc_test`<br>P027 · `Attained.sign_order`<br>Via P027 · `Attained.response_digits` |
| [CircuitLogic](../Theoretical/Foundations/Attained/CircuitLogic.lean#L17) | Via P027 · `Attained.bit_equal` `Attained.test_gate` `Attained.run_network` |
| [ClockPosition](../Theoretical/Foundations/Attained/ClockPosition.lean#L16) | Via I 5.1 · `Attained.Pattern.required` `Attained.Pattern.match_iff` |
| [ClockRun](../Theoretical/Foundations/Attained/ClockRun.lean#L16) | Via I 5.1 · `Attained.forward_run` `Attained.reverse_run` `Attained.record_run` `Attained.start_run` |
| [ClockSigns](../Theoretical/Foundations/Attained/ClockSigns.lean#L19) | Via I 5.1 · `Attained.Pattern.positive` `Attained.Pattern.negative` |
| [ClockValue](../Theoretical/Foundations/Attained/ClockValue.lean#L16) | Via I 5.1 · `Attained.binary_digits` `Attained.start_true` |
| [ClockWidth](../Theoretical/Foundations/Attained/ClockWidth.lean#L14) | Via I 5.1 · `Attained.width_eq` `Attained.width_run` `Attained.length_run` |
| [CodeOrder](../Theoretical/Foundations/Attained/CodeOrder.lean#L14) | Via I 5.1 · `Attained.numbered` `Attained.read_index` `Attained.index_lt`<br>Via P027 · `Attained.index_digits` `Attained.digits_zero` `Attained.digits_max` |
| [EdgeTransport](../Theoretical/Foundations/Attained/EdgeTransport.lean#L17) | Via I 5.1 · `Attained.Aligned.complement` |
| [GameCopies](../Theoretical/Foundations/Attained/GameCopies.lean#L15) | P029 · `Attained.oddThree_size`<br>Via I 5.1 · `Attained.rectangular` `Attained.game_order` |
| [GameIndices](../Theoretical/Foundations/Attained/GameIndices.lean#L15) | Via I 5.1 · `Attained.game_edge` `Attained.game_run` |
| [LabelFold](../Theoretical/Foundations/Attained/LabelFold.lean#L15) | Via P027 · `Attained.pair_optimum` |
| [LegalTransport](../Theoretical/Foundations/Attained/LegalTransport.lean#L17) | Via I 5.1 · `Attained.coordinate_order` `Attained.Aligned.legal` |
| [MaskExist](../Theoretical/Foundations/Attained/MaskExist.lean#L14) | Via I 5.1 · `Attained.mask_exists` |
| [MaskSearch](../Theoretical/Foundations/Attained/MaskSearch.lean#L15) | Via I 5.1 · `Attained.produce_mask` |
| [NegativeCode](../Theoretical/Foundations/Attained/NegativeCode.lean#L14) | Via I 5.1 · `Attained.negative_code` |
| [PaddingValue](../Theoretical/Foundations/Attained/PaddingValue.lean#L15) | Via P027 · `Attained.no_pair_value` `Attained.reaches_cut` |
| [PairAccess](../Theoretical/Foundations/Attained/PairAccess.lean#L15) | Via P027 · `Attained.bias_eq` `Attained.bias_run` `Attained.cut_run` |
| [PairBefore](../Theoretical/Foundations/Attained/PairBefore.lean#L16) | Via P027 · `Attained.check_ordered` `Attained.check_allows` |
| [PairGraph](../Theoretical/Foundations/Attained/PairGraph.lean#L14) | Via P027 · `Attained.pairs_edge` `Attained.all_pairs_run` |
| [PairLabels](../Theoretical/Foundations/Attained/PairLabels.lean#L14) | Via P027 · `Attained.all_records` `Attained.records_bijective` `Attained.legal_exists` |
| [PairRun](../Theoretical/Foundations/Attained/PairRun.lean#L17) | Via P027 · `Attained.word_bound` `Attained.pair_bound` `Attained.head_run` `Attained.tail_run` `Attained.check_valid` `Attained.check_inhabited` |
| [PairSupport](../Theoretical/Foundations/Attained/PairSupport.lean#L16) | Via P027 · `Attained.support` `Attained.pair_equivalence` |
| [PairTransport](../Theoretical/Foundations/Attained/PairTransport.lean#L18) | Via I 5.1 · `Attained.Aligned.projective_eq` |
| [PatternOutput](../Theoretical/Foundations/Attained/PatternOutput.lean#L16) | Via I 5.1 · `Attained.Pattern.output` |
| [PatternRun](../Theoretical/Foundations/Attained/PatternRun.lean#L14) | Via I 5.1 · `Attained.patterns` |
| [PositiveCode](../Theoretical/Foundations/Attained/PositiveCode.lean#L15) | Via I 5.1 · `Attained.positive_code` |
| [ReadWord](../Theoretical/Foundations/Attained/ReadWord.lean#L16) | Via P027 · `Attained.high_bits` `Attained.digits_unique` `Attained.number_lt` `Attained.digits_lt` |
| [SignRun](../Theoretical/Foundations/Attained/SignRun.lean#L17) | Via P027 · `Attained.check_preserves` `Attained.check_passes` |
| [SignTransport](../Theoretical/Foundations/Attained/SignTransport.lean#L17) | Via I 5.1 · `Attained.Aligned.reverse` `Attained.Aligned.history` `Attained.Aligned.compatible` |
| [SlotKinds](../Theoretical/Foundations/Attained/SlotKinds.lean#L14) | Via I 5.1 · `Attained.slot_split` `Attained.tick_number` `Attained.mark_number` `Attained.test_number` `Attained.same_tick` `Attained.same_test` `Attained.mark_test` |
| [SlotOrder](../Theoretical/Foundations/Attained/SlotOrder.lean#L14) | Via I 5.1 · `Attained.slot_mono` |
| [WordLaws](../Theoretical/Foundations/Attained/WordLaws.lean#L15) | Via P027 · `Attained.head_lt` `Attained.tail_lt` `Attained.passed` `Attained.legal_iff` `Attained.before_iff` |
| [IntegerReduction](../Theoretical/Foundations/AttainedScope/IntegerReduction.lean#L15) | Via I 5.1 · `Attained.projective_nonnegative` `Attained.truncate_run`<br>I 5.1 · `Attained.truncate_at_order`<br>Via I 5.1 · `Attained.truncate_language` `Attained.natural_order` `Attained.natural_language` |
| [MatrixBounds](../Theoretical/Foundations/AttainedScope/MatrixBounds.lean#L13) | Via I 5.1 · `Attained.length_bound` `Attained.Mask.shrink` `Attained.Pattern.shrink`<br>I 5.1 · `Attained.short_patterns` |
| [BinarySize](../Theoretical/Foundations/Busy/BinarySize.lean#L15) | P200 · `Effective.length_le`<br>Via I 30.2 · `Effective.length_run`<br>P200 · `Effective.short_constant`<br>Via I 30.2 · `Effective.elapsed_le_BB` `Effective.BB_bound` `Effective.BB_mono` |
| [BusyInstances](../Theoretical/Foundations/Busy/BusyInstances.lean#L16) | Via I 29.2 · `Effective.same_size`<br>Via I 30.2 · `Effective.same_scores`<br>Via I 29.2 · `Effective.same_strict`<br>Via P205 · `Effective.same_order` `Effective.generated`<br>Via I 30.2 · `Effective.member_order`<br>Via P205 · `Effective.first_le_maximum`<br>Via P204 · `Effective.maximum_bound`<br>Via I 30.2 · `Effective.family_maximum` |
| [FiniteChoice](../Theoretical/Foundations/Busy/FiniteChoice.lean#L16) | Via P205 · `Effective.minimum_run` |
| [GraphTransport](../Theoretical/Foundations/Busy/GraphTransport.lean#L17) | Via I 30.1 · `Effective.label_join` `Effective.Samples.core_label` `Effective.Samples.pad_label` |
| [HaltTime](../Theoretical/Foundations/Busy/HaltTime.lean#L18) | Via I 27.1 · `Effective.test_output`<br>Via I 30.2 · `Effective.finish_test` `Effective.halts_finish` `Effective.finish_time`<br>P202 · `Effective.elapsed_pos`<br>Via I 30.2 · `Effective.elapsed_none`<br>Via P204 · `Effective.output_lt_elapsed`<br>Library · `Effective.elapsed_run` |
| [LabelPadding](../Theoretical/Foundations/Busy/LabelPadding.lean#L19) | Via I 30.1 · `Effective.Samples.pad_order`<br>Via P205 · `Effective.Samples.bound_eq`<br>Via P204 · `Effective.Samples.padded_score`<br>Via P205 · `Effective.Samples.base_score`<br>Via I 30.1 · `Effective.Samples.padded_value` `Effective.Separated.connected` `Effective.Separated.rho` |
| [MemberRun](../Theoretical/Foundations/Busy/MemberRun.lean#L14) | Via P200 · `Effective.eligible_indices`<br>P200 · `Effective.Uniform.members` |
| [ProgramGraphRun](../Theoretical/Foundations/Busy/ProgramGraphRun.lean#L21) | Via I 30.1 · `Effective.Samples.N_eq`<br>Via I 30.2 · `Effective.Uniform.size`<br>Via I 30.1 · `Effective.Uniform.base` `Effective.Uniform.padded`<br>Via P205 · `Effective.Uniform.bound`<br>Via I 30.2 · `Effective.radius_run`<br>Via P205 · `Effective.Aim.z_run`<br>Via P201 · `Effective.radius_nonneg`<br>Via P205 · `Effective.Aim.z_nonneg`<br>Library · `Effective.Aim.slack_nonneg` |
| [ShiftProgram](../Theoretical/Foundations/Busy/ShiftProgram.lean#L19) | Via I 30.2 · `Effective.Uniform.failure_run`<br>I 30.2 · `Effective.Uniform.reflect_program`<br>Via I 30.2 · `Effective.Uniform.strict_run` `Effective.Uniform.overhead_run` `Effective.search_length_run` |
| [SizeSignal](../Theoretical/Foundations/Busy/SizeSignal.lean#L18) | Via I 30.2 · `Effective.Uniform.tests` |
| [TimeBound](../Theoretical/Foundations/Busy/TimeBound.lean#L14) | Library · `Effective.BB_run`<br>P204 · `Effective.search_time`<br>P206 · `Effective.compute_time`<br>I 30.2 · `Effective.BB_dominates` |
| [GraphSizeShift](../Theoretical/Foundations/BusyScales/GraphSizeShift.lean#L16) | Via I 30.2 · `Effective.room_for_index` `Effective.short_invocation` |
| [ScaleOrders](../Theoretical/Foundations/BusyScales/ScaleOrders.lean#L16) | Via P204 · `Effective.before_padding`<br>P204 · `Effective.padding_bounds` `Effective.padding_mono`<br>Via I 30.2 · `Effective.inverse_upper` `Effective.inverse_at` `Effective.inverse_mono` `Effective.inverse_next` `Effective.inverse_growth`<br>P204 · `Effective.padding_growth` |
| [ScaleRuns](../Theoretical/Foundations/BusyScales/ScaleRuns.lean#L16) | Via P204 · `Effective.padding_run`<br>Via I 30.2 · `Effective.inverse_run` `Effective.size_scan` |
| [TimeDomination](../Theoretical/Foundations/BusyScales/TimeDomination.lean#L15) | Via I 30.2 · `Effective.below_busy` `Effective.dominated_larger` |
| [CompactVariation](../Theoretical/Foundations/CapExamples/CompactVariation.lean#L13) | I 6.1 · `Family.compact_variation` |
| [TicketEscape](../Theoretical/Foundations/CapExamples/TicketEscape.lean#L12) | Via I 6.2 · `Tickets.target` `Tickets.below_top` |
| [TicketLimits](../Theoretical/Foundations/CapExamples/TicketLimits.lean#L12) | Via I 6.2 · `Tickets.readings` `Tickets.growing_bounds` |
| [TicketValues](../Theoretical/Foundations/CapExamples/TicketValues.lean#L13) | Via I 6.1 · `Tickets.radius_pos`<br>Via I 6.2 · `Tickets.decreasing`<br>Via I 6.1 · `Tickets.small`<br>I 6.2 · `Tickets.offer_bound` `Tickets.sample_family` |
| [CappedSystems](../Theoretical/Foundations/ChainEndpoints/CappedSystems.lean#L13) | I 1.1 · `Flips.bounded_realizable_iff` |
| [PentagonSet](../Theoretical/Foundations/ChainEndpoints/PentagonSet.lean#L11) | Via I 3.1 · `Cycle.pentagon_set` |
| [RowPackings](../Theoretical/Foundations/ChainEndpoints/RowPackings.lean#L14) | Via I 2.1 · `Flips.deterministic_rows`<br>I 2.1 · `Flips.Measurements.columns` |
| [BlocksOrder](../Theoretical/Foundations/Chains/BlocksOrder.lean#L16) | Via I 1.1 · `Flips.unpack_mem` `Flips.unpack_chain` `Flips.unpack_count` |
| [Changes](../Theoretical/Foundations/Chains/Changes.lean#L16) | Via I 1.1 · `Flips.compress`<br>Via P003 · `Flips.two_changes`<br>Via I 1.1 · `Flips.append_top` |
| [Independent](../Theoretical/Foundations/Chains/Independent.lean#L17) | Via I 1.1 · `Flips.order_independent` `Flips.maximum_chain` |
| [PairList](../Theoretical/Foundations/Chains/PairList.lean#L17) | P003 · `Flips.pair_changes`<br>Via I 1.1 · `Flips.before_order` `Flips.count_bound` |
| [Realization](../Theoretical/Foundations/Chains/Realization.lean#L16) | Via I 1.1 · `Flips.history_refl` `Flips.history_trans`<br>I 1.1 · `Flips.realizable_iff`<br>P002 · `Flips.forward`<br>I 1.1 · `Flips.reads_unique` |
| [AssignmentRead](../Theoretical/Foundations/ClauseGraph/AssignmentRead.lean#L13) | Via I 12.1 · `ThreeCNF.read_assignment`<br>I 12.1 · `ThreeCNF.clauses_iff` `ThreeCNF.independence` |
| [ChoiceRows](../Theoretical/Foundations/ClauseGraph/ChoiceRows.lean#L14) | Via I 12.1 · `ThreeCNF.at_most_one` `ThreeCNF.size_bound` `ThreeCNF.meets_every_clause` `ThreeCNF.choose_occurrences` |
| [ClausePadding](../Theoretical/Foundations/ClauseGraph/ClausePadding.lean#L14) | Via I 12.1 · `ThreeCNF.expands_iff` `ThreeCNF.triple_entry` `ThreeCNF.triple_iff`<br>I 12.1 · `ThreeCNF.pad_iff` `ThreeCNF.padded_count`<br>Via I 12.1 · `ThreeCNF.triple_list` |
| [ConflictPrinter](../Theoretical/Foundations/ClauseGraph/ConflictPrinter.lean#L15) | I 12.1 · `ThreeCNF.print_graph`<br>Via I 12.1 · `ThreeCNF.natural_code` `ThreeCNF.print_target` `ThreeCNF.print_query` |
| [LiteralNumbers](../Theoretical/Foundations/ClauseGraph/LiteralNumbers.lean#L10) | Via I 12.1 · `ThreeCNF.clause_val` `ThreeCNF.clause_place` `ThreeCNF.literal_position`<br>I 12.1 · `ThreeCNF.adjacency`<br>Via I 12.1 · `ThreeCNF.vertices` |
| [LiteralSteps](../Theoretical/Foundations/ClauseGraph/LiteralSteps.lean#L13) | Via I 12.1 · `ThreeCNF.literal_boundary` `ThreeCNF.literal_value` `ThreeCNF.probe_entry` `ThreeCNF.bit_correct` |
| [OccurrenceReader](../Theoretical/Foundations/ClauseGraph/OccurrenceReader.lean#L15) | Via I 12.1 · `ThreeCNF.read_rows` `ThreeCNF.read_position` `ThreeCNF.read_name` `ThreeCNF.read_sign` `ThreeCNF.read_edge` |
| [PadWords](../Theoretical/Foundations/ClauseGraph/PadWords.lean#L17) | Via I 12.1 · `ThreeCNF.pad_header`<br>I 12.1 · `ThreeCNF.pad_word` |
| [QueryLength](../Theoretical/Foundations/ClauseGraph/QueryLength.lean#L17) | I 12.1 · `ThreeCNF.request_length`<br>Via I 12.1 · `ThreeCNF.request_bound` |
| [RecordPrefix](../Theoretical/Foundations/ClauseGraph/RecordPrefix.lean#L13) | Via I 12.1 · `ThreeCNF.literal_prefix` `ThreeCNF.record_injective`<br>I 12.1 · `ThreeCNF.formula_injective` `ThreeCNF.query_injective` |
| [ScalarSupport](../Theoretical/Foundations/ClauseGraph/ScalarSupport.lean#L14) | I 12.1 · `ThreeCNF.binary_projection` `ThreeCNF.scalar_support` |
| [ShortParsing](../Theoretical/Foundations/ClauseGraph/ShortParsing.lean#L17) | Via I 12.1 · `ThreeCNF.short_prefix` `ThreeCNF.short_injective` `ThreeCNF.copy_literal` `ThreeCNF.short_end` `ThreeCNF.expand_at` |
| [ShortReader](../Theoretical/Foundations/ClauseGraph/ShortReader.lean#L19) | Via I 12.1 · `ThreeCNF.quick_end` `ThreeCNF.emit_literal` `ThreeCNF.emit_expanded` `ThreeCNF.short_count` `ThreeCNF.short_position` `ThreeCNF.emit_short_list` |
| [BinaryValues](../Theoretical/Foundations/Clipping/BinaryValues.lean#L16) | Via I 14.1 · `Clip.split_fits` `Clip.merge_fits` `Clip.split_score` `Clip.optimum_add` |
| [ChooseOffset](../Theoretical/Foundations/Clipping/ChooseOffset.lean#L14) | I 29.2 · `Clip.choose_sizes` |
| [IndependentValues](../Theoretical/Foundations/Clipping/IndependentValues.lean#L16) | Via I 28.2 · `Clip.isolated_value` `Clip.isolated_endpoints`<br>Via I 29.2 · `Clip.strict_size` `Clip.plateau_value` |
| [Multiplicity](../Theoretical/Foundations/Clipping/Multiplicity.lean#L16) | Via I 29.1 · `Clip.envelope_repeat`<br>Via I 29.2 · `Clip.strict_repeat` `Clip.soft_repeat` |
| [ParallelValues](../Theoretical/Foundations/Clipping/ParallelValues.lean#L15) | Via P201 · `Clip.repeat_fits` `Clip.restrict_fits` `Clip.sum_score` `Clip.repeat_score` `Clip.optimum_repeat` |
| [UnionWindows](../Theoretical/Foundations/Clipping/UnionWindows.lean#L16) | Via I 27.1 · `Clip.optimum_le_envelope`<br>Via I 14.1 · `Clip.envelope_add`<br>I 14.1 · `Clip.strict_add` `Clip.soft_add` |
| [Alignment](../Theoretical/Foundations/Coefficients/Alignment.lean#L13) | Via III 20.3 · `Alignment.identity_field`<br>III 20.3 · `Alignment.one_column`<br>Via III 20.3 · `Alignment.gram_entry` `Alignment.match_on`<br>III 20.3 · `Alignment.align` |
| [ColumnSupport](../Theoretical/Foundations/Coefficients/ColumnSupport.lean#L13) | Via II 21.2 · `Factor.range_matrix` |
| [Density](../Theoretical/Foundations/Coefficients/Density.lean#L54) | Via P046 · `rational_projection`<br>P046 · `rational_table`<br>Via P208 · `real_to_rational`<br>P208 · `Reaches.rational_of_real`<br>Via I 8.2 · `complex_to_rational_window`<br>I 8.2 · `soft_invariant` |
| [EntryAlgebra](../Theoretical/Foundations/Coefficients/EntryAlgebra.lean#L14) | Via P524 · `Entries.zero`<br>Via P149 · `Entries.one` `Entries.add`<br>Via III 15.1 · `Entries.neg`<br>Via P149 · `Entries.sub`<br>Via P524 · `Entries.star` `Entries.mul`<br>Via III 15.1 · `Entries.smul`<br>Via P492 · `Entries.sum` |
| [FieldArithmetic](../Theoretical/Foundations/Coefficients/FieldArithmetic.lean#L11) | Via III 20.1 · `Coeff.rational_scalar`<br>Via P477 · `Coeff.add`<br>Via P291 · `Coeff.neg`<br>Via III 20.3 · `Coeff.sub` `Coeff.mul` `Coeff.conj`<br>Via P297 · `Coeff.inv`<br>Via III 20.3 · `Coeff.subfield`<br>Via II 18.2 · `Coeff.product`<br>Via P462 · `Coeff.nonsingular` `Coeff.projected` |
| [FieldSupport](../Theoretical/Foundations/Coefficients/FieldSupport.lean#L14) | Via I 2.1 · `IsProjection.mul_eq_of_range`<br>Via P302 · `field_support`<br>Via P149 · `IsProjection.reverse`<br>Via P502 · `IsProjection.diff`<br>Via II 18.2 · `field_trim` |
| [Gram](../Theoretical/Foundations/Coefficients/Gram.lean#L16) | Via P404 · `gram_unit` `columnProjection_fix`<br>Via P462 · `columnProjection_proj` `columnProjection_rank`<br>Via P149 · `projection_from_cols`<br>P149 · `columnProjection_rational` |
| [Pivot](../Theoretical/Foundations/Coefficients/Pivot.lean#L13) | Via III 14.3 · `Factor.pivot_index` `Factor.pivot_split` `Factor.pivot_drop`<br>Via III 13.1 · `Factor.pivot` |
| [PolarRank](../Theoretical/Foundations/Coefficients/PolarRank.lean#L14) | II 18.2 · `Alignment.polar_rank` |
| [Realification](../Theoretical/Foundations/Coefficients/Realification.lean#L30) | P047 · `realify_mul` `realify_star` `realify_rank`<br>Via P048 · `Fits.realify`<br>P047 · `Fits.rationalize` `realify_score`<br>P048 · `Reaches.realify`<br>I 8.2 · `real_eq_complex` `rational_eq_gaussian` |
| [Reflection](../Theoretical/Foundations/Coefficients/Reflection.lean#L13) | Via III 20.3 · `Alignment.denominator`<br>III 20.3 · `Alignment.reflection_unitary`<br>P297 · `Alignment.reflection_move` `Alignment.reflection_field` |
| [NormalCoordinates](../Theoretical/Foundations/ConcreteForms/NormalCoordinates.lean#L14) | P100 · `Forms.sqrt_frame`<br>I 17.1 · `Forms.tangent_offset` `Forms.tangent_trace` `Forms.tangent_cross` |
| [CornerLift](../Theoretical/Foundations/Corners/CornerLift.lean#L15) | Via P085 · `range_factor` `corner_lift_norm`<br>P085 · `project_to_corner` `corner_middle` `corner_cross` |
| [CornerRead](../Theoretical/Foundations/Corners/CornerRead.lean#L15) | Via I 12.2 · `frame_contraction`<br>Via II 28.1 · `corner_identity` `corner_projection`<br>Via I 12.2 · `frame_squeeze`<br>Via P085 · `corner_read`<br>P085 · `corner_compression`<br>Via II 28.1 · `rank_le_envelope`<br>Via P085 · `corner_bound`<br>Via P155 · `same_radius_bound` |
| [JoinTables](../Theoretical/Foundations/Corners/JoinTables.lean#L15) | P083 · `join_left` `join_right`<br>Via P154 · `join_cross`<br>Via P500 · `norm_reverse`<br>Via I 14.1 · `fits_join_iff`<br>Via P516 · `join_zero_left`<br>Via II 23.1 · `join_zero_right` |
| [ResidualAlgebra](../Theoretical/Foundations/Corners/ResidualAlgebra.lean#L16) | Via P057 · `Residual.half_add` `Residual.half_star`<br>P057 · `Residual.half_sum`<br>Via P057 · `Residual.half_normal`<br>P057 · `Residual.square_formula`<br>Via P302 · `Residual.corrected_normal`<br>P057 · `Residual.corrected_square`<br>Via I 14.2 · `Residual.reflect_unitary` `Residual.half_reflect`<br>P302 · `Residual.corrected_reflect` |
| [ResidualVertex](../Theoretical/Foundations/Corners/ResidualVertex.lean#L14) | P058 · `Residual.vertex_count`<br>Via P393 · `Residual.reflection_field`<br>Via III 15.2 · `Residual.complement` `Residual.complement_rank`<br>Via II 22.1 · `Residual.reflected_count`<br>P302 · `Residual.field_kernel` |
| [CliqueIndependence](../Theoretical/Foundations/Correction/CliqueIndependence.lean#L15) | Via P201 · `Correction.bound_component` `Correction.direct_sum` |
| [ComplementLines](../Theoretical/Foundations/Correction/ComplementLines.lean#L16) | Via I 28.1 · `Correction.residual_proj` `Correction.residual_left` `Correction.residual_right` `Correction.completed_clique` `Correction.completed_full` `Correction.active_clique` `Correction.completed_field` |
| [CoordinateFrame](../Theoretical/Foundations/Correction/CoordinateFrame.lean#L15) | Via I 28.1 · `Correction.col_field` `Correction.col_iso` `Correction.col_line` `Correction.line_field`<br>Via I 14.2 · `Correction.line_proj` `Correction.line_rank`<br>Via I 28.1 · `Correction.line_orth` `Correction.shift_axis` |
| [CorrectionOrder](../Theoretical/Foundations/Correction/CorrectionOrder.lean#L14) | Via I 28.1 · `Correction.correction_arithmetic` `Correction.score_bound` |
| [CorrectionScore](../Theoretical/Foundations/Correction/CorrectionScore.lean#L13) | Via I 28.1 · `Correction.occurrence_count` `Correction.exact_count` |
| [ExposedEdge](../Theoretical/Foundations/Correction/ExposedEdge.lean#L15) | Via I 28.1 · `Correction.selected_ne` `Correction.first` `Correction.second` `Correction.inject_pair` `Correction.irreflexive` `Correction.graph_iff` `Correction.pullback` `Correction.main_fits` `Correction.arm_fits` |
| [FrameCoordinates](../Theoretical/Foundations/Correction/FrameCoordinates.lean#L13) | Via I 28.1 · `Correction.enumerate_injective` `Correction.index_inj` `Correction.index_zero` `Correction.index_succ` |
| [GeneralCap](../Theoretical/Foundations/Correction/GeneralCap.lean#L16) | Via P201 · `Correction.general_cap` |
| [ReaderSlots](../Theoretical/Foundations/Correction/ReaderSlots.lean#L16) | Via I 28.1 · `Correction.slot_fits` `Correction.slot_bound` `Correction.arm_account` `Correction.loss_account` `Correction.loss_le` |
| [CountRules](../Theoretical/Foundations/Costs/CountRules.lean#L13) | Via II 22.1 · `badCount_mono`<br>Via I 14.2 · `badCount_add`<br>Via P054 · `badCount_adjoint_le`<br>P054 · `badCount_adjoint`<br>Via I 14.2 · `badCount_contract`<br>Via II 14.2 · `badCount_scalar_le`<br>P058 · `badCount_scalar`<br>Via I 14.2 · `IsProjection.badCount` |
| [OptimalCut](../Theoretical/Foundations/Costs/OptimalCut.lean#L16) | Via II 18.3 · `threshold_inverse` `badCount_le_rank`<br>I 10.1 · `best_correction`<br>P213 · `badCount_at_zero` |
| [Penalty](../Theoretical/Foundations/Costs/Penalty.lean#L13) | Via I 10.1 · `violations_zero`<br>P172 · `spectral_repair`<br>I 10.1 · `spectral_penalty`<br>Via I 10.2 · `violations_trace`<br>I 10.2 · `trace_to_window` |
| [RankComparison](../Theoretical/Foundations/Costs/RankComparison.lean#L15) | Via II 16.1 · `IsProjection.rank_of_close`<br>Via I 22.1 · `IsProjection.rank_split`<br>I 22.1 · `rank_comparison` |
| [Spectral](../Theoretical/Foundations/Costs/Spectral.lean#L14) | Via P261 · `squaredValues_sum` `badCount_trace`<br>Via II 18.3 · `diagonalized`<br>P213 · `badCount_zero`<br>Via II 17.3 · `spectral_cut` |
| [SupportBasis](../Theoretical/Foundations/Costs/SupportBasis.lean#L15) | Via III 2.1 · `subspace_columns`<br>Via P407 · `IsProjection.basis` |
| [SupportCut](../Theoretical/Foundations/Costs/SupportCut.lean#L15) | Via III 11.1 · `IsProjection.positive`<br>Via P084 · `diagonal_threshold`<br>P084 · `support_threshold` `small_complement` |
| [ActiveTrace](../Theoretical/Foundations/Dedicated/ActiveTrace.lean#L16) | I 3.1 · `Dedicated.pair_complete` `Dedicated.joint_trace`<br>Via P015 · `Dedicated.bonus_pair` |
| [CycleCharge](../Theoretical/Foundations/Dedicated/CycleCharge.lean#L11) | Via I 4.1 · `Dedicated.cycle_edges` `Dedicated.cycle_charge` |
| [FiveLines](../Theoretical/Foundations/Dedicated/FiveLines.lean#L12) | Via I 3.1 · `Dedicated.oriented`<br>P016 · `Dedicated.pentagon_trace`<br>Via I 3.1 · `Dedicated.five_edges`<br>P016 · `Dedicated.fifth_cosine`<br>I 3.1 · `Dedicated.plane_reward` |
| [UniformSlots](../Theoretical/Foundations/Dedicated/UniformSlots.lean#L14) | P015 · `Dedicated.total_bonus`<br>I 3.1 · `Dedicated.uniform_success` |
| [ClearAdjugate](../Theoretical/Foundations/Denominators/ClearAdjugate.lean#L16) | Via III 11.1 · `GridCost.gram_cast`<br>Via P462 · `GridCost.gram_nat` `GridCost.gram_adjugate` `GridCost.clear_grid` |
| [ColumnInverse](../Theoretical/Foundations/Denominators/ColumnInverse.lean#L15) | Via P462 · `GridCost.left_estimate` `GridCost.close_injective` `GridCost.integral_injective` |
| [CommonBudget](../Theoretical/Foundations/Denominators/CommonBudget.lean#L15) | Via III 11.1 · `GridCost.budget_mono_order`<br>I 9.2 · `GridCost.simultaneous_grid`<br>Via III 11.1 · `GridCost.grid_score` |
| [GramSize](../Theoretical/Foundations/Denominators/GramSize.lean#L14) | Via P051 · `GridCost.hermitian_det`<br>P051 · `GridCost.gram_bound` |
| [GridChoice](../Theoretical/Foundations/Denominators/GridChoice.lean#L16) | P051 · `GridCost.grid_projection` `GridCost.product_error` |
| [GridEntries](../Theoretical/Foundations/Denominators/GridEntries.lean#L17) | Via P051 · `GridCost.grid_pos`<br>Via P462 · `GridCost.integral_field`<br>Via P051 · `GridCost.entry_error`<br>P051 · `GridCost.grid_error`<br>Via P051 · `GridCost.rounded_size` |
| [LogBudget](../Theoretical/Foundations/Denominators/LogBudget.lean#L16) | Via I 9.3 · `GridCost.log_bits` `GridCost.mesh_bound` `GridCost.bit_bounds` |
| [MatrixEnergy](../Theoretical/Foundations/Denominators/MatrixEnergy.lean#L15) | Via III 11.1 · `GridCost.norm_le_trace` `GridCost.op_sq_le_entries` `GridCost.half_grid_bound` |
| [PlaneDifference](../Theoretical/Foundations/Denominators/PlaneDifference.lean#L14) | P051 · `GridCost.plane_square`<br>Via P462 · `GridCost.plane_close` |
| [RangeDistance](../Theoretical/Foundations/Denominators/RangeDistance.lean#L14) | P051 · `GridCost.stable_left`<br>Via P462 · `GridCost.orthogonal_part` `GridCost.range_distance` `GridCost.normalized_distance` |
| [RealBasis](../Theoretical/Foundations/Denominators/RealBasis.lean#L15) | Via P051 · `GridCost.embed_star` `GridCost.real_basis` |
| [ActiveOutcomes](../Theoretical/Foundations/DiagonalGame/ActiveOutcomes.lean#L19) | I 3.1 · `Diagonal.select_projection` `Diagonal.select_total` `Diagonal.selector_complete` `Diagonal.selector_weight` `Diagonal.vertex_success` `Diagonal.selector_average` |
| [DiagonalDeletion](../Theoretical/Foundations/DiagonalGame/DiagonalDeletion.lean#L13) | Via I 3.1 · `Diagonal.label_exists` `Diagonal.surviving_answers` `Diagonal.retained_bound` `Diagonal.active_bound` |
| [IndependentAnswers](../Theoretical/Foundations/DiagonalGame/IndependentAnswers.lean#L13) | Via I 3.1 · `Diagonal.realizes_independent` `Diagonal.optimal_slots` |
| [OrderedWins](../Theoretical/Foundations/DiagonalGame/OrderedWins.lean#L13) | Via I 3.1 · `Diagonal.ordered_pairs` `Diagonal.score_formula` |
| [OutcomeWeights](../Theoretical/Foundations/DiagonalGame/OutcomeWeights.lean#L18) | Via P015 · `Diagonal.total_left` `Diagonal.transpose_energy` `Diagonal.outcome_total` `Diagonal.weight_nonneg`<br>Via I 3.1 · `Diagonal.expected_le_one`<br>P015 · `Diagonal.expected_nonneg`<br>Via I 3.1 · `Diagonal.bounded_game` |
| [ContextRanks](../Theoretical/Foundations/EdgeContexts/ContextRanks.lean#L20) | Via I 5.1 · `Oracular.vertex_clique` `Oracular.link_clique` `Oracular.clique_count` `Oracular.split_count` `Oracular.upper_count` `Oracular.full_family` `Oracular.contexts_full` |
| [ProductAnswers](../Theoretical/Foundations/EdgeContexts/ProductAnswers.lean#L19) | Via I 5.1 · `Oracular.product_projection` `Oracular.product_support` `Oracular.product_fits` `Oracular.product_complete` |
| [ReadContexts](../Theoretical/Foundations/EdgeContexts/ReadContexts.lean#L18) | I 5.1 · `Oracular.singleton_action` `Oracular.endpoint_marginal` `Oracular.product_marginal` `Oracular.link_test` `Oracular.read_measurement` |
| [BelowOne](../Theoretical/Foundations/EdgeOrders/BelowOne.lean#L14) | I 8.1 · `OrderAudit.edge_totals` `OrderAudit.one_short` |
| [BranchLayout](../Theoretical/Foundations/EffectiveCuts/BranchLayout.lean#L14) | Via I 29.2 · `Effective.label_union_right` `Effective.UnitGraph.label_branch` |
| [BranchRuns](../Theoretical/Foundations/EffectiveCuts/BranchRuns.lean#L17) | Via I 28.2 · `Effective.Run.branch`<br>Via I 29.3 · `Effective.Run.mass` `Effective.Run.raise`<br>Via I 28.3 · `Effective.Run.reverse`<br>Via I 29.2 · `Effective.UnitGraph.size_room`<br>Via I 29.3 · `Effective.UnitGraph.in_zone` |
| [DualLevels](../Theoretical/Foundations/EffectiveCuts/DualLevels.lean#L14) | Via P186 · `Effective.HardPiTwo.negative`<br>Via P185 · `Effective.CompletePiTwo.negative`<br>Via P195 · `Effective.HardPiTwo.reduce` |
| [InputCoding](../Theoretical/Foundations/EffectiveCuts/InputCoding.lean#L18) | Via I 28.2 · `Effective.check_colouring` `Effective.Colouring.partition` `Effective.Colouring.cap` `Effective.supply_colouring` |
| [MultipleShift](../Theoretical/Foundations/EffectiveCuts/MultipleShift.lean#L13) | I 29.2 · `Effective.Run.multiple` |
| [RationalNumbers](../Theoretical/Foundations/EffectiveCuts/RationalNumbers.lean#L13) | Via I 29.2 · `Effective.rational_pair` `Effective.Run.denominators` |
| [SignedNumber](../Theoretical/Foundations/EffectiveCuts/SignedNumber.lean#L13) | Via I 29.2 · `Effective.Run.clears` |
| [UnitPacking](../Theoretical/Foundations/EffectiveCuts/UnitPacking.lean#L13) | Via I 28.3 · `Effective.label_join_both` |
| [ComplementRun](../Theoretical/Foundations/EffectiveGraphs/ComplementRun.lean#L15) | Via I 29.2 · `Effective.Run.empty`<br>Via I 30.1 · `Effective.Run.complement` `Effective.Run.clique` |
| [CountGraph](../Theoretical/Foundations/EffectiveGraphs/CountGraph.lean#L13) | Via I 29.1 · `Effective.mask_bound` `Effective.Graph.numbered` |
| [EdgeRead](../Theoretical/Foundations/EffectiveGraphs/EdgeRead.lean#L16) | Via I 5.1 · `Effective.Graph.at_fin` `Effective.Graph.edges` `Effective.Graph.same` `Effective.Run.order`<br>Via P257 · `Effective.Run.bit`<br>Via I 29.1 · `Effective.Run.fromBits` `Effective.edges_of_bits`<br>Via I 5.1 · `Effective.reads_edge` `Effective.Run.edge` |
| [GraphJoin](../Theoretical/Foundations/EffectiveGraphs/GraphJoin.lean#L15) | Via I 30.1 · `Effective.join_complement` `Effective.Run.join` |
| [GraphRun](../Theoretical/Foundations/EffectiveGraphs/GraphRun.lean#L16) | Via II 32.3 · `Effective.family_equality`<br>Via I 5.1 · `Effective.Run.graph`<br>Via II 32.3 · `Effective.Run.geq` |
| [GraphUnion](../Theoretical/Foundations/EffectiveGraphs/GraphUnion.lean#L16) | Via I 29.2 · `Effective.union_adj` `Effective.Run.union` |
| [LabelEquivalences](../Theoretical/Foundations/EffectiveGraphs/LabelEquivalences.lean#L17) | Via II 28.1 · `Effective.iso_scores`<br>Via II 31.1 · `Effective.iso_equal`<br>Via I 28.1 · `Effective.label_scores`<br>Via I 27.1 · `Effective.label_optimum`<br>Via P255 · `Effective.label_envelope`<br>P255 · `Effective.label_strict` `Effective.label_soft`<br>Via I 29.1 · `Effective.label_capped`<br>Via I 28.1 · `Effective.label_adj`<br>Via I 30.1 · `Effective.label_connected` |
| [PartitionRun](../Theoretical/Foundations/EffectiveGraphs/PartitionRun.lean#L15) | Via I 28.1 · `Effective.Run.graph_fin` |
| [PermutationLaw](../Theoretical/Foundations/EffectiveGraphs/PermutationLaw.lean#L14) | Via P200 · `Effective.isomorphism_test` |
| [PermutationRead](../Theoretical/Foundations/EffectiveGraphs/PermutationRead.lean#L16) | Via P200 · `Effective.Run.isomorphic` |
| [RepeatRun](../Theoretical/Foundations/EffectiveGraphs/RepeatRun.lean#L15) | Via I 28.3 · `Effective.copies_adj` `Effective.Run.copies` |
| [AssignmentExtension](../Theoretical/Foundations/EtrInput/AssignmentExtension.lean#L11) | I 12.3 · `EtrInput.Arithmetic.eval_congr`<br>I 12.1 · `EtrInput.finiteEquality_iff`<br>I 12.3 · `EtrInput.finiteRoot_iff` `EtrInput.row_congr` `EtrInput.finiteInversion_iff` |
| [ClauseWords](../Theoretical/Foundations/EtrInput/ClauseWords.lean#L15) | Via I 12.3 · `EtrInput.row_prefix` `EtrInput.rows_injective`<br>I 12.3 · `EtrInput.write_injective`<br>Via I 12.3 · `EtrInput.positive_row` |
| [ConversionSizes](../Theoretical/Foundations/EtrInput/ConversionSizes.lean#L16) | Via I 12.3 · `EtrInput.formula_length` `EtrInput.clause_length` `EtrInput.list_length`<br>I 12.3 · `EtrInput.compact_length` |
| [EquationWords](../Theoretical/Foundations/EtrInput/EquationWords.lean#L14) | Via I 12.3 · `EtrInput.original` `EtrInput.replaced` `EtrInput.token_length` `EtrInput.token_count` |
| [FlatRecords](../Theoretical/Foundations/EtrInput/FlatRecords.lean#L14) | Via I 12.3 · `EtrInput.flatten_prefix` `EtrInput.emit_records` |
| [FormulaRead](../Theoretical/Foundations/EtrInput/FormulaRead.lean#L16) | Via I 12.3 · `EtrInput.end_token` `EtrInput.token_output` |
| [LocateRecords](../Theoretical/Foundations/EtrInput/LocateRecords.lean#L17) | Via I 12.3 · `EtrInput.present_record` `EtrInput.locate` |
| [NameWords](../Theoretical/Foundations/EtrInput/NameWords.lean#L18) | Via I 12.3 · `EtrInput.read_count` `EtrInput.row_position` `EtrInput.quick_begin` `EtrInput.read_slot` |
| [PrintIndices](../Theoretical/Foundations/EtrInput/PrintIndices.lean#L15) | Via I 12.3 · `EtrInput.column_code` `EtrInput.emit_clause`<br>I 12.3 · `EtrInput.compact_emit` |
| [ReadAddress](../Theoretical/Foundations/EtrInput/ReadAddress.lean#L17) | Via I 12.1 · `EtrInput.equal_bits`<br>Via I 12.3 · `EtrInput.quick_address` |
| [ReadLiterals](../Theoretical/Foundations/EtrInput/ReadLiterals.lean#L14) | Via I 12.3 · `EtrInput.slice_read`<br>Via I 12.1 · `EtrInput.field_read`<br>Via I 12.3 · `EtrInput.emit_slice`<br>Via I 12.1 · `EtrInput.emit_word` |
| [RewriteFormula](../Theoretical/Foundations/EtrInput/RewriteFormula.lean#L15) | Via I 12.3 · `EtrInput.before_end`<br>I 12.3 · `EtrInput.rewrite_emit` |
| [ScanAddress](../Theoretical/Foundations/EtrInput/ScanAddress.lean#L16) | I 12.3 · `EtrInput.address_count`<br>Via I 12.3 · `EtrInput.known_slot` `EtrInput.field_slot` `EtrInput.restore_field` |
| [ScanClause](../Theoretical/Foundations/EtrInput/ScanClause.lean#L17) | Via I 12.3 · `EtrInput.row_tag_length` `EtrInput.end_clause` `EtrInput.field_three` `EtrInput.name_in_row` `EtrInput.slot_read` |
| [SkipFields](../Theoretical/Foundations/EtrInput/SkipFields.lean#L16) | Via I 12.1 · `EtrInput.after_unary` `EtrInput.after_field` `EtrInput.quick_unary` `EtrInput.quick_field`<br>Via I 12.3 · `EtrInput.quick_unaries` `EtrInput.quick_fields` |
| [SolveNamed](../Theoretical/Foundations/EtrInput/SolveNamed.lean#L14) | Via I 12.3 · `EtrInput.pull_row` `EtrInput.push_row`<br>I 12.3 · `EtrInput.compaction` |
| [SymbolPositions](../Theoretical/Foundations/EtrInput/SymbolPositions.lean#L15) | Via I 12.3 · `EtrInput.quick_symbol` `EtrInput.emit_symbol` `EtrInput.token_position` |
| [SyntaxEquations](../Theoretical/Foundations/EtrInput/SyntaxEquations.lean#L15) | Via I 12.3 · `EtrInput.name_unique` `EtrInput.evaluate`<br>I 12.3 · `EtrInput.equation_iff`<br>Via I 12.3 · `EtrInput.text_prefix`<br>I 12.3 · `EtrInput.text_injective` |
| [TokenLengths](../Theoretical/Foundations/EtrInput/TokenLengths.lean#L15) | Via I 12.3 · `EtrInput.advance_list` `EtrInput.step_key` `EtrInput.step_rational` |
| [WordSource](../Theoretical/Foundations/EtrInput/WordSource.lean#L15) | I 12.3 · `EtrInput.restrict_machine` |
| [CliqueSpan](../Theoretical/Foundations/FiberWindow/CliqueSpan.lean#L18) | I 2.1 · `Flips.clique_span` |
| [FoldEstimate](../Theoretical/Foundations/FiberWindow/FoldEstimate.lean#L20) | Via I 2.1 · `Flips.bounded_span`<br>I 2.1 · `Flips.fold_at_window` |
| [FoldLimit](../Theoretical/Foundations/FiberWindow/FoldLimit.lean#L17) | Via I 2.1 · `Flips.packing_window_le`<br>Via I 4.1 · `Flips.fiber_max`<br>I 2.1 · `Flips.section_window_le`<br>Via I 4.1 · `Flips.small_fiber_window`<br>I 4.1 · `Flips.soft_fold_le` |
| [ImageBound](../Theoretical/Foundations/FiberWindow/ImageBound.lean#L17) | Via I 2.1 · `Flips.removed_test` `Flips.image_test` |
| [ImageEntries](../Theoretical/Foundations/FiberWindow/ImageEntries.lean#L17) | Via I 2.1 · `Flips.image_entries` `Flips.span_add` `Flips.span_test_sum` |
| [SpanBound](../Theoretical/Foundations/FiberWindow/SpanBound.lean#L18) | Via I 2.1 · `Flips.span_bound_step` `Flips.bound_extension` |
| [UnitIndependence](../Theoretical/Foundations/FiberWindow/UnitIndependence.lean#L15) | Via I 25.2 · `Flips.independent_side` `Flips.strict_fold_le`<br>I 25.2 · `Flips.label_values` |
| [DoubleAdjoin](../Theoretical/Foundations/FieldObstruction/DoubleAdjoin.lean#L11) | Via I 24.4 · `RankCost.real_simple_degree` `RankCost.both_degrees` |
| [ImaginaryDegree](../Theoretical/Foundations/FieldObstruction/ImaginaryDegree.lean#L12) | Via I 24.4 · `RankCost.fixed_simple` `RankCost.imaginary_degree` `RankCost.imaginary_over_rationals` `RankCost.imaginary_over_real_root` |
| [ClauseCode](../Theoretical/Foundations/FiniteDecision/ClauseCode.lean#L13) | Via I 12.3 · `FiniteTest.clause_prefix` `FiniteTest.clauses_injective` `FiniteTest.inversion_injective` |
| [ClauseNumbers](../Theoretical/Foundations/FiniteDecision/ClauseNumbers.lean#L14) | Via I 12.3 · `FiniteTest.slot_valid` `FiniteTest.clause_valid` `FiniteTest.empty_clause` `FiniteTest.tape_onto` |
| [CommutingCharacter](../Theoretical/Foundations/FiniteDecision/CommutingCharacter.lean#L19) | Via I 12.3 · `FiniteTest.inverse_commutes` `FiniteTest.coordinates_commute` `FiniteTest.inverse_scalars` `FiniteTest.factor_coordinates` |
| [ContractiveCharacter](../Theoretical/Foundations/FiniteDecision/ContractiveCharacter.lean#L18) | Via I 12.3 · `FiniteTest.character_bound` |
| [CurveEval](../Theoretical/Foundations/FiniteDecision/CurveEval.lean#L15) | Via I 12.3 · `FiniteTest.row_curve` `FiniteTest.graph_curve` `FiniteTest.output_curve` `FiniteTest.length_curve` `FiniteTest.term_curve` |
| [DummyAxis](../Theoretical/Foundations/FiniteDecision/DummyAxis.lean#L14) | Via I 12.3 · `FiniteTest.unitary_sum` `FiniteTest.skew_square` `FiniteTest.skew_det` `FiniteTest.skew_even` |
| [ElementLaws](../Theoretical/Foundations/FiniteDecision/ElementLaws.lean#L15) | Via I 12.3 · `FiniteTest.Clause.push` `FiniteTest.Clause.pull` `FiniteTest.map_affine` |
| [ElevenQuota](../Theoretical/Foundations/FiniteDecision/ElevenQuota.lean#L20) | Via I 12.2 · `FiniteTest.auxiliary_size` `FiniteTest.wire_count` `FiniteTest.support_count` `FiniteTest.mark_count` `FiniteTest.quota_bound` |
| [EnumerationBounds](../Theoretical/Foundations/FiniteDecision/EnumerationBounds.lean#L16) | Via I 12.3 · `FiniteTest.fields_size` `FiniteTest.vertex_cost` `FiniteTest.bounded_print` |
| [ExpressionCode](../Theoretical/Foundations/FiniteDecision/ExpressionCode.lean#L14) | Via I 12.3 · `FiniteTest.term_prefix` `FiniteTest.expression_injective` `FiniteTest.expression_size` |
| [FractionCode](../Theoretical/Foundations/FiniteDecision/FractionCode.lean#L16) | Via III 8.1 · `FiniteTest.binary_prefix`<br>Via I 12.1 · `FiniteTest.rat_prefix` |
| [GraphCode](../Theoretical/Foundations/FiniteDecision/GraphCode.lean#L13) | Via I 12.3 · `FiniteTest.flatten_blocks` `FiniteTest.graph_injective`<br>Via I 12.2 · `FiniteTest.flattened_length`<br>Via I 12.1 · `FiniteTest.graph_length` |
| [LiftScalar](../Theoretical/Foundations/FiniteDecision/LiftScalar.lean#L14) | Via I 12.3 · `FiniteTest.lift_real_solution` |
| [ListCost](../Theoretical/Foundations/FiniteDecision/ListCost.lean#L14) | Via I 12.3 · `FiniteTest.product_list` `FiniteTest.cost_lengths` |
| [PrefixCode](../Theoretical/Foundations/FiniteDecision/PrefixCode.lean#L15) | Via I 12.3 · `FiniteTest.unit_prefix`<br>Via III 8.1 · `FiniteTest.field_prefix`<br>Via I 12.3 · `FiniteTest.unit_length` |
| [ProgramSize](../Theoretical/Foundations/FiniteDecision/ProgramSize.lean#L15) | Via I 12.3 · `FiniteTest.base_22` `FiniteTest.printed_size` |
| [RealEven](../Theoretical/Foundations/FiniteDecision/RealEven.lean#L14) | Via I 12.3 · `FiniteTest.real_star`<br>I 12.3 · `FiniteTest.even_model` |
| [ReductionClosure](../Theoretical/Foundations/FiniteDecision/ReductionClosure.lean#L13) | Via I 12.3 · `FiniteTest.Reduces.trans`<br>Via P076 · `FiniteTest.Reduces.one`<br>Via I 12.3 · `FiniteTest.complete_from_inversion` |
| [RelabelPrint](../Theoretical/Foundations/FiniteDecision/RelabelPrint.lean#L16) | Via I 12.3 · `FiniteTest.numbered_scores` `FiniteTest.ratio_iff` |
| [RowIdentity](../Theoretical/Foundations/FiniteDecision/RowIdentity.lean#L13) | Via I 12.3 · `FiniteTest.row_identity_of_lists` `FiniteTest.rows_unique` `FiniteTest.layout_unique` |
| [SignalEval](../Theoretical/Foundations/FiniteDecision/SignalEval.lean#L17) | Via I 12.3 · `FiniteTest.ring_eval` `FiniteTest.difference_zero` `FiniteTest.read_signal` `FiniteTest.read_clause` `FiniteTest.read_all` |
| [SignalScalar](../Theoretical/Foundations/FiniteDecision/SignalScalar.lean#L13) | Via I 12.3 · `FiniteTest.affine_scalar` `FiniteTest.scalar_range` `FiniteTest.phase_lift`<br>Via I 12.2 · `FiniteTest.embed_unitary`<br>Via I 12.3 · `FiniteTest.embed_signal` |
| [SignalSize](../Theoretical/Foundations/FiniteDecision/SignalSize.lean#L14) | Via I 12.3 · `FiniteTest.bounded_list` `FiniteTest.template_bound`<br>I 12.3 · `FiniteTest.presentation_budget` |
| [TapeRead](../Theoretical/Foundations/FiniteDecision/TapeRead.lean#L13) | Via I 12.3 · `FiniteTest.tape_vars` `FiniteTest.tape_count` `FiniteTest.normalized` `FiniteTest.read_position` |
| [TapeRuns](../Theoretical/Foundations/FiniteDecision/TapeRuns.lean#L15) | Via I 12.3 · `FiniteTest.normalized_run` `FiniteTest.count_run` `FiniteTest.position_run` |
| [TermBounds](../Theoretical/Foundations/FiniteDecision/TermBounds.lean#L14) | Via III 8.1 · `FiniteTest.binary_size`<br>Via I 12.1 · `FiniteTest.size_bound`<br>Via I 12.3 · `FiniteTest.ratio_numerator` `FiniteTest.ratio_denominator` `FiniteTest.ratio_width` |
| [TraceCharacter](../Theoretical/Foundations/FiniteDecision/TraceCharacter.lean#L18) | I 12.3 · `FiniteTest.trace_character` |
| [TraceSpace](../Theoretical/Foundations/FiniteDecision/TraceSpace.lean#L18) | Via I 12.3 · `FiniteTest.trace_core` `FiniteTest.trace_bounded` `FiniteTest.trace_unitary` `FiniteTest.trace_nontrivial` |
| [VariableCode](../Theoretical/Foundations/FiniteDecision/VariableCode.lean#L14) | Via I 12.3 · `FiniteTest.key_prefix` |
| [ZeroPrice](../Theoretical/Foundations/FiniteDecision/ZeroPrice.lean#L17) | Via I 12.2 · `FiniteTest.zero_cost` |
| [ClockImage](../Theoretical/Foundations/FiniteImages/ClockImage.lean#L13) | Via P096 · `RootTable.tone_pair` `RootTable.shifts_mul` `RootTable.shift_pair`<br>P095 · `RootTable.tone_commutes` `RootTable.reverse_commutes`<br>Via P096 · `RootTable.scalar_value`<br>Via I 16.1 · `RootTable.scalar_central`<br>P096 · `RootTable.scalar_order` `RootTable.image_main` |
| [ImageLetters](../Theoretical/Foundations/FiniteImages/ImageLetters.lean#L16) | Via P096 · `RootTable.image_singleton` `RootTable.image_two`<br>P096 · `RootTable.image_internal` |
| [ImageSigns](../Theoretical/Foundations/FiniteImages/ImageSigns.lean#L13) | P096 · `RootTable.turn_formula`<br>Via P096 · `RootTable.turn_diagonal` `RootTable.all_three`<br>Via P337 · `RootTable.signs_product`<br>Via P096 · `RootTable.image_swap`<br>P096 · `RootTable.image_pair` `RootTable.image_diagonal` |
| [Rotation](../Theoretical/Foundations/FiniteImages/Rotation.lean#L14) | Via P121 · `RootTable.paired_mul` `RootTable.paired_star` `RootTable.paired_trace` `RootTable.paired_one` `RootTable.rotation_star` `RootTable.rotation_inverse` `RootTable.rotation_unitary` `RootTable.rotation_sum` `RootTable.rotation_quartic` `RootTable.signPair_sq` `RootTable.signPair_star` `RootTable.reflected_rotation` `RootTable.reflected_trace` `RootTable.difference_of_reflection`<br>P121 · `RootTable.optimal_rotation` |
| [ScalarPhase](../Theoretical/Foundations/FiniteImages/ScalarPhase.lean#L13) | Via P097 · `RootTable.circular_point`<br>Via II 23.1 · `RootTable.circle_unit`<br>Via P097 · `RootTable.chord_bound`<br>P097 · `RootTable.angle_round` `RootTable.unit_power_diff` `RootTable.small_scalar` |
| [Sector](../Theoretical/Foundations/FiniteImages/Sector.lean#L12) | Via I 16.1 · `RootTable.winding_spec` `RootTable.central_acts` `RootTable.compatible_phase` `RootTable.cycle_mul` `RootTable.cycle_one` `RootTable.cycle_central` `RootTable.sector_one` `RootTable.sector_central` `RootTable.sector_mul` `RootTable.sector_unitary` |
| [TableImage](../Theoretical/Foundations/FiniteImages/TableImage.lean#L12) | Via P095 · `RootTable.slot_zero` `RootTable.centre_zero` `RootTable.slot_add` `RootTable.centre_add`<br>P095 · `RootTable.centre_bracket`<br>Via P096 · `RootTable.slot_single`<br>Via P095 · `RootTable.table_one`<br>P095 · `RootTable.table_product`<br>Via P095 · `RootTable.left_image` `RootTable.right_image`<br>P095 · `RootTable.realize_tables` |
| [WordImage](../Theoretical/Foundations/FiniteImages/WordImage.lean#L12) | Via P096 · `RootTable.read_append`<br>Via P337 · `RootTable.read_reverse` `RootTable.read_comm`<br>Via P096 · `RootTable.read_single`<br>Via P337 · `RootTable.read_comm_eq`<br>P096 · `RootTable.read_transvection`<br>Via P096 · `RootTable.diagonal_placed` `RootTable.placed_mul` |
| [OnePrunedStep](../Theoretical/Foundations/FiniteTape/OnePrunedStep.lean#L14) | Via I 12.3 · `FiniteTape.forget_update` `FiniteTape.forget_injective` `FiniteTape.erase_injective` `FiniteTape.one_step` |
| [PrunedOutput](../Theoretical/Foundations/FiniteTape/PrunedOutput.lean#L17) | Via I 12.3 · `FiniteTape.erase_step` `FiniteTape.many_steps` `FiniteTape.erase_init` `FiniteTape.erase_halt` |
| [SupportedReduction](../Theoretical/Foundations/FiniteTape/SupportedReduction.lean#L15) | Via I 12.3 · `FiniteTape.support`<br>I 12.3 · `FiniteTape.finite_machine` `FiniteTape.step_iff` `FiniteTape.pipeline_iff` |
| [AllConstraint](../Theoretical/Foundations/FiniteTest/AllConstraint.lean#L15) | Via P066 · `FiniteTest.check_formula` |
| [ArrayConstructor](../Theoretical/Foundations/FiniteTest/ArrayConstructor.lean#L16) | Via I 12.1 · `FiniteTest.Draws.run`<br>Via P330 · `FiniteTest.emit_coords`<br>Via I 12.1 · `FiniteTest.emit_input` `FiniteTest.Draws.adjoint`<br>Via P330 · `FiniteTest.emit_target` |
| [ArrayProduct](../Theoretical/Foundations/FiniteTest/ArrayProduct.lean#L16) | Via I 12.1 · `FiniteTest.Draws.add` `FiniteTest.Draws.mul`<br>Via P330 · `FiniteTest.Draws.equalities`<br>Via I 12.1 · `FiniteTest.Draws.imaginary` `FiniteTest.Draws.norm` |
| [CapRun](../Theoretical/Foundations/FiniteTest/CapRun.lean#L13) | Via I 29.3 · `FiniteTest.cap_run` |
| [EdgesCheck](../Theoretical/Foundations/FiniteTest/EdgesCheck.lean#L16) | Via P066 · `FiniteTest.indexed_edge` `FiniteTest.edge_check` `FiniteTest.edges_check` |
| [EncodeEquations](../Theoretical/Foundations/FiniteTest/EncodeEquations.lean#L16) | Via I 12.1 · `FiniteTest.emit_vertex` `FiniteTest.emit_edge` `FiniteTest.emit_trace` `FiniteTest.emit_margin` |
| [EncodeFormula](../Theoretical/Foundations/FiniteTest/EncodeFormula.lean#L15) | Via I 12.1 · `FiniteTest.emit_formula` `FiniteTest.emit_cap` |
| [EncodeOrder](../Theoretical/Foundations/FiniteTest/EncodeOrder.lean#L14) | I 12.1 · `FiniteTest.query_decidable` |
| [FactorTerms](../Theoretical/Foundations/FiniteTest/FactorTerms.lean#L13) | Via P066 · `FiniteTest.edge_factors` |
| [FormulaMatrices](../Theoretical/Foundations/FiniteTest/FormulaMatrices.lean#L16) | Via II 21.3 · `FiniteTest.entries_zero`<br>Via P066 · `FiniteTest.imag_zero` `FiniteTest.norm_zero_test` |
| [GapFactor](../Theoretical/Foundations/FiniteTest/GapFactor.lean#L17) | Via P066 · `FiniteTest.factor_norm` |
| [GridSearch](../Theoretical/Foundations/FiniteTest/GridSearch.lean#L14) | I 12.1 · `FiniteTest.finite_search` |
| [LengthBase](../Theoretical/Foundations/FiniteTest/LengthBase.lean#L15) | P066 · `FiniteTest.size_weight`<br>Via I 12.3 · `FiniteTest.allowance_zero` `FiniteTest.allowance_mono` `FiniteTest.allowance_min`<br>Via I 12.1 · `FiniteTest.allowance_next`<br>Via I 12.3 · `FiniteTest.allowance_large` `FiniteTest.const_weight` `FiniteTest.plus_weight` `FiniteTest.gap_weight` |
| [LengthEdge](../Theoretical/Foundations/FiniteTest/LengthEdge.lean#L13) | Via I 12.3 · `FiniteTest.edge_weight` |
| [LengthEntries](../Theoretical/Foundations/FiniteTest/LengthEntries.lean#L15) | Via I 12.3 · `FiniteTest.square_weight` `FiniteTest.target_weight` `FiniteTest.MatrixBound.equalities` `FiniteTest.MatrixBound.imaginary` `FiniteTest.MatrixBound.norm` |
| [LengthFormula](../Theoretical/Foundations/FiniteTest/LengthFormula.lean#L15) | Via I 12.3 · `FiniteTest.formula_weight`<br>Via I 12.1 · `FiniteTest.cap_weight` |
| [LengthInput](../Theoretical/Foundations/FiniteTest/LengthInput.lean#L15) | Via I 12.3 · `FiniteTest.coords_weight` `FiniteTest.input_weight` `FiniteTest.formula_sizes` |
| [LengthMatrix](../Theoretical/Foundations/FiniteTest/LengthMatrix.lean#L15) | Via I 12.3 · `FiniteTest.MatrixBound.loosen` `FiniteTest.MatrixBound.add` `FiniteTest.MatrixBound.adjoint` `FiniteTest.MatrixBound.mul` `FiniteTest.MatrixBound.gram` |
| [LengthPair](../Theoretical/Foundations/FiniteTest/LengthPair.lean#L15) | Via I 12.3 · `FiniteTest.PartBound.loosen` `FiniteTest.PartBound.sum` `FiniteTest.PartBound.adj` `FiniteTest.PartBound.mul` `FiniteTest.PartBound.gap` `FiniteTest.parts_total` |
| [LengthScore](../Theoretical/Foundations/FiniteTest/LengthScore.lean#L13) | Via I 12.3 · `FiniteTest.total_weight` |
| [LengthSum](../Theoretical/Foundations/FiniteTest/LengthSum.lean#L15) | Via I 12.3 · `FiniteTest.sum_weight`<br>Via I 12.1 · `FiniteTest.prod_weight` `FiniteTest.bounded_total`<br>Via I 12.3 · `FiniteTest.term_total_weight` |
| [LengthVertex](../Theoretical/Foundations/FiniteTest/LengthVertex.lean#L15) | Via I 12.3 · `FiniteTest.vertex_weight` |
| [MatrixLaws](../Theoretical/Foundations/FiniteTest/MatrixLaws.lean#L15) | Via II 21.3 · `FiniteTest.prod_value`<br>Via P066 · `FiniteTest.sum_value`<br>Via II 21.3 · `FiniteTest.conj_value` `FiniteTest.csum_value`<br>Via P066 · `FiniteTest.plus_value`<br>Via II 21.3 · `FiniteTest.adj_value` `FiniteTest.times_eval` `FiniteTest.target_value` |
| [OrderCompletion](../Theoretical/Foundations/FiniteTest/OrderCompletion.lean#L17) | Via I 12.1 · `FiniteTest.decoded_coordinates`<br>I 12.1 · `FiniteTest.sample_order` |
| [PairConstructor](../Theoretical/Foundations/FiniteTest/PairConstructor.lean#L16) | Via I 12.1 · `FiniteTest.emit_prod` `FiniteTest.emit_sum`<br>Via P330 · `FiniteTest.emit_gap`<br>Via I 12.1 · `FiniteTest.emit_csum` |
| [PeakQuery](../Theoretical/Foundations/FiniteTest/PeakQuery.lean#L14) | Via I 29.2 · `FiniteTest.value_eq`<br>Via I 12.1 · `FiniteTest.atRank_spec` `FiniteTest.peak_spec` |
| [QueryMeaning](../Theoretical/Foundations/FiniteTest/QueryMeaning.lean#L14) | P066 · `FiniteTest.formula_iff`<br>Via I 12.1 · `FiniteTest.threshold_iff` |
| [QueryRun](../Theoretical/Foundations/FiniteTest/QueryRun.lean#L14) | Via I 12.1 · `FiniteTest.atRank_run` `FiniteTest.peak_run` `FiniteTest.value_run` |
| [ReadSyntax](../Theoretical/Foundations/FiniteTest/ReadSyntax.lean#L14) | Via P330 · `FiniteTest.run_coord`<br>Via I 12.1 · `FiniteTest.run_const` `FiniteTest.run_plus`<br>Via P330 · `FiniteTest.run_times` |
| [TableExtract](../Theoretical/Foundations/FiniteTest/TableExtract.lean#L16) | Via P066 · `FiniteTest.extract` |
| [TablePack](../Theoretical/Foundations/FiniteTest/TablePack.lean#L18) | Via P066 · `FiniteTest.compile_witness` |
| [TableWitness](../Theoretical/Foundations/FiniteTest/TableWitness.lean#L16) | Via P066 · `FiniteTest.table_unpack` `FiniteTest.factor_unpack` `FiniteTest.slack_unpack` |
| [TermConstructor](../Theoretical/Foundations/FiniteTest/TermConstructor.lean#L15) | Via I 12.1 · `FiniteTest.term_sum` `FiniteTest.term_prod`<br>Via P330 · `FiniteTest.term_neg` `FiniteTest.term_sq` `FiniteTest.term_gap` |
| [TraceFormula](../Theoretical/Foundations/FiniteTest/TraceFormula.lean#L14) | Via P066 · `FiniteTest.traces_value` `FiniteTest.const_sum` `FiniteTest.score_check` |
| [TraceSlack](../Theoretical/Foundations/FiniteTest/TraceSlack.lean#L16) | Via P066 · `FiniteTest.margin_sufficient` `FiniteTest.margin_exists` |
| [VertexCheck](../Theoretical/Foundations/FiniteTest/VertexCheck.lean#L16) | Via P066 · `FiniteTest.field_check` `FiniteTest.vertex_check` `FiniteTest.vertices_check` |
| [ZeroLaws](../Theoretical/Foundations/FiniteTest/ZeroLaws.lean#L15) | Via II 21.3 · `FiniteTest.num_value`<br>Via I 12.1 · `FiniteTest.any_value` `FiniteTest.any_zero`<br>Via II 21.3 · `FiniteTest.neg_value` `FiniteTest.sq_value` `FiniteTest.gap_value` `FiniteTest.gap_zero` `FiniteTest.plus_zero` `FiniteTest.total_zero` |
| [ExpandCopies](../Theoretical/Foundations/FiniteTestAssembly/ExpandCopies.lean#L16) | Via I 12.2 · `Template.feasible_link` `Template.unlink` `Template.short_sum` |
| [ExpandCost](../Theoretical/Foundations/FiniteTestAssembly/ExpandCost.lean#L16) | Via I 12.2 · `Template.summed_defects` |
| [ExpandLegible](../Theoretical/Foundations/FiniteTestAssembly/ExpandLegible.lean#L15) | Via I 12.2 · `Bounded.Legible.withLinks` |
| [ExpandOutput](../Theoretical/Foundations/FiniteTestAssembly/ExpandOutput.lean#L18) | Via I 12.2 · `Template.local_lift` `Template.family_lift` |
| [ExpandPrice](../Theoretical/Foundations/FiniteTestAssembly/ExpandPrice.lean#L19) | Via I 12.2 · `Template.family_price` `Template.family_limit` `Template.family_zero` |
| [ExpandValue](../Theoretical/Foundations/FiniteTestAssembly/ExpandValue.lean#L16) | Via I 12.2 · `Template.batch_value` `Template.matching_ports` `Template.input_price` |
| [ApplyPosition](../Theoretical/Foundations/FiniteTestCompiler/ApplyPosition.lean#L19) | Via I 12.3 · `Bounded.quick_tests` `Bounded.quick_signal` |
| [InputOrdinal](../Theoretical/Foundations/FiniteTestCompiler/InputOrdinal.lean#L18) | Via I 12.3 · `Bounded.ordinal_one` `Bounded.ordinal_system` |
| [PackedTest](../Theoretical/Foundations/FiniteTestCompiler/PackedTest.lean#L19) | Via I 12.3 · `Bounded.edge_block` `Bounded.read_first` `Bounded.read_second` `Bounded.tests_size` `Bounded.ordinal_lt` |
| [ReadLink](../Theoretical/Foundations/FiniteTestCompiler/ReadLink.lean#L21) | Via I 12.3 · `Bounded.read_ordinal` `Bounded.access_read` |
| [ReadTest](../Theoretical/Foundations/FiniteTestCompiler/ReadTest.lean#L19) | Via I 12.3 · `Bounded.Access.clause` `Bounded.paired_signal` `Bounded.idle_signal` |
| [SiteAccess](../Theoretical/Foundations/FiniteTestCompiler/SiteAccess.lean#L23) | Via I 12.3 · `Bounded.wire_access` |
| [UniqueNumber](../Theoretical/Foundations/FiniteTestCompiler/UniqueNumber.lean#L18) | Via I 12.3 · `Bounded.option_range` `Bounded.option_unique` `Bounded.signal_unique` |
| [WireValues](../Theoretical/Foundations/FiniteTestCompiler/WireValues.lean#L19) | Via I 12.3 · `Bounded.packet_signal` `Bounded.signal_at` |
| [BasicOutput](../Theoretical/Foundations/FiniteTestCost/BasicOutput.lean#L14) | Via P072 · `FiniteVerify.value_product`<br>Via P071 · `FiniteVerify.value_scale`<br>Via I 12.1 · `FiniteVerify.value_transpose`<br>Via P071 · `FiniteVerify.value_difference` `FiniteVerify.value_total`<br>Via I 12.1 · `FiniteVerify.same_value` |
| [CoefficientLimit](../Theoretical/Foundations/FiniteTestCost/CoefficientLimit.lean#L16) | P072 · `FiniteVerify.coefficients_bound` |
| [CoefficientOutput](../Theoretical/Foundations/FiniteTestCost/CoefficientOutput.lean#L14) | P071 · `FiniteVerify.value_coefficients`<br>Via I 12.1 · `FiniteVerify.value_normGate` |
| [ColumnProduct](../Theoretical/Foundations/FiniteTestCost/ColumnProduct.lean#L16) | Via P072 · `FiniteVerify.abs_sum` `FiniteVerify.Small.trace` `FiniteVerify.Small.product` |
| [EdgeLimit](../Theoretical/Foundations/FiniteTestCost/EdgeLimit.lean#L17) | Via I 12.1 · `FiniteVerify.nat_power` `FiniteVerify.edge_bound` |
| [EntrySize](../Theoretical/Foundations/FiniteTestCost/EntrySize.lean#L16) | Via P072 · `FiniteVerify.Budget.grow` `FiniteVerify.power_trace` `FiniteVerify.power_scale` `FiniteVerify.power_subtract` `FiniteVerify.power_difference` `FiniteVerify.power_identity` |
| [InputBits](../Theoretical/Foundations/FiniteTestCost/InputBits.lean#L16) | Via I 12.1 · `FiniteVerify.digits_entry` `FiniteVerify.digits_height` |
| [MagnitudeArithmetic](../Theoretical/Foundations/FiniteTestCost/MagnitudeArithmetic.lean#L17) | Via P072 · `FiniteVerify.high` `FiniteVerify.next_power` `FiniteVerify.pow_mul_size`<br>Via I 12.1 · `FiniteVerify.Small.pow_size`<br>Via P072 · `FiniteVerify.Small.pow_raise` |
| [MatrixGate](../Theoretical/Foundations/FiniteTestCost/MatrixGate.lean#L18) | Via P072 · `FiniteVerify.arrange_bound`<br>Via I 12.1 · `FiniteVerify.same_bound` `FiniteVerify.transpose_bound`<br>Via P072 · `FiniteVerify.subtract_bound` `FiniteVerify.scale_bound` `FiniteVerify.trace_bound` |
| [MatrixNorms](../Theoretical/Foundations/FiniteTestCost/MatrixNorms.lean#L16) | Via P072 · `FiniteVerify.cast_size`<br>Via I 12.1 · `FiniteVerify.sign_size`<br>Via P072 · `FiniteVerify.two_mul_size` `FiniteVerify.two_sub_size` `FiniteVerify.Small.raise` `FiniteVerify.small_identity`<br>Via I 12.1 · `FiniteVerify.Small.adjoint`<br>Via P072 · `FiniteVerify.Small.scaled` `FiniteVerify.Small.sub` |
| [NormLimit](../Theoretical/Foundations/FiniteTestCost/NormLimit.lean#L16) | Via I 12.1 · `FiniteVerify.powerLimit_ge` `FiniteVerify.norm_bound` |
| [OperationBound](../Theoretical/Foundations/FiniteTestCost/OperationBound.lean#L14) | Via I 12.1 · `FiniteVerify.count_eq` |
| [ProductBits](../Theoretical/Foundations/FiniteTestCost/ProductBits.lean#L14) | P072 · `FiniteVerify.internal_multiplication` |
| [ProductSize](../Theoretical/Foundations/FiniteTestCost/ProductSize.lean#L18) | Via P072 · `FiniteVerify.product_bound` `FiniteVerify.product_small` `FiniteVerify.trace_small` `FiniteVerify.scale_small` |
| [ScalarTrace](../Theoretical/Foundations/FiniteTestCost/ScalarTrace.lean#L16) | Via P072 · `FiniteVerify.Budget.widen` `FiniteVerify.Budget.next` `FiniteVerify.Budget.view` `FiniteVerify.store_bound` `FiniteVerify.bit_bound` `FiniteVerify.wires_bound`<br>Via I 12.1 · `FiniteVerify.both_bound` |
| [SignedOutput](../Theoretical/Foundations/FiniteTestCost/SignedOutput.lean#L14) | Via I 12.1 · `FiniteVerify.value_edges` `FiniteVerify.value_verify` |
| [StageLimit](../Theoretical/Foundations/FiniteTestCost/StageLimit.lean#L17) | P072 · `FiniteVerify.stage_bound` |
| [StageOutput](../Theoretical/Foundations/FiniteTestCost/StageOutput.lean#L15) | P071 · `FiniteVerify.value_step`<br>Via P071 · `FiniteVerify.value_stages` |
| [StageSizes](../Theoretical/Foundations/FiniteTestCost/StageSizes.lean#L17) | Via P072 · `FiniteVerify.step_bound` |
| [TotalLimit](../Theoretical/Foundations/FiniteTestCost/TotalLimit.lean#L16) | Via I 12.1 · `FiniteVerify.score_bound` |
| [TotalOutput](../Theoretical/Foundations/FiniteTestCost/TotalOutput.lean#L14) | Via I 12.1 · `FiniteVerify.sum_real` `FiniteVerify.compare_fraction` `FiniteVerify.value_score` |
| [TraceBits](../Theoretical/Foundations/FiniteTestCost/TraceBits.lean#L17) | Via I 12.1 · `FiniteVerify.power_bits` `FiniteVerify.bit_budget` |
| [VectorGate](../Theoretical/Foundations/FiniteTestCost/VectorGate.lean#L17) | Via P072 · `FiniteVerify.each_bound`<br>Via I 12.1 · `FiniteVerify.verify_bound` `FiniteVerify.both_value`<br>Via P071 · `FiniteVerify.each_value`<br>Via I 12.1 · `FiniteVerify.verify_value` |
| [VectorTrace](../Theoretical/Foundations/FiniteTestCost/VectorTrace.lean#L14) | Via P072 · `FiniteVerify.value_addAll` `FiniteVerify.count_addAll` `FiniteVerify.count_andAll`<br>Via P071 · `FiniteVerify.value_andAll` |
| [VerifyLimit](../Theoretical/Foundations/FiniteTestCost/VerifyLimit.lean#L17) | Via I 12.1 · `FiniteVerify.full_budget` |
| [VertexOutput](../Theoretical/Foundations/FiniteTestCost/VertexOutput.lean#L15) | Via I 12.1 · `FiniteVerify.value_vertex` `FiniteVerify.value_edge` |
| [WeightedVertex](../Theoretical/Foundations/FiniteTestCost/WeightedVertex.lean#L16) | Via I 12.1 · `FiniteVerify.projection_bound` |
| [ArrayEmit](../Theoretical/Foundations/FiniteTestFormula/ArrayEmit.lean#L18) | Via I 12.3 · `Bounded.ArrayPrint.const` `Bounded.ArrayPrint.adjoint` `Bounded.ArrayPrint.add` `Bounded.ArrayPrint.mul` |
| [EmitEdges](../Theoretical/Foundations/FiniteTestFormula/EmitEdges.lean#L16) | Via I 12.3 · `Bounded.edge_term` `Bounded.edge_terms` |
| [EmitMatrix](../Theoretical/Foundations/FiniteTestFormula/EmitMatrix.lean#L17) | Via I 12.3 · `Bounded.ArrayPrint.equalities` `Bounded.ArrayPrint.imaginary` `Bounded.ArrayPrint.window` |
| [EmitRows](../Theoretical/Foundations/FiniteTestFormula/EmitRows.lean#L15) | Via I 12.3 · `Bounded.vertex_term` `Bounded.vertex_terms` |
| [EmitSums](../Theoretical/Foundations/FiniteTestFormula/EmitSums.lean#L16) | Via I 12.3 · `Bounded.prefix_tail` `Bounded.total_code` `Bounded.Writes.total` `Bounded.Writes.fixed` |
| [EmitTrace](../Theoretical/Foundations/FiniteTestFormula/EmitTrace.lean#L17) | Via I 12.3 · `Bounded.trace_term` `Bounded.trace_terms` `Bounded.trace_score` |
| [GraphAccess](../Theoretical/Foundations/FiniteTestFormula/GraphAccess.lean#L16) | Via I 12.3 · `Bounded.graph_adjacent` |
| [GraphPosition](../Theoretical/Foundations/FiniteTestFormula/GraphPosition.lean#L16) | Via I 12.2 · `Bounded.row_major`<br>Via I 12.3 · `Bounded.graph_at` |
| [HeaderScan](../Theoretical/Foundations/FiniteTestFormula/HeaderScan.lean#L16) | Via I 12.3 · `Bounded.unit_prefix_true` `Bounded.read_after` `Bounded.graph_order` `Bounded.input_vars` `Bounded.input_count` |
| [PacketCorrect](../Theoretical/Foundations/FiniteTestFormula/PacketCorrect.lean#L15) | Via I 12.3 · `Bounded.read_tag_pair` `Bounded.exact_packet` `Bounded.packet_size` |
| [PacketStart](../Theoretical/Foundations/FiniteTestFormula/PacketStart.lean#L15) | Via I 12.3 · `Bounded.start_cursor` `Bounded.split_header` `Bounded.cursor_le` `Bounded.cursor_hits` `Bounded.cursor_succ` |
| [RatioBits](../Theoretical/Foundations/FiniteTestFormula/RatioBits.lean#L17) | Via I 12.3 · `Bounded.gcd_eleven` `Bounded.numerator_eleven` `Bounded.denominator_eleven` |
| [RatioRead](../Theoretical/Foundations/FiniteTestFormula/RatioRead.lean#L17) | Via I 12.3 · `Bounded.emit_ratio` `Bounded.writes_ratio` |
| [ReadFields](../Theoretical/Foundations/FiniteTestFormula/ReadFields.lean#L19) | Via I 12.3 · `Bounded.offset_at` `Bounded.read_fields` |
| [ReadTags](../Theoretical/Foundations/FiniteTestFormula/ReadTags.lean#L16) | Via I 12.3 · `Bounded.tag_at` `Bounded.packets_at` `Bounded.Access.length`<br>Library · `Bounded.Access.comp`<br>Via I 12.3 · `Bounded.Access.ext` `Bounded.Access.default` |
| [UnpackFields](../Theoretical/Foundations/FiniteTestFormula/UnpackFields.lean#L16) | Via I 12.3 · `Bounded.read_head` `Bounded.tail_field` `Bounded.last_field` `Bounded.read_short` `Bounded.read_reciprocal` `Bounded.read_addition` |
| [WordInputs](../Theoretical/Foundations/FiniteTestFormula/WordInputs.lean#L16) | Via I 12.3 · `Bounded.write_key` `Bounded.write_coords` `Bounded.write_input` `Bounded.write_gram` |
| [WordPrefix](../Theoretical/Foundations/FiniteTestFormula/WordPrefix.lean#L16) | Via I 12.3 · `Bounded.emit_unit` `Bounded.emit_field`<br>Via I 12.1 · `Bounded.emit_binary`<br>Via I 12.2 · `Bounded.word_true`<br>Via I 12.3 · `Bounded.read_unary` |
| [WordProducts](../Theoretical/Foundations/FiniteTestFormula/WordProducts.lean#L17) | Via I 12.3 · `Bounded.Components.add` `Bounded.Components.mul` `Bounded.Components.conjugate` `Bounded.component_sum` |
| [WordTerms](../Theoretical/Foundations/FiniteTestFormula/WordTerms.lean#L18) | Library · `Bounded.Writes.ext`<br>Via I 12.3 · `Bounded.Writes.literal`<br>Library · `Bounded.Writes.up` `Bounded.Writes.comp`<br>Via I 12.3 · `Bounded.Writes.ite` `Bounded.Writes.plus` `Bounded.Writes.times` `Bounded.Writes.neg` `Bounded.Writes.square` `Bounded.Writes.gap` |
| [ContactLists](../Theoretical/Foundations/FiniteTestIncidence/ContactLists.lean#L15) | Via I 12.2 · `Template.all_steps` `Template.all_ends` `Template.all_contacts` |
| [ContactRefs](../Theoretical/Foundations/FiniteTestIncidence/ContactRefs.lean#L15) | Via I 12.2 · `Template.cross_image` `Template.ports_image` |
| [ContactSteps](../Theoretical/Foundations/FiniteTestIncidence/ContactSteps.lean#L15) | Via I 12.2 · `Template.step_image` `Template.end_image` |
| [ControlPieces](../Theoretical/Foundations/FiniteTestIncidence/ControlPieces.lean#L16) | Via I 12.2 · `Template.control_forward` `Template.control_back` |
| [CopyIndex](../Theoretical/Foundations/FiniteTestIncidence/CopyIndex.lean#L16) | Via I 12.2 · `Template.copy_injective` `Template.same_copy` `Template.every_copy` `Template.copy_pair` `Template.copy_var` |
| [CoreLift](../Theoretical/Foundations/FiniteTestIncidence/CoreLift.lean#L17) | Via I 12.2 · `Template.every_core` `Template.every_trial` `Template.every_hold` `Template.every_host` `Template.every_label` `Template.every_single` |
| [LocalBans](../Theoretical/Foundations/FiniteTestIncidence/LocalBans.lean#L16) | Via I 12.2 · `Template.banned` |
| [LocalControlCover](../Theoretical/Foundations/FiniteTestIncidence/LocalControlCover.lean#L18) | Via I 12.2 · `Template.every_vertex` `Template.named_location` |
| [LocalLayout](../Theoretical/Foundations/FiniteTestIncidence/LocalLayout.lean#L16) | Via I 12.2 · `Template.layout_forward` `Template.layout_back` |
| [PatternAdjacency](../Theoretical/Foundations/FiniteTestIncidence/PatternAdjacency.lean#L18) | Via I 12.2 · `Template.local_edge` |
| [SharpPieces](../Theoretical/Foundations/FiniteTestIncidence/SharpPieces.lean#L15) | Via I 12.2 · `Template.sharp_forward` `Template.sharp_back` |
| [SiteLift](../Theoretical/Foundations/FiniteTestIncidence/SiteLift.lean#L16) | Via I 12.2 · `Template.held_pair` `Template.held_host` `Template.at_reader` `Template.at_label` `Template.local_occurrence` |
| [TrialSupport](../Theoretical/Foundations/FiniteTestIncidence/TrialSupport.lean#L15) | Via I 12.2 · `Template.local_support` `Template.reader_pair` |
| [LoopAtoms](../Theoretical/Foundations/FiniteTestLoops/LoopAtoms.lean#L13) | Via I 12.2 · `Bounded.Quick.ext`<br>Via I 12.3 · `Bounded.Quick.const` `Bounded.Quick.length`<br>Via I 12.2 · `Bounded.Quick.slot` `Bounded.Quick.index` `Bounded.Quick.read`<br>Via I 12.3 · `Bounded.Quick.gate`<br>Via I 12.2 · `Bounded.Quick.sum` `Bounded.Quick.iter` |
| [LoopBind](../Theoretical/Foundations/FiniteTestLoops/LoopBind.lean#L13) | Via I 12.2 · `Bounded.Pull.realizes` `Bounded.Quick.comp` `Bounded.Pull.id` `Bounded.Pull.comp` `Bounded.Pull.pair`<br>Library · `Bounded.Quick.subst` |
| [LoopCharges](../Theoretical/Foundations/FiniteTestLoops/LoopCharges.lean#L12) | Via I 12.3 · `Bounded.iterate_le` `Bounded.Code.eval_le_work`<br>Library · `Bounded.Code.one_step` |
| [LoopClosure](../Theoretical/Foundations/FiniteTestLoops/LoopClosure.lean#L13) | Via I 12.3 · `Bounded.Quick.loop` |
| [LoopCounters](../Theoretical/Foundations/FiniteTestLoops/LoopCounters.lean#L12) | Via I 12.3 · `Bounded.Tape.push_mass` `Bounded.stack_value` `Bounded.Tape.slot_bound` `Bounded.bool_small` `Bounded.mono_cube` `Bounded.Op.limit` |
| [LoopMath](../Theoretical/Foundations/FiniteTestLoops/LoopMath.lean#L13) | Via I 12.3 · `Bounded.Quick.add` `Bounded.Quick.sub` `Bounded.Quick.mul`<br>Via I 12.2 · `Bounded.Quick.div` `Bounded.Quick.mod`<br>Via I 12.3 · `Bounded.Quick.succ`<br>Via I 12.1 · `Bounded.Quick.width`<br>Via I 12.2 · `Bounded.Quick.eq`<br>Via I 12.3 · `Bounded.Quick.lt`<br>Via I 12.1 · `Bounded.Quick.bit`<br>Via I 12.3 · `Bounded.Quick.input` |
| [LoopParam](../Theoretical/Foundations/FiniteTestLoops/LoopParam.lean#L13) | Via I 12.2 · `Bounded.Test.ex_finset` `Bounded.Test.fixed`<br>Library · `Bounded.Test.each`<br>Via I 12.3 · `Bounded.Quick.sum_finset` |
| [LoopPrint](../Theoretical/Foundations/FiniteTestLoops/LoopPrint.lean#L14) | Via I 12.2 · `Bounded.run_eq` |
| [LoopQuant](../Theoretical/Foundations/FiniteTestLoops/LoopQuant.lean#L13) | Via I 12.2 · `Bounded.Quick.ex_lt` `Bounded.Quick.all_lt`<br>Library · `Bounded.Quick.ex_le`<br>Via I 12.3 · `Bounded.Quick.all_le` |
| [LoopSelect](../Theoretical/Foundations/FiniteTestLoops/LoopSelect.lean#L13) | Via I 12.2 · `Bounded.Test.ite`<br>Via I 12.3 · `Bounded.Test.select` `Bounded.Quick.min`<br>Library · `Bounded.Quick.max` |
| [LoopShift](../Theoretical/Foundations/FiniteTestLoops/LoopShift.lean#L14) | Via I 12.2 · `Bounded.Tape.push_tail` `Bounded.Code.rename_eval` `Bounded.Quick.up` `Bounded.Pull.up` `Bounded.Pull.lift` |
| [LoopTests](../Theoretical/Foundations/FiniteTestLoops/LoopTests.lean#L13) | Via I 12.2 · `Bounded.Test.ext` `Bounded.Test.asNat`<br>Via I 12.3 · `Bounded.Test.up`<br>Via I 12.2 · `Bounded.Test.comp` `Bounded.Test.bool` `Bounded.Test.not` `Bounded.Test.and` `Bounded.Test.or`<br>Via I 12.1 · `Bounded.Test.imp` `Bounded.Test.iff`<br>Via I 12.3 · `Bounded.Quick.le`<br>Via I 12.2 · `Bounded.Quick.nz` |
| [LoopTotal](../Theoretical/Foundations/FiniteTestLoops/LoopTotal.lean#L14) | Via I 12.3 · `Bounded.Code.runtime`<br>Via I 12.2 · `Bounded.Printer.runtime` |
| [WordBasis](../Theoretical/Foundations/FiniteTestLoops/WordBasis.lean#L16) | Via I 12.3 · `Bounded.Emit.ext` `Bounded.Emit.comp` `Bounded.Emit.up` `Bounded.Emit.atIndex` `Bounded.Emit.replicate`<br>Via I 12.2 · `Bounded.Emit.bits`<br>Via I 12.3 · `Bounded.Emit.ite` |
| [WordFlatten](../Theoretical/Foundations/FiniteTestLoops/WordFlatten.lean#L15) | Via I 12.3 · `Bounded.Emit.block_length` `Bounded.Emit.blocks` |
| [WordIndex](../Theoretical/Foundations/FiniteTestLoops/WordIndex.lean#L14) | Via I 12.3 · `Bounded.block_tail` `Bounded.block_size` `Bounded.block_hit` |
| [WordPair](../Theoretical/Foundations/FiniteTestLoops/WordPair.lean#L13) | Via I 12.3 · `Bounded.append_bit` `Bounded.Emit.append` `Bounded.Emit.literal` |
| [WordTable](../Theoretical/Foundations/FiniteTestLoops/WordTable.lean#L16) | Via I 12.2 · `Bounded.Known.const` `Bounded.Known.up` `Bounded.Known.comp` `Bounded.Known.branch`<br>Via I 12.3 · `Bounded.Known.lookup`<br>Via I 12.2 · `Bounded.Known.map` `Bounded.Known.pair` `Bounded.Known.eq` `Bounded.Quick.remainder` |
| [ChooseLegible](../Theoretical/Foundations/FiniteTestPatterns/ChooseLegible.lean#L15) | Via I 12.2 · `Bounded.Legible.switches` |
| [HeaderNumbers](../Theoretical/Foundations/FiniteTestPatterns/HeaderNumbers.lean#L17) | Via I 12.2 · `Bounded.BoundedList.read_count` `Bounded.BoundedList.read_vars` `Bounded.count_known` `Bounded.vars_known` `Bounded.width_known` `Bounded.read_at` |
| [KnownRule](../Theoretical/Foundations/FiniteTestPatterns/KnownRule.lean#L16) | Via I 12.2 · `Bounded.list_chooser` |
| [PatternRegister](../Theoretical/Foundations/FiniteTestPatterns/PatternRegister.lean#L17) | Via I 12.2 · `Bounded.address_parts` `Bounded.BoundedList.same_code` `Bounded.BoundedList.at_wire` |
| [PickRing](../Theoretical/Foundations/FiniteTestPatterns/PickRing.lean#L18) | Via I 12.2 · `Template.activate_all` |
| [PinMatrices](../Theoretical/Foundations/FiniteTestPatterns/PinMatrices.lean#L18) | Via I 12.2 · `Template.sign_unitary` `Template.gate_solution` |
| [PinValue](../Theoretical/Foundations/FiniteTestPatterns/PinValue.lean#L19) | Via I 12.2 · `Template.pin_value` `Template.activated` |
| [PinnedLaws](../Theoretical/Foundations/FiniteTestPatterns/PinnedLaws.lean#L18) | Via I 12.2 · `Template.signs_forced` `Template.signs_agree` |
| [ReadSlot](../Theoretical/Foundations/FiniteTestPatterns/ReadSlot.lean#L17) | Via I 12.2 · `Bounded.BoundedList.size` `Bounded.BoundedList.at_cell` `Bounded.BoundedList.at_rule` |
| [SameWire](../Theoretical/Foundations/FiniteTestPatterns/SameWire.lean#L16) | Via I 12.2 · `Bounded.BoundedList.identify` `Bounded.list_legible` |
| [ScalarPull](../Theoretical/Foundations/FiniteTestPatterns/ScalarPull.lean#L19) | Via I 12.2 · `Template.ring_pull` `Template.ring_family` |
| [SelectModel](../Theoretical/Foundations/FiniteTestPatterns/SelectModel.lean#L17) | Via I 12.2 · `Template.selected_model` |
| [SelectedValue](../Theoretical/Foundations/FiniteTestPatterns/SelectedValue.lean#L18) | Via I 12.2 · `Template.active_satisfied` |
| [WordInj](../Theoretical/Foundations/FiniteTestPatterns/WordInj.lean#L17) | Via I 12.2 · `Bounded.BoundedList.row_identity` `Bounded.BoundedList.headers` `Bounded.list_injective` |
| [WordRegister](../Theoretical/Foundations/FiniteTestPatterns/WordRegister.lean#L18) | Via I 12.2 · `Bounded.address_known` `Bounded.reads_one` `Bounded.reads_wire` |
| [AdjacencyTest](../Theoretical/Foundations/FiniteTestPrinting/AdjacencyTest.lean#L22) | Via I 12.2 · `Bounded.Legible.edge` |
| [BlockTest](../Theoretical/Foundations/FiniteTestPrinting/BlockTest.lean#L18) | Via I 12.2 · `Bounded.at_index` `Bounded.Legible.same_index` `Bounded.Legible.matches` |
| [CoreTest](../Theoretical/Foundations/FiniteTestPrinting/CoreTest.lean#L20) | Via I 12.2 · `Bounded.Legible.core` |
| [EdgeNames](../Theoretical/Foundations/FiniteTestPrinting/EdgeNames.lean#L24) | Via I 12.2 · `Bounded.Legible.vertex_edge` |
| [HoldTest](../Theoretical/Foundations/FiniteTestPrinting/HoldTest.lean#L19) | Via I 12.2 · `Bounded.Legible.hold` |
| [LabelTest](../Theoretical/Foundations/FiniteTestPrinting/LabelTest.lean#L19) | Via I 12.2 · `Bounded.Legible.label` `Bounded.Legible.single` |
| [LocationTest](../Theoretical/Foundations/FiniteTestPrinting/LocationTest.lean#L22) | Via I 12.2 · `Bounded.Legible.location` |
| [NameTest](../Theoretical/Foundations/FiniteTestPrinting/NameTest.lean#L19) | Via I 12.2 · `Bounded.Legible.name` |
| [PrintCover](../Theoretical/Foundations/FiniteTestPrinting/PrintCover.lean#L16) | Via I 12.2 · `Bounded.packed_bound` `Bounded.pack_letter` `Bounded.BlockInput.pack` `Bounded.vertex_cover` |
| [PrintNames](../Theoretical/Foundations/FiniteTestPrinting/PrintNames.lean#L23) | Via I 12.2 · `Bounded.Legible.same_vertex` |
| [SiteTest](../Theoretical/Foundations/FiniteTestPrinting/SiteTest.lean#L19) | Via I 12.2 · `Bounded.Legible.site` |
| [TrialTest](../Theoretical/Foundations/FiniteTestPrinting/TrialTest.lean#L20) | Via I 12.2 · `Bounded.Legible.trial` `Bounded.Legible.host` |
| [WeightTest](../Theoretical/Foundations/FiniteTestPrinting/WeightTest.lean#L20) | Via I 12.2 · `Bounded.label_size` `Bounded.letter_known` `Bounded.Legible.weight` `Bounded.Legible.volume` |
| [BoundedNumerator](../Theoretical/Foundations/FiniteTestRational/BoundedNumerator.lean#L15) | Via III 11.1 · `FiniteTest.coordinate_norm` `FiniteTest.numerators_boxed` |
| [BoxedArrays](../Theoretical/Foundations/FiniteTestRational/BoxedArrays.lean#L14) | Via I 12.1 · `FiniteTest.flatten` `FiniteTest.arrays_complete` |
| [CommonClear](../Theoretical/Foundations/FiniteTestRational/CommonClear.lean#L17) | Via III 11.1 · `FiniteTest.common_of_array` `FiniteTest.array_of_common` `FiniteTest.common_real` |
| [CommonInteger](../Theoretical/Foundations/FiniteTestRational/CommonInteger.lean#L14) | Via I 12.1 · `FiniteTest.common_multiple` `FiniteTest.common_exists` |
| [DiagonalStage](../Theoretical/Foundations/FiniteTestRational/DiagonalStage.lean#L14) | P071 · `FiniteTest.iterate_diagonal`<br>Via P071 · `FiniteTest.iterate_equivariant` |
| [DiagonalStep](../Theoretical/Foundations/FiniteTestRational/DiagonalStep.lean#L14) | P071 · `FiniteTest.trace_coeff` |
| [ElementCount](../Theoretical/Foundations/FiniteTestRational/ElementCount.lean#L14) | P071 · `FiniteTest.count_one` |
| [ElementSplit](../Theoretical/Foundations/FiniteTestRational/ElementSplit.lean#L16) | Via P071 · `FiniteTest.elementary_zero` `FiniteTest.elementary_insert`<br>P071 · `FiniteTest.elementary_erase` |
| [FaddeevMap](../Theoretical/Foundations/FiniteTestRational/FaddeevMap.lean#L16) | Via I 12.1 · `FiniteTest.iterate_map` `FiniteTest.trace_map_int` |
| [FaddeevSign](../Theoretical/Foundations/FiniteTestRational/FaddeevSign.lean#L15) | P071 · `FiniteTest.faddeev` |
| [IntegerBudget](../Theoretical/Foundations/FiniteTestRational/IntegerBudget.lean#L17) | Via I 12.1 · `FiniteTest.available_iff` |
| [IntegerCriterion](../Theoretical/Foundations/FiniteTestRational/IntegerCriterion.lean#L16) | I 12.1 · `FiniteTest.integer_criterion` |
| [NormSigns](../Theoretical/Foundations/FiniteTestRational/NormSigns.lean#L15) | Via III 11.1 · `FiniteTest.integral_edge` |
| [NumeratorArrays](../Theoretical/Foundations/FiniteTestRational/NumeratorArrays.lean#L14) | Via I 12.1 · `FiniteTest.numeral_all` `FiniteTest.signed_array` |
| [ProjectionSigns](../Theoretical/Foundations/FiniteTestRational/ProjectionSigns.lean#L15) | Via III 11.1 · `FiniteTest.integral_signs` |
| [RationalCoordinates](../Theoretical/Foundations/FiniteTestRational/RationalCoordinates.lean#L14) | Via III 11.1 · `FiniteTest.gaussian_coordinate` `FiniteTest.rational_coordinate` |
| [ResidualNorm](../Theoretical/Foundations/FiniteTestRational/ResidualNorm.lean#L17) | Via P070 · `FiniteTest.scalar_residual`<br>Via I 12.1 · `FiniteTest.residual_hermitian`<br>P070 · `FiniteTest.residual_iff` |
| [ScalarCode](../Theoretical/Foundations/FiniteTestRational/ScalarCode.lean#L16) | Via I 12.1 · `FiniteTest.scalarMap_mul`<br>Via P070 · `FiniteTest.scalarMap_star` `FiniteTest.scalarMap_sub` `FiniteTest.scalarMap_one` `FiniteTest.scalarMap_smul`<br>Via III 11.1 · `FiniteTest.scalarMap_injective` `FiniteTest.scalarMap_trace` |
| [ScaleHermitian](../Theoretical/Foundations/FiniteTestRational/ScaleHermitian.lean#L17) | Via III 11.1 · `FiniteTest.scalar_unpack` `FiniteTest.integer_hermitian` |
| [ScaleIdempotent](../Theoretical/Foundations/FiniteTestRational/ScaleIdempotent.lean#L14) | Via III 11.1 · `FiniteTest.integer_idem` |
| [SpectralSigns](../Theoretical/Foundations/FiniteTestRational/SpectralSigns.lean#L14) | P071 · `FiniteTest.sign_criterion` |
| [StepIdentity](../Theoretical/Foundations/FiniteTestRational/StepIdentity.lean#L14) | Via P071 · `FiniteTest.diagonal_next` |
| [TotalProduct](../Theoretical/Foundations/FiniteTestRational/TotalProduct.lean#L14) | Via P071 · `FiniteTest.product_shift` `FiniteTest.product_positive` |
| [TraceSigns](../Theoretical/Foundations/FiniteTestRational/TraceSigns.lean#L15) | Via III 11.1 · `FiniteTest.integer_trace`<br>Via I 12.1 · `FiniteTest.signed_score` |
| [TraceStep](../Theoretical/Foundations/FiniteTestRational/TraceStep.lean#L15) | P071 · `FiniteTest.diagonal_trace` |
| [VerifiedInteger](../Theoretical/Foundations/FiniteTestRational/VerifiedInteger.lean#L19) | Via I 12.1 · `FiniteTest.verified_iff` `FiniteTest.verified_box` |
| [Accessible](../Theoretical/Foundations/FiniteTestSteps/Accessible.lean#L19) | Via I 12.1 · `FiniteTest.Readable.comp` `FiniteTest.Readable.ext` `FiniteTest.Readable.adjoint` |
| [BlockConditions](../Theoretical/Foundations/FiniteTestSteps/BlockConditions.lean#L17) | Via I 12.1 · `FiniteTest.signs_run` `FiniteTest.edge_run` |
| [BudgetForm](../Theoretical/Foundations/FiniteTestSteps/BudgetForm.lean#L14) | Via I 12.1 · `FiniteTest.nested_scan` |
| [CodedBlocks](../Theoretical/Foundations/FiniteTestSteps/CodedBlocks.lean#L18) | Via I 12.1 · `FiniteTest.cell_run` `FiniteTest.signed_digit_run` `FiniteTest.offset_run` `FiniteTest.numerator_read` |
| [CodedWindows](../Theoretical/Foundations/FiniteTestSteps/CodedWindows.lean#L16) | Via I 12.1 · `FiniteTest.window_pair` `FiniteTest.window_run` `FiniteTest.encode_window` |
| [ComplexSum](../Theoretical/Foundations/FiniteTestSteps/ComplexSum.lean#L15) | Via I 12.1 · `FiniteTest.integer_sum` |
| [GaussianCompare](../Theoretical/Foundations/FiniteTestSteps/GaussianCompare.lean#L16) | Via I 12.1 · `FiniteTest.integer_compare` `FiniteTest.integer_nonneg` `FiniteTest.integer_real` |
| [GaussianObservation](../Theoretical/Foundations/FiniteTestSteps/GaussianObservation.lean#L18) | Via I 12.1 · `FiniteTest.reQ_run` `FiniteTest.imQ_run` `FiniteTest.integer_eq` `FiniteTest.integer_run` |
| [GaussianPair](../Theoretical/Foundations/FiniteTestSteps/GaussianPair.lean#L17) | Via I 12.1 · `FiniteTest.integer_nat` `FiniteTest.integer_star` `FiniteTest.integer_add` `FiniteTest.integer_sub` |
| [GaussianProduct](../Theoretical/Foundations/FiniteTestSteps/GaussianProduct.lean#L16) | Via I 12.1 · `FiniteTest.integer_mul` |
| [GridContents](../Theoretical/Foundations/FiniteTestSteps/GridContents.lean#L14) | Via I 12.1 · `FiniteTest.stored_all` `FiniteTest.stored_read` |
| [ReadableBlock](../Theoretical/Foundations/FiniteTestSteps/ReadableBlock.lean#L17) | Via I 12.1 · `FiniteTest.Readable.code` |
| [ReadableEqual](../Theoretical/Foundations/FiniteTestSteps/ReadableEqual.lean#L16) | Via I 12.1 · `FiniteTest.over_square` `FiniteTest.Readable.equal` `FiniteTest.Readable.real` |
| [ReadableProduct](../Theoretical/Foundations/FiniteTestSteps/ReadableProduct.lean#L18) | Via I 12.1 · `FiniteTest.Readable.mul` `FiniteTest.Readable.trace` |
| [ReadableScale](../Theoretical/Foundations/FiniteTestSteps/ReadableScale.lean#L17) | Via I 12.1 · `FiniteTest.Readable.sub` `FiniteTest.Readable.scale` `FiniteTest.identity_read` |
| [RowCodes](../Theoretical/Foundations/FiniteTestSteps/RowCodes.lean#L15) | Via I 12.3 · `FiniteTest.skip_tail` `FiniteTest.item_all` `FiniteTest.item_run` |
| [StoredSteps](../Theoretical/Foundations/FiniteTestSteps/StoredSteps.lean#L16) | Via I 12.1 · `FiniteTest.iterate_read` `FiniteTest.integer_test_run` |
| [TableRun](../Theoretical/Foundations/FiniteTestSteps/TableRun.lean#L16) | Via I 12.1 · `FiniteTest.inspect_run` `FiniteTest.limit_run` `FiniteTest.available_run` |
| [UpdatedBlock](../Theoretical/Foundations/FiniteTestSteps/UpdatedBlock.lean#L18) | Via I 12.1 · `FiniteTest.update_read` |
| [VerifyEdges](../Theoretical/Foundations/FiniteTestSteps/VerifyEdges.lean#L16) | Via I 12.1 · `FiniteTest.edge_conditions` `FiniteTest.check_edges` |
| [VerifySigns](../Theoretical/Foundations/FiniteTestSteps/VerifySigns.lean#L16) | Via I 12.1 · `FiniteTest.check_signs` |
| [VerifyTotal](../Theoretical/Foundations/FiniteTestSteps/VerifyTotal.lean#L17) | Via I 12.1 · `FiniteTest.check_total` |
| [AcrossBlocks](../Theoretical/Foundations/FiniteTestTemplates/AcrossBlocks.lean#L16) | Via I 12.3 · `Template.restrict_sheet` `Template.total_sheet` `Template.available` `Template.feasible_blocks` `Template.split_blocks` |
| [BaseOperator](../Theoretical/Foundations/FiniteTestTemplates/BaseOperator.lean#L14) | Via I 12.3 · `Template.extra_feasible` `Template.difference_iff` `Template.signal_two` |
| [IdleEquation](../Theoretical/Foundations/FiniteTestTemplates/IdleEquation.lean#L16) | Via I 12.3 · `Template.anchor_value` `Template.idle_zero` `Template.lifted_laws` |
| [LetterMap](../Theoretical/Foundations/FiniteTestTemplates/LetterMap.lean#L13) | Via I 12.2 · `Template.letter_at` `Template.source_at` `Template.reverse_at` `Template.negative_at` `Template.sign_at` `Template.active_iff` |
| [PickEquation](../Theoretical/Foundations/FiniteTestTemplates/PickEquation.lean#L15) | Via I 12.3 · `Template.selected` `Template.unchanged` `Template.covers_primary` `Template.covers_registers` |
| [ReaderRelabel](../Theoretical/Foundations/FiniteTestTemplates/ReaderRelabel.lean#L16) | Via I 12.2 · `Template.pairs_equal` `Template.same_way` `Template.same_direction` `Template.same_pair` `Template.same_support` `Template.same_var` |
| [RowRelabel](../Theoretical/Foundations/FiniteTestTemplates/RowRelabel.lean#L15) | Via I 12.2 · `Template.row_value`<br>Via I 12.3 · `Template.column_value` |
| [ShortExtract](../Theoretical/Foundations/FiniteTestTemplates/ShortExtract.lean#L18) | Via I 12.3 · `Template.input_sheet` `Template.loaded_bound` |
| [ShortOutput](../Theoretical/Foundations/FiniteTestTemplates/ShortOutput.lean#L15) | Via I 12.3 · `Template.private_values` `Template.load_stencil` |
| [StaticNumber](../Theoretical/Foundations/FiniteTestTemplates/StaticNumber.lean#L13) | Via I 12.2 · `Template.same_order` `Template.same_number` `Template.same_axis` `Template.same_prev` |
| [StepPoints](../Theoretical/Foundations/FiniteTestTemplates/StepPoints.lean#L16) | Via I 12.2 · `Template.same_root` `Template.same_before` `Template.same_end` `Template.same_path` `Template.same_ends` `Template.same_minus` |
| [AllowedGraph](../Theoretical/Foundations/FullWindow/AllowedGraph.lean#L23) | Via I 27.1 · `Saturation.Arena.vertex_iff`<br>P169 · `Saturation.Arena.allowed_iff`<br>Via I 27.1 · `Saturation.Arena.removed_zero` `Saturation.Arena.forbidden_zero` `Saturation.Arena.pad_fits` |
| [AllowedScore](../Theoretical/Foundations/FullWindow/AllowedScore.lean#L19) | Via I 27.1 · `Saturation.Arena.pad_count` `Saturation.Arena.pad_score` |
| [AllowedVacancy](../Theoretical/Foundations/FullWindow/AllowedVacancy.lean#L22) | I 27.1 · `Saturation.Arena.vacancy_formula` |
| [FullRows](../Theoretical/Foundations/FullWindow/FullRows.lean#L20) | I 27.1 · `Saturation.repair_rows`<br>Via I 27.1 · `Saturation.fill_survivors` |
| [IntertwiningNorm](../Theoretical/Foundations/FullWindow/IntertwiningNorm.lean#L14) | Via P190 · `Saturation.powers_intertwine` `Saturation.lift_power` `Saturation.lift_norm` |
| [ProjectionBalance](../Theoretical/Foundations/FullWindow/ProjectionBalance.lean#L15) | Via P190 · `Saturation.complement_product` `Saturation.equal_rank_lift` `Saturation.turned_distance` `Saturation.two_sided_distance` |
| [RecoveryRadius](../Theoretical/Foundations/FullWindow/RecoveryRadius.lean#L14) | Via I 2.1 · `Saturation.wide_step`<br>Via I 27.1 · `Saturation.quadratic_step` |
| [RepairedProducts](../Theoretical/Foundations/FullWindow/RepairedProducts.lean#L20) | Via I 27.1 · `Saturation.changed_product`<br>I 27.1 · `Saturation.corrected_product`<br>P190 · `Saturation.corrected_cost`<br>Via I 27.1 · `Saturation.answer_sum` |
| [RetainedRows](../Theoretical/Foundations/FullWindow/RetainedRows.lean#L21) | Via I 27.1 · `Saturation.repair_support`<br>P190 · `Saturation.repaired_distance` |
| [WideCross](../Theoretical/Foundations/FullWindow/WideCross.lean#L19) | Via I 27.1 · `Saturation.bounded_cross` `Saturation.wide_cross` |
| [WideDiagonal](../Theoretical/Foundations/FullWindow/WideDiagonal.lean#L19) | Via I 27.1 · `Saturation.corrected_diagonal` `Saturation.diagonal_excess` `Saturation.wide_diagonal` |
| [WideRecovery](../Theoretical/Foundations/FullWindow/WideRecovery.lean#L16) | Via I 27.1 · `Saturation.Controlled.wide_recover` `Saturation.Controlled.wide_repair` |
| [WideStrategy](../Theoretical/Foundations/FullWindow/WideStrategy.lean#L20) | Via I 27.1 · `Saturation.retained_strategy`<br>I 27.1 · `Saturation.table_strategy_full` |
| [FinitePrefixSearch](../Theoretical/Foundations/GameAlgorithms/FinitePrefixSearch.lean#L22) | Via I 27.1 · `Effective.firstWitness_partrec`<br>I 27.1 · `Effective.checkThrough_partrec`<br>Via I 27.1 · `Effective.firstWitness_dom`<br>I 27.1 · `Effective.checkThrough_dom` |
| [GameCodes](../Theoretical/Foundations/GameAlgorithms/GameCodes.lean#L17) | I 28.3 · `Effective.execute_partrec`<br>Via I 27.1 · `Effective.triple_computation` `Effective.five_computation`<br>I 27.1 · `Effective.ordinary_test` |
| [GameConversion](../Theoretical/Foundations/GameAlgorithms/GameConversion.lean#L17) | I 27.1 · `Effective.GameAlgorithm.printed` |
| [SamplerCounting](../Theoretical/Foundations/GameAlgorithms/SamplerCounting.lean#L14) | I 28.3 · `Effective.drawCount_computable`<br>I 27.1 · `Effective.GameAlgorithm.reindex`<br>I 28.3 · `Effective.sampled_algorithm`<br>I 27.1 · `Effective.uniform_algorithm` |
| [ComputablePairs](../Theoretical/Foundations/GameCoding/ComputablePairs.lean#L18) | Via II 31.1 · `Effective.PrintedGames.rejection`<br>Via I 30.1 · `Effective.PrintedGames.test` `Effective.PrintedGames.edge` |
| [ComputeGameGraph](../Theoretical/Foundations/GameCoding/ComputeGameGraph.lean#L18) | Via I 27.1 · `Effective.PrintedGames.graph` `Effective.PrintedGames.uniform` |
| [FiniteMixture](../Theoretical/Foundations/GameCoding/FiniteMixture.lean#L16) | Library · `Effective.plays_of_mixture` |
| [FiniteRead](../Theoretical/Foundations/GameCoding/FiniteRead.lean#L14) | Via I 27.1 · `Effective.Games.weight_at` `Effective.Games.bad_at` `Effective.Games.rejection`<br>II 31.3 · `Effective.separate.zero` |
| [GameHypotheses](../Theoretical/Foundations/GameCoding/GameHypotheses.lean#L19) | I 28.3 · `Effective.halting_from_vector_games` |
| [GameTail](../Theoretical/Foundations/GameCoding/GameTail.lean#L17) | Via I 27.1 · `Effective.measurement_loss`<br>I 27.1 · `Effective.oracularPlay.restrict`<br>Via I 27.1 · `Effective.oracularPlay.mono` `Effective.oracularPlay.one`<br>Via I 29.1 · `Effective.plays_one`<br>Via I 27.1 · `Effective.plays_mono` |
| [LabelOutputs](../Theoretical/Foundations/GameCoding/LabelOutputs.lean#L19) | Via I 27.1 · `Effective.transfer_partition` `Effective.transfer_saturation`<br>Via I 30.1 · `Effective.transfer_constant` |
| [NumberAnswers](../Theoretical/Foundations/GameCoding/NumberAnswers.lean#L14) | Via I 27.1 · `Effective.number_none` `Effective.number_positive` `Effective.number_decode` `Effective.Games.question_index` `Effective.Games.answer_index` |
| [OrderedVertices](../Theoretical/Foundations/GameCoding/OrderedVertices.lean#L15) | Via I 27.1 · `Effective.Games.test_at` |
| [PartitionBound](../Theoretical/Foundations/GameCoding/PartitionBound.lean#L18) | Via I 27.1 · `Saturation.HasPartition.rank_cap` `Saturation.HasPartition.window` `Saturation.HasPartition.soft_le` |
| [PartitionDigits](../Theoretical/Foundations/GameCoding/PartitionDigits.lean#L15) | Via I 28.2 · `Effective.assignment_fin` `Effective.colour_search` |
| [PartitionEnumeration](../Theoretical/Foundations/GameCoding/PartitionEnumeration.lean#L14) | Via I 28.2 · `Effective.computes_partition` |
| [PartitionValid](../Theoretical/Foundations/GameCoding/PartitionValid.lean#L17) | Via I 28.2 · `Effective.Run.colour` `Effective.checks_assignment` |
| [QuestionNumbering](../Theoretical/Foundations/GameCoding/QuestionNumbering.lean#L18) | Via I 27.1 · `Effective.Games.clique_at` `Effective.Games.clique_onto` `Effective.Games.clique_edge` |
| [TailCompletion](../Theoretical/Foundations/GameCoding/TailCompletion.lean#L14) | I 27.1 · `Effective.tailStep.oracular` `Effective.tailStep.dyadic`<br>Via I 27.1 · `Effective.tailStep.approaches` |
| [UniformGames](../Theoretical/Foundations/GameCoding/UniformGames.lean#L16) | Via I 27.1 · `Effective.Games.numbering` `Effective.PrintedGames.cliques` |
| [VertexDecoding](../Theoretical/Foundations/GameCoding/VertexDecoding.lean#L15) | Via I 27.1 · `Effective.Games.edge_at` |
| [AnchorEntry](../Theoretical/Foundations/GameLoss/AnchorEntry.lean#L24) | Via I 27.1 · `Saturation.anchor_edge` `Saturation.anchor_entry` |
| [AnchorLoss](../Theoretical/Foundations/GameLoss/AnchorLoss.lean#L23) | Via I 27.1 · `Saturation.Arena.anchor_factor` `Saturation.anchor_loss` |
| [AnchorRow](../Theoretical/Foundations/GameLoss/AnchorRow.lean#L24) | Via P174 · `Saturation.diagonal_sum`<br>Via I 27.1 · `Saturation.anchor_row` |
| [AnswerCompletion](../Theoretical/Foundations/GameLoss/AnswerCompletion.lean#L25) | Via I 27.1 · `Saturation.residual_left` `Saturation.residual_right` `Saturation.assigned_projection` `Saturation.assigned_clique` |
| [CompleteOutput](../Theoretical/Foundations/GameLoss/CompleteOutput.lean#L23) | Via I 27.1 · `Saturation.fill_partial` `Saturation.Filled.leftover` `Saturation.row_overlap` |
| [CostComparison](../Theoretical/Foundations/GameLoss/CostComparison.lean#L23) | Via II 31.3 · `Saturation.Filled.term_le` `Saturation.Filled.pair_le` |
| [CrossEntry](../Theoretical/Foundations/GameLoss/CrossEntry.lean#L23) | Via I 29.1 · `Saturation.cross_entry` |
| [CrossRows](../Theoretical/Foundations/GameLoss/CrossRows.lean#L23) | Via I 27.1 · `Saturation.raw_cross` |
| [CrossTotal](../Theoretical/Foundations/GameLoss/CrossTotal.lean#L23) | Via I 27.1 · `Saturation.cross_total` |
| [CrossVacancy](../Theoretical/Foundations/GameLoss/CrossVacancy.lean#L25) | Via I 27.1 · `Saturation.cross_loss` |
| [EnergyRecord](../Theoretical/Foundations/GameLoss/EnergyRecord.lean#L23) | Via I 27.1 · `Saturation.Patched.row_cost`<br>P174 · `Saturation.Patched.term_nonneg` |
| [LossControl](../Theoretical/Foundations/GameLoss/LossControl.lean#L24) | Via II 31.3 · `Saturation.Filled.partial_bound` `Saturation.Arena.partial_deficit` |
| [PairVacancy](../Theoretical/Foundations/GameLoss/PairVacancy.lean#L23) | Via II 31.3 · `Saturation.Filled.first_charge` `Saturation.Filled.second_charge` `Saturation.Filled.expansion` |
| [PartialEnergy](../Theoretical/Foundations/GameLoss/PartialEnergy.lean#L19) | Via P190 · `Saturation.energy_at_rank` `Saturation.pair_unit`<br>P190 · `Saturation.repaired_energy`<br>Via P190 · `Saturation.raw_edge`<br>P170 · `Saturation.pair_as_trace` |
| [PartialLoss](../Theoretical/Foundations/GameLoss/PartialLoss.lean#L23) | II 31.3 · `Saturation.Arena.partial_loss` |
| [PositiveLimit](../Theoretical/Foundations/GameLoss/PositiveLimit.lean#L23) | Via I 27.1 · `Saturation.shrinking_cost` `Saturation.Arena.limiting` |
| [RowEnergy](../Theoretical/Foundations/GameLoss/RowEnergy.lean#L24) | Via I 27.1 · `Saturation.repair_answers` `Saturation.Patched.sum_ranks` `Saturation.Patched.row_bound` |
| [SmallLoss](../Theoretical/Foundations/GameLoss/SmallLoss.lean#L23) | Via I 29.1 · `Saturation.Arena.window`<br>I 30.1 · `Saturation.Arena.uniform_half` |
| [SumCharge](../Theoretical/Foundations/GameLoss/SumCharge.lean#L24) | Via II 31.3 · `Saturation.supported_nonnegative` `Saturation.tested_le_total` |
| [TotalLoss](../Theoretical/Foundations/GameLoss/TotalLoss.lean#L25) | Via I 27.1 · `Saturation.pair_loss` `Saturation.table_strategy` |
| [VacancyBounds](../Theoretical/Foundations/GameLoss/VacancyBounds.lean#L23) | Via II 31.3 · `Saturation.two_vacancies`<br>Via I 29.1 · `Saturation.Patched.two_missing`<br>Via I 27.1 · `Saturation.Patched.anchor_missing` |
| [VacancyRows](../Theoretical/Foundations/GameLoss/VacancyRows.lean#L23) | Via I 27.1 · `Saturation.residual_projection`<br>Via II 31.3 · `Saturation.vacancy_nonneg` `Saturation.vacancy_of_clique`<br>Via I 29.1 · `Saturation.Patched.missing_eq`<br>P174 · `Saturation.unassigned_rank` |
| [BipartiteRead](../Theoretical/Foundations/GamePerfect/BipartiteRead.lean#L23) | P170 · `Saturation.maximal_loss`<br>P179 · `Saturation.Arena.sound_of_vectors` |
| [MatrixCarrier](../Theoretical/Foundations/GamePerfect/MatrixCarrier.lean#L16) | Via I 30.1 · `Saturation.carrier_basis` `Saturation.state_factor` `Saturation.preserve_columns`<br>Via I 27.1 · `Saturation.preserves_product` |
| [MatrixConsistency](../Theoretical/Foundations/GamePerfect/MatrixConsistency.lean#L21) | Via I 27.1 · `Saturation.compress_projector` `Saturation.compress_rows`<br>Via I 30.1 · `Saturation.compress_reject` |
| [MatrixPerfect](../Theoretical/Foundations/GamePerfect/MatrixPerfect.lean#L19) | Via I 28.3 · `Saturation.Arena.hits` |
| [MatrixVanishing](../Theoretical/Foundations/GamePerfect/MatrixVanishing.lean#L20) | I 30.1 · `Saturation.Arena.perfect_rows`<br>Via I 27.1 · `Saturation.perfect_table` |
| [PerfectEvents](../Theoretical/Foundations/GamePerfect/PerfectEvents.lean#L23) | P179 · `Saturation.Arena.perfect_of_consistent` |
| [TracialLoss](../Theoretical/Foundations/GamePerfect/TracialLoss.lean#L24) | Via I 27.1 · `Saturation.Arena.vector_nonneg` `Saturation.Arena.loss_nonneg` `Saturation.Arena.sync_sound` |
| [TracialWitness](../Theoretical/Foundations/GamePerfect/TracialWitness.lean#L24) | Via I 27.1 · `Saturation.Arena.tracial_vanish` `Saturation.Arena.tracial_hit` |
| [TransposedAnswers](../Theoretical/Foundations/GamePerfect/TransposedAnswers.lean#L24) | Via I 3.1 · `Saturation.transpose_projection`<br>P170 · `Saturation.Measurement.transposed`<br>Via P170 · `Saturation.maximal_cost` |
| [ZeroEvents](../Theoretical/Foundations/GamePerfect/ZeroEvents.lean#L24) | Via P179 · `Saturation.Arena.amplitude_nonneg` `Saturation.Arena.zero_event` |
| [GameRepair](../Theoretical/Foundations/GameRepair/GameRepair.lean#L20) | Via I 27.1 · `Saturation.correct_answer_row` |
| [ImageStep](../Theoretical/Foundations/GameRepair/ImageStep.lean#L15) | Via I 2.1 · `Saturation.image_action` `Saturation.image_exists` |
| [OrthogonalCost](../Theoretical/Foundations/GameRepair/OrthogonalCost.lean#L14) | Via P190 · `Saturation.orthogonal_cost`<br>Via I 27.1 · `Saturation.ImageOf.accumulated` |
| [RecoveryBound](../Theoretical/Foundations/GameRepair/RecoveryBound.lean#L16) | Via I 27.1 · `Saturation.Controlled.recover` `Saturation.Controlled.repair` |
| [RecoveryExtend](../Theoretical/Foundations/GameRepair/RecoveryExtend.lean#L16) | Via I 27.1 · `Saturation.Recovery.prepend` |
| [RecoveryStep](../Theoretical/Foundations/GameRepair/RecoveryStep.lean#L17) | Via I 27.1 · `Saturation.Recovery.disjoint` `Saturation.Recovery.extend_cost` `Saturation.Recovery.increase` |
| [ReducedClique](../Theoretical/Foundations/GameRepair/ReducedClique.lean#L16) | Via I 2.1 · `Saturation.Controlled.reduce` |
| [ResidualStep](../Theoretical/Foundations/GameRepair/ResidualStep.lean#L15) | Via I 2.1 · `Saturation.ImageOf.next`<br>Via I 27.1 · `Saturation.ImageOf.killed` |
| [Average](../Theoretical/Foundations/GroupActions/Average.lean#L16) | Via P115 · `Forms.pull_mul`<br>Via I 17.1 · `Forms.pull_add` `Forms.pull_sub`<br>Via P114 · `Forms.pull_scale`<br>Via I 19.2 · `Forms.pull_positive`<br>Via P115 · `Forms.Isometric.back` `Forms.Isometric.front` `Forms.pull_norm` `Forms.pull_pair`<br>Via P114 · `Forms.average_invariant`<br>P114 · `Forms.exists_admissible`<br>Via I 18.2 · `Forms.average_hermitian`<br>Via P116 · `Forms.average_add` `Forms.average_sub`<br>Via I 19.1 · `Forms.average_norm`<br>Via I 18.2 · `Forms.average_pair`<br>Via P115 · `Forms.average_square` |
| [CentralPair](../Theoretical/Foundations/GroupActions/CentralPair.lean#L21) | Via P112 · `Forms.proper_fraction`<br>Via I 18.2 · `Forms.CentralPair.exceptional` `Forms.CentralPair.translate` `Forms.CentralPair.average_translate` `Forms.CentralPair.trivial_center` |
| [CentralSplit](../Theoretical/Foundations/GroupActions/CentralSplit.lean#L22) | Via I 18.2 · `Forms.average_zero` `Forms.split_projection` `Forms.CentralPair.split_preserves` `Forms.CentralPair.split_energy` `Forms.CentralPair.projection_bound`<br>I 18.2 · `Forms.CentralPair.angle` |
| [CharacterBound](../Theoretical/Foundations/GroupActions/CharacterBound.lean#L20) | Via P115 · `Forms.pull_hermitian`<br>Via I 18.2 · `Forms.pull_inner` `Forms.CentralPair.zero_inner` `Forms.CentralPair.split_bound` |
| [FixedPair](../Theoretical/Foundations/GroupActions/FixedPair.lean#L20) | P116 · `Forms.angle_scalar`<br>Via P116 · `Forms.iterated_average` `Forms.common_part`<br>P116 · `Forms.CentralPair.fixed_inner`<br>P115 · `Forms.average_close`<br>P116 · `Forms.CentralPair.near_inner` |
| [Frobenius](../Theoretical/Foundations/GroupActions/Frobenius.lean#L14) | Via I 18.2 · `Forms.tprod_comm`<br>Library · `Forms.tprod_add`<br>Via P116 · `Forms.tprod_sub` `Forms.tprod_sub_left`<br>Via I 18.2 · `Forms.tprod_scale`<br>Via P115 · `Forms.tprod_self` `Forms.trSquare_sub`<br>Via P116 · `Forms.trSquare_add`<br>Via I 18.2 · `Forms.trSquare_scale` `Forms.trSquare_nonneg` `Forms.trSquare_vanish` `Forms.trace_cauchy`<br>Via P116 · `Forms.trace_le_root`<br>Via P115 · `Forms.trSquare_rank`<br>Via I 18.2 · `Forms.tprod_average`<br>Via P115 · `Forms.average_deficit`<br>Via P116 · `Forms.average_le` `Forms.average_complement` |
| [GroupProjection](../Theoretical/Foundations/GroupActions/GroupProjection.lean#L18) | Via I 18.2 · `Forms.Isometric.comp`<br>Via P116 · `Forms.Invariant.comp`<br>Via I 18.2 · `Forms.Invariant.sub`<br>Via P115 · `Forms.invariant_inverse`<br>P115 · `Forms.invariant_generate`<br>P113 · `Forms.average_fixed` `Forms.average_orthogonal`<br>Via I 18.2 · `Forms.PerpFixed.sub` `Forms.PerpFixed.average`<br>P114 · `Forms.average_symmetric`<br>Via P115 · `Forms.average_expand`<br>Via I 18.2 · `Forms.pull_average` `Forms.average_pull` `Forms.commute_average` `Forms.central_preserves` |
| [LogDet](../Theoretical/Foundations/GroupActions/LogDet.lean#L15) | Via I 19.2 · `Forms.logDet_one`<br>Via P114 · `Forms.logDet_mul` `Forms.logDet_congr`<br>Via P503 · `Forms.resolve_logDet`<br>Via I 19.1 · `Forms.logDet_add_nonneg` `Forms.logDet_mono_add` `Forms.pairLoss_nonneg`<br>P114 · `Forms.pairLoss_congr`<br>Via I 19.1 · `Forms.logDet_upper` `Forms.logDet_tangent` |
| [MetricStep](../Theoretical/Foundations/GroupActions/MetricStep.lean#L14) | Via I 19.1 · `Forms.resolve_posDef`<br>Via III 16.2 · `Forms.resolve_scale`<br>Via I 19.1 · `Forms.lower_log` `Forms.stepForm_bound` `Forms.loss_drop` |
| [Normalize](../Theoretical/Foundations/GroupActions/Normalize.lean#L17) | Via P115 · `Forms.transport_apply`<br>Via I 19.2 · `Forms.transported_isometric`<br>Via I 19.1 · `Forms.pull_inverse` `Forms.admissible_undo` `Forms.nearAt_transport`<br>P100 · `Forms.offset_diagonal` `Forms.offset_bounds`<br>Via I 19.1 · `Forms.nearAt_square` |
| [OffsetRank](../Theoretical/Foundations/GroupActions/OffsetRank.lean#L17) | P115 · `Forms.pull_rank` `Forms.offset_rank`<br>Via P115 · `Forms.pull_offset`<br>P115 · `Forms.near_offset` `Forms.near_transport` |
| [Stationary](../Theoretical/Foundations/GroupActions/Stationary.lean#L18) | Via I 19.1 · `Forms.pairLoss_comm` `Forms.totalLoss_nonnegative` `Forms.common_near`<br>I 19.1 · `Forms.nearAt_stationary` `Forms.stationary_triple` |
| [KeyLaws](../Theoretical/Foundations/GroupProgram/KeyLaws.lean#L14) | Via P093 · `RootTable.right_name` `RootTable.left_name`<br>P093 · `RootTable.shared_name`<br>Via I 25.1 · `RootTable.linked_value`<br>P093 · `RootTable.one_entry` |
| [LetterLaws](../Theoretical/Foundations/GroupProgram/LetterLaws.lean#L16) | Via I 25.1 · `RootTable.read_conjugate`<br>Via II 23.1 · `RootTable.tail_zero`<br>Via P123 · `RootTable.tail_step` `RootTable.tail_last`<br>Via I 25.1 · `RootTable.phase_label` |
| [RankBudget](../Theoretical/Foundations/GroupProgram/RankBudget.lean#L17) | I 25.1 · `RootTable.recovery_loss`<br>Via I 25.1 · `RootTable.weight_cost`<br>Via I 20.1 · `RootTable.first_cost` |
| [RecordedPowers](../Theoretical/Foundations/GroupProgram/RecordedPowers.lean#L17) | Via P124 · `RootTable.read_power` `RootTable.read_five` `RootTable.read_next`<br>P124 · `RootTable.recover_power` |
| [SuffixRanks](../Theoretical/Foundations/GroupProgram/SuffixRanks.lean#L14) | P123 · `RootTable.residual_chain`<br>Via P123 · `RootTable.partial_start` `RootTable.partial_end`<br>P123 · `RootTable.recover_word` |
| [TableLabels](../Theoretical/Foundations/GroupProgram/TableLabels.lean#L16) | Via I 20.1 · `RootTable.read_entry`<br>Via P123 · `RootTable.read_inverse`<br>Via I 20.1 · `RootTable.read_identity`<br>Via P093 · `RootTable.read_shared`<br>P093 · `RootTable.read_links`<br>Via I 20.1 · `RootTable.at_read`<br>Via P123 · `RootTable.read_letter` |
| [TestCharge](../Theoretical/Foundations/GroupProgram/TestCharge.lean#L18) | Via P093 · `RootTable.multiplication_value`<br>P093 · `RootTable.multiplication_bill` `RootTable.count_occurrences` |
| [GeneratorRepair](../Theoretical/Foundations/GroupTables/GeneratorRepair.lean#L13) | P110 · `LocalRepair.generator_action` `LocalRepair.orbit_extension` `LocalRepair.generator_repair` `LocalRepair.generator_matrix` |
| [RootLaws](../Theoretical/Foundations/GroupTables/RootLaws.lean#L13) | Via P092 · `RootTable.bracket_zero`<br>Via I 18.2 · `RootTable.zero_bracket` `RootTable.bracket_add`<br>P092 · `RootTable.mul_rule`<br>Via I 19.3 · `RootTable.left_apply` `RootTable.right_apply`<br>Via I 18.2 · `RootTable.central_add` `RootTable.central_comm`<br>Via I 19.3 · `RootTable.commute_pair`<br>P092 · `RootTable.switch_pair`<br>Via I 19.3 · `RootTable.decompose_table`<br>P092 · `RootTable.single_entry` `RootTable.entry_count` `RootTable.mark_count`<br>I 18.2 · `RootTable.root_count` `RootTable.table_count` |
| [TableRepair](../Theoretical/Foundations/GroupTables/TableRepair.lean#L15) | Via P108 · `LocalRepair.mem_family`<br>P108 · `LocalRepair.common_codim`<br>Via P108 · `LocalRepair.cost_of_agreement`<br>P108 · `LocalRepair.trivial_extension`<br>Via P108 · `LocalRepair.mem_common`<br>P108 · `LocalRepair.common_invariant` `LocalRepair.direct_repair` `LocalRepair.direct_matrix` |
| [Translation](../Theoretical/Foundations/GroupTables/Translation.lean#L12) | Via P109 · `LocalRepair.gap_comm` `LocalRepair.gap_triangle` `LocalRepair.gap_left` `LocalRepair.gap_right`<br>P109 · `LocalRepair.gap_inv`<br>Via P109 · `LocalRepair.gap_product` `LocalRepair.shift_one`<br>P109 · `LocalRepair.shift_comp`<br>Via P109 · `LocalRepair.shift_error`<br>P109 · `LocalRepair.shift_gap`<br>Via P109 · `LocalRepair.sum_left` `LocalRepair.shift_sum`<br>P109 · `LocalRepair.select_translates` |
| [UniformLetters](../Theoretical/Foundations/GroupTables/UniformLetters.lean#L22) | P117 · `Forms.inverse_rank_le`<br>Via I 19.3 · `Forms.repairAt.letter`<br>P108 · `Forms.repairAt.overlap`<br>Via P108 · `Forms.mass_map`<br>P108 · `Forms.repairAt.direct`<br>P111 · `Forms.repairAt.uniform` |
| [UniformRepair](../Theoretical/Foundations/GroupTables/UniformRepair.lean#L12) | P109 · `LocalRepair.translated_distance` `LocalRepair.translated_defect`<br>P110 · `LocalRepair.generator_price`<br>I 18.1 · `LocalRepair.uniform_matrix`<br>P111 · `LocalRepair.repair_242` |
| [ExactCharges](../Theoretical/Foundations/GroupWitness/ExactCharges.lean#L17) | I 25.1 · `RootTable.assigned_price`<br>Via I 25.1 · `RootTable.price_from_tables` |
| [PlacePowers](../Theoretical/Foundations/GroupWitness/PlacePowers.lean#L15) | Via P123 · `RootTable.assigned_target`<br>Via P124 · `RootTable.assigned_next` `RootTable.assigned_five`<br>P124 · `RootTable.assigned_power_bill` |
| [PlaceWords](../Theoretical/Foundations/GroupWitness/PlaceWords.lean#L17) | P123 · `RootTable.assigned_partial` `RootTable.assigned_step` `RootTable.assigned_word` |
| [RealizeTests](../Theoretical/Foundations/GroupWitness/RealizeTests.lean#L14) | Via II 23.1 · `RootTable.outside_last`<br>Via I 20.1 · `RootTable.uniform_test_bound` |
| [RecordedTable](../Theoretical/Foundations/GroupWitness/RecordedTable.lean#L16) | Via I 25.1 · `RootTable.table_entry`<br>Via II 23.1 · `RootTable.table_unitary`<br>Via I 25.1 · `RootTable.unitary_inverse` `RootTable.assigned_letter` |
| [RecordedWord](../Theoretical/Foundations/GroupWitness/RecordedWord.lean#L15) | Via II 23.1 · `RootTable.signed_unitary` `RootTable.tail_unitary`<br>Via I 20.1 · `RootTable.assignment_feasible` |
| [CutoffPair](../Theoretical/Foundations/HermitianForms/CutoffPair.lean#L15) | I 17.1 · `Forms.outside_mass` `Forms.cutoff_count` `Forms.cutoff_square` `Forms.cutoff_energy` |
| [DiagonalMetric](../Theoretical/Foundations/HermitianForms/DiagonalMetric.lean#L15) | Via I 17.1 · `Forms.resolve_star`<br>Via P100 · `Forms.resolve_inverse`<br>Via P117 · `Forms.resolve_rank` `Forms.resolve_norm` `Forms.energy_diagonal`<br>Via I 19.2 · `Forms.energy_nonnegative`<br>Via P117 · `Forms.transport_unitary` |
| [FormEnergy](../Theoretical/Foundations/HermitianForms/FormEnergy.lean#L14) | Via P105 · `Forms.square_diag`<br>Via I 17.1 · `Forms.square_norm` `Forms.norm_symmetric`<br>P105 · `Forms.contractive_row`<br>P106 · `Forms.scalar_row` `Forms.weighted_row` `Forms.weighted_column` `Forms.weighted_energy` |
| [NormalizedTriangle](../Theoretical/Foundations/HermitianForms/NormalizedTriangle.lean#L14) | P105 · `Forms.variance_sum`<br>Via P105 · `Forms.scaled_variance`<br>P105 · `Forms.normalized_distances`<br>Via P105 · `Forms.third_inverse`<br>P105 · `Forms.triangle_resolved`<br>P107 · `Forms.triangle_normalized` |
| [Overlaps](../Theoretical/Foundations/HermitianForms/Overlaps.lean#L16) | P104 · `Forms.swap_weight`<br>Via P512 · `Forms.frame_cancel`<br>Via P104 · `Forms.frame_back` `Forms.overlap_mean`<br>P104 · `Forms.overlap_sum` `Forms.overlap_trace`<br>Via P104 · `Forms.normalized_total` `Forms.self_mean` `Forms.skip_center` `Forms.pair_total`<br>P104 · `Forms.pair_mean`<br>Via P104 · `Forms.pair_symmetric` `Forms.pair_trace` `Forms.pair_center`<br>P104 · `Forms.normalized_lower` |
| [PairEnergy](../Theoretical/Foundations/HermitianForms/PairEnergy.lean#L14) | Via I 17.1 · `Forms.scaling_star` `Forms.scaling_sq` `Forms.scale_basis` `Forms.scale_entry` `Forms.square_conjugate` `Forms.scaled_sum` `Forms.relative_positive`<br>P105 · `Forms.pair_energy` |
| [RelativeTrace](../Theoretical/Foundations/HermitianForms/RelativeTrace.lean#L14) | Via I 17.1 · `Forms.resolve_mul`<br>Via P117 · `Forms.resolve_sub`<br>Via P100 · `Forms.resolve_add`<br>Via II 4.2 · `Forms.resolve_const`<br>Via III 16.2 · `Forms.resolve_one`<br>Via III 13.2 · `Forms.resolve_trace`<br>Via P104 · `Forms.resolve_complement`<br>P102 · `Forms.trace_pair` `Forms.center_expansion` `Forms.cancel_linear` `Forms.crossing_trace`<br>Via P104 · `Forms.offdiag_three`<br>Via P105 · `Forms.mean_lt_one`<br>P104 · `Forms.triangle_variance` |
| [SpectralWeights](../Theoretical/Foundations/HermitianForms/SpectralWeights.lean#L15) | Via P104 · `Forms.side_sum`<br>P104 · `Forms.weights_lower`<br>Via P105 · `Forms.triangle_bound`<br>P116 · `Forms.common_metric_bound` |
| [ThreeForms](../Theoretical/Foundations/HermitianForms/ThreeForms.lean#L14) | Via I 19.2 · `Forms.congruence_normalizer`<br>Via P101 · `Forms.transport_ratio` `Forms.transport_one` `Forms.trace_similar_pair`<br>P101 · `Forms.energy_congr` `Forms.cross_congr`<br>I 17.1 · `Forms.triangle`<br>Via I 19.2 · `Forms.trace_to_metric` |
| [Triangle](../Theoretical/Foundations/HermitianForms/Triangle.lean#L12) | P103 · `Forms.scalar_numerator` `Forms.scalar_near_one` `Forms.scalar_lower` `Forms.scalar_certificate` |
| [CanonicalMatrix](../Theoretical/Foundations/HomInput/CanonicalMatrix.lean#L13) | Via I 5.1 · `HomInput.represent` `HomInput.ordinary_bits` |
| [DecodeRelation](../Theoretical/Foundations/HomInput/DecodeRelation.lean#L14) | Via I 5.1 · `HomInput.bit_read` `HomInput.read_diagonal` `HomInput.read_symmetric`<br>I 5.1 · `HomInput.read_code` |
| [GraphNames](../Theoretical/Foundations/HomInput/GraphNames.lean#L14) | I 5.1 · `HomInput.canonical` `HomInput.graph_languages` |
| [InputPrograms](../Theoretical/Foundations/HomInput/InputPrograms.lean#L16) | I 5.1 · `HomInput.domain_of_list` `HomInput.zero_decider` |
| [NameCases](../Theoretical/Foundations/HomInput/NameCases.lean#L18) | I 5.1 · `HomInput.named_odd` `HomInput.named_cycle` |
| [RelabelTarget](../Theoretical/Foundations/HomInput/RelabelTarget.lean#L13) | Via I 5.1 · `HomInput.transport`<br>I 5.1 · `HomInput.target_names` `HomInput.source_names` |
| [RemoveOrientation](../Theoretical/Foundations/HomInput/RemoveOrientation.lean#L13) | I 5.1 · `HomInput.forget_direction` `HomInput.assignment_iff` |
| [RowOrthogonality](../Theoretical/Foundations/HomInput/RowOrthogonality.lean#L17) | I 5.1 · `HomInput.row_orth`<br>Via I 5.1 · `HomInput.projection_rows` |
| [RuleOutLoops](../Theoretical/Foundations/HomInput/RuleOutLoops.lean#L13) | I 5.1 · `HomInput.diagonal_obstruction` `HomInput.clique_obstruction` |
| [GeometricWindow](../Theoretical/Foundations/ImageOrder/GeometricWindow.lean#L13) | P157 · `RootTable.first_extension`<br>Via I 25.2 · `RootTable.angular_margin` |
| [ImageCapacity](../Theoretical/Foundations/ImageOrder/ImageCapacity.lean#L12) | Via I 16.1 · `RootTable.matrix_size` `RootTable.image_capacity` |
| [OrbitMultiplicity](../Theoretical/Foundations/ImageOrder/OrbitMultiplicity.lean#L12) | I 16.1 · `RootTable.sector_multiplicity` |
| [SizeEstimate](../Theoretical/Foundations/ImageOrder/SizeEstimate.lean#L12) | P157 · `RootTable.logarithmic_cost` |
| [FieldAssignment](../Theoretical/Foundations/LongProgram/FieldAssignment.lean#L16) | Via I 21.1 · `RootTable.read_field` `RootTable.original_unitaries` `RootTable.signed_field` `RootTable.suffix_field` `RootTable.restored_assignment` |
| [OriginalCharge](../Theoretical/Foundations/LongProgram/OriginalCharge.lean#L15) | Via I 20.1 · `RootTable.original_difference`<br>I 20.1 · `RootTable.original_numerator`<br>Via I 21.1 · `RootTable.original_back`<br>I 21.1 · `RootTable.original_recovery` |
| [OriginalComparison](../Theoretical/Foundations/LongProgram/OriginalComparison.lean#L14) | I 21.1 · `RootTable.original_restored`<br>Via I 20.1 · `RootTable.original_comparison` |
| [OriginalEvaluation](../Theoretical/Foundations/LongProgram/OriginalEvaluation.lean#L17) | P094 · `RootTable.original_quartic_eval` `RootTable.original_word_eval`<br>Via I 20.1 · `RootTable.original_word_read` `RootTable.original_last` |
| [BitColumns](../Theoretical/Foundations/LoopMachine/BitColumns.lean#L12) | Via I 12.3 · `Bounded.Stack.NumberProgram.shift` `Bounded.Stack.NumberProgram.bit` `Bounded.Stack.NumberProgram.width` |
| [ChooseStack](../Theoretical/Foundations/LoopMachine/ChooseStack.lean#L14) | Via I 12.3 · `Bounded.Stack.WordProgram.discard` `Bounded.Stack.WordProgram.branch` |
| [EraseStack](../Theoretical/Foundations/LoopMachine/EraseStack.lean#L10) | Via I 12.3 · `Bounded.Stack.erase_run` `Bounded.Stack.Can.clear` |
| [ListPrinter](../Theoretical/Foundations/LoopMachine/ListPrinter.lean#L12) | Via I 12.3 · `Bounded.Stack.prepend_test` `Bounded.Stack.print_words` |
| [LoopFrameKeys](../Theoretical/Foundations/LoopMachine/LoopFrameKeys.lean#L14) | Via I 12.3 · `Bounded.Stack.Access.number` `Bounded.Stack.active_access` `Bounded.Stack.active_word` `Bounded.Stack.active_index` `Bounded.Stack.active_at` |
| [LoopResult](../Theoretical/Foundations/LoopMachine/LoopResult.lean#L15) | Via I 12.3 · `Bounded.Stack.loop_counter` `Bounded.Stack.loop_start` `Bounded.Stack.loop_end` |
| [LoopScope](../Theoretical/Foundations/LoopMachine/LoopScope.lean#L12) | Via I 12.3 · `Bounded.Stack.compile_step` |
| [LoopStep](../Theoretical/Foundations/LoopMachine/LoopStep.lean#L13) | Via I 12.3 · `Bounded.Stack.unary_succ` `Bounded.Stack.unary_tail` `Bounded.Stack.step_body` |
| [NextScope](../Theoretical/Foundations/LoopMachine/NextScope.lean#L13) | Via I 12.3 · `Bounded.Stack.WordProgram.ext` `Bounded.Stack.WordProgram.view` `Bounded.Stack.WordProgram.up` `Bounded.Stack.unary_length` `Bounded.Stack.NumberProgram.small` `Bounded.Stack.NumberProgram.ext`<br>Library · `Bounded.Stack.NumberProgram.view`<br>Via I 12.3 · `Bounded.Stack.NumberProgram.up` |
| [RapidCosts](../Theoretical/Foundations/LoopMachine/RapidCosts.lean#L14) | Via I 12.3 · `Bounded.Stack.Small.base` `Bounded.Stack.Small.const` `Bounded.Stack.Small.mono` `Bounded.Stack.Small.add` `Bounded.Stack.Small.mul` `Bounded.Stack.Small.view` |
| [ReadRegister](../Theoretical/Foundations/LoopMachine/ReadRegister.lean#L14) | Via I 12.3 · `Bounded.Stack.Can.copy` `Bounded.Stack.WordProgram.register` `Bounded.Stack.WordProgram.last` `Bounded.Stack.NumberProgram.last` |
| [RefillStack](../Theoretical/Foundations/LoopMachine/RefillStack.lean#L12) | Via I 12.3 · `Bounded.Stack.Can.reverse` `Bounded.Stack.Can.refill` |
| [RegisterLoop](../Theoretical/Foundations/LoopMachine/RegisterLoop.lean#L14) | I 12.3 · `Bounded.Stack.WordProgram.counted`<br>Via I 12.3 · `Bounded.Stack.NumberProgram.counted` |
| [RunBounds](../Theoretical/Foundations/LoopMachine/RunBounds.lean#L14) | Via I 12.3 · `Bounded.Stack.Can.of_bound` `Bounded.Stack.Can.exact_time` `Bounded.Stack.Can.replace` `Bounded.Stack.Can.finish` `Bounded.Stack.Can.view` `Bounded.Stack.Can.thenDo` |
| [RunNames](../Theoretical/Foundations/LoopMachine/RunNames.lean#L10) | Via I 12.3 · `Bounded.Stack.Runs.openAt` |
| [ShiftBits](../Theoretical/Foundations/LoopMachine/ShiftBits.lean#L13) | Via I 12.3 · `Bounded.Stack.shift_bits` `Bounded.Stack.Can.shift` |
| [SplitBits](../Theoretical/Foundations/LoopMachine/SplitBits.lean#L12) | Via I 12.3 · `Bounded.Stack.shift_two` `Bounded.Stack.split_bits` `Bounded.Stack.Can.split_bits` |
| [StackNames](../Theoretical/Foundations/LoopMachine/StackNames.lean#L11) | Via I 12.3 · `Bounded.Stack.insert_read` `Bounded.Stack.insert_put` `Bounded.Stack.insert_clear` |
| [StackSweep](../Theoretical/Foundations/LoopMachine/StackSweep.lean#L13) | Via I 12.3 · `Bounded.Stack.shift_one` `Bounded.Stack.revBits_cons` |
| [StackTests](../Theoretical/Foundations/LoopMachine/StackTests.lean#L12) | Via I 12.3 · `Bounded.Stack.WordProgram.drop` `Bounded.Stack.WordProgram.head` `Bounded.Stack.WordProgram.atIndex` |
| [StepUpdate](../Theoretical/Foundations/LoopMachine/StepUpdate.lean#L14) | Via I 12.3 · `Bounded.Stack.WordProgram.write` |
| [StoreUpdate](../Theoretical/Foundations/LoopMachine/StoreUpdate.lean#L12) | Via I 12.3 · `Bounded.Stack.put_here` `Bounded.Stack.put_there` `Bounded.Stack.put_twice` `Bounded.Stack.put_back` `Bounded.Stack.put_swap` |
| [TapeCode](../Theoretical/Foundations/LoopMachine/TapeCode.lean#L10) | I 12.3 · `Bounded.Stack.evaluate` |
| [TapeInput](../Theoretical/Foundations/LoopMachine/TapeInput.lean#L17) | Via I 12.3 · `Bounded.Stack.Available.bound` `Bounded.Stack.Available.read` |
| [TapeLoops](../Theoretical/Foundations/LoopMachine/TapeLoops.lean#L13) | Via I 12.3 · `Bounded.Stack.Available.total` `Bounded.Stack.Available.carry` |
| [TapeSetup](../Theoretical/Foundations/LoopMachine/TapeSetup.lean#L16) | Via I 12.3 · `Bounded.Stack.Available.view` `Bounded.Stack.Available.push` `Bounded.Stack.available_input` |
| [TimeBlocks](../Theoretical/Foundations/LoopMachine/TimeBlocks.lean#L13) | Via I 12.3 · `Bounded.Stack.Can.pass` `Bounded.Stack.Can.push` `Bounded.Stack.Can.pop` `Bounded.Stack.Can.insertAt` |
| [TimeBranch](../Theoretical/Foundations/LoopMachine/TimeBranch.lean#L14) | Via I 12.3 · `Bounded.Stack.Can.branch` |
| [TimeRepeat](../Theoretical/Foundations/LoopMachine/TimeRepeat.lean#L12) | Via I 12.3 · `Bounded.Stack.run_suffix` `Bounded.Stack.Can.repeat_until` |
| [TransferPrinter](../Theoretical/Foundations/LoopMachine/TransferPrinter.lean#L12) | I 12.3 · `Bounded.Printer.stack`<br>Via I 12.2 · `Bounded.Transduces.stack`<br>I 12.2 · `Bounded.Transduces.tm2` `Bounded.Transduces.finite_alphabet` |
| [UnaryActions](../Theoretical/Foundations/LoopMachine/UnaryActions.lean#L13) | Via I 12.3 · `Bounded.Stack.NumberProgram.const` `Bounded.Stack.NumberProgram.succ` `Bounded.Stack.NumberProgram.prev` `Bounded.Stack.unary_empty` `Bounded.Stack.NumberProgram.zeroCase` |
| [UnaryOrder](../Theoretical/Foundations/LoopMachine/UnaryOrder.lean#L12) | Via I 12.3 · `Bounded.Stack.NumberProgram.leCase` `Bounded.Stack.NumberProgram.min` `Bounded.Stack.NumberProgram.same` `Bounded.Stack.NumberProgram.lt` |
| [UnaryQuotient](../Theoretical/Foundations/LoopMachine/UnaryQuotient.lean#L13) | Via I 12.3 · `Bounded.Stack.NumberProgram.div` `Bounded.Stack.NumberProgram.rem` |
| [UnarySum](../Theoretical/Foundations/LoopMachine/UnarySum.lean#L12) | Via I 12.3 · `Bounded.Stack.NumberProgram.add` `Bounded.Stack.NumberProgram.sub` `Bounded.Stack.NumberProgram.mul` |
| [UnaryTables](../Theoretical/Foundations/LoopMachine/UnaryTables.lean#L12) | Via I 12.3 · `Bounded.Stack.NumberProgram.gate` |
| [UnaryTotal](../Theoretical/Foundations/LoopMachine/UnaryTotal.lean#L12) | Via I 12.3 · `Bounded.Stack.NumberProgram.total` |
| [WordActions](../Theoretical/Foundations/LoopMachine/WordActions.lean#L12) | Via I 12.3 · `Bounded.Stack.WordProgram.nil` `Bounded.Stack.WordProgram.cons` `Bounded.Stack.WordProgram.literal` `Bounded.Stack.WordProgram.tail` |
| [WordLength](../Theoretical/Foundations/LoopMachine/WordLength.lean#L13) | Via I 12.3 · `Bounded.Stack.WordProgram.size` |
| [AdjacencyWord](../Theoretical/Foundations/LoopQuotient/AdjacencyWord.lean#L12) | Via I 12.2 · `Bounded.emit_adjacency` |
| [CountVisits](../Theoretical/Foundations/LoopQuotient/CountVisits.lean#L11) | Via I 12.2 · `Bounded.labelCount_succ` `Bounded.labelCount_mono` `Bounded.firstVisit.increases` `Bounded.firstVisit.unique` `Bounded.firstVisit.exists_index` |
| [CoveredNames](../Theoretical/Foundations/LoopQuotient/CoveredNames.lean#L13) | Via I 12.2 · `Bounded.first_occurrence`<br>I 12.2 · `Bounded.covered_numbering` |
| [IndexScan](../Theoretical/Foundations/LoopQuotient/IndexScan.lean#L11) | I 12.2 · `Bounded.scan_edge` |
| [ScanLabels](../Theoretical/Foundations/LoopQuotient/ScanLabels.lean#L12) | Via I 12.2 · `Bounded.scan_first` `Bounded.scan_width` `Bounded.skip_counter` `Bounded.scan_index` |
| [SelectVisit](../Theoretical/Foundations/LoopQuotient/SelectVisit.lean#L11) | Via I 12.2 · `Bounded.firstVisit.label_eq` `Bounded.labelAt_spec` |
| [JointProjection](../Theoretical/Foundations/MagicSquare/JointProjection.lean#L15) | Via I 3.1 · `Magic.commute_select` `Magic.select_commute` `Magic.projection_product` `Magic.conflicting` |
| [MagicClassical](../Theoretical/Foundations/MagicSquare/MagicClassical.lean#L14) | Via I 3.1 · `Magic.different_lines` `Magic.missed_line` `Magic.bound_five`<br>I 3.1 · `Magic.five_positive` `Magic.independence` |
| [MagicConflicts](../Theoretical/Foundations/MagicSquare/MagicConflicts.lean#L14) | Via I 3.1 · `Magic.conflicting_cells` `Magic.distinct_answers`<br>I 3.1 · `Magic.edge_zero` |
| [MagicEigen](../Theoretical/Foundations/MagicSquare/MagicEigen.lean#L16) | Via I 3.1 · `Magic.joint_projection` `Magic.first_sign` `Magic.second_sign` `Magic.third_sign` `Magic.cell_sign`<br>I 3.1 · `Magic.spectral_admissible` `Magic.spectral_excluded` `Magic.joint_complete` |
| [MagicEntries](../Theoretical/Foundations/MagicSquare/MagicEntries.lean#L15) | Via I 3.1 · `Magic.tensor_entries` `Magic.board_entries` `Magic.select_entries`<br>I 3.1 · `Magic.table_entries` |
| [MagicLines](../Theoretical/Foundations/MagicSquare/MagicLines.lean#L14) | Via I 3.1 · `Magic.board_star` `Magic.board_square` `Magic.observable_star` `Magic.observable_square` `Magic.initial_pair`<br>I 3.1 · `Magic.line_parity`<br>Via I 3.1 · `Magic.first_commute` `Magic.third_equals`<br>I 3.1 · `Magic.line_commute` |
| [MagicMeasurements](../Theoretical/Foundations/MagicSquare/MagicMeasurements.lean#L14) | Via I 3.1 · `Magic.full_row`<br>I 3.1 · `Magic.six_measurements` `Magic.quantum` |
| [MagicPacking](../Theoretical/Foundations/MagicSquare/MagicPacking.lean#L16) | Via I 3.1 · `Magic.table_fits` `Magic.context_rank` `Magic.packing_rank` `Magic.packing_score`<br>I 3.1 · `Magic.rank_bound`<br>Via I 3.1 · `Magic.order_bound` `Magic.order_four`<br>I 3.1 · `Magic.all_orders` |
| [MagicParity](../Theoretical/Foundations/MagicSquare/MagicParity.lean#L14) | Via I 3.1 · `Magic.spin_product`<br>I 3.1 · `Magic.signs_exact` `Magic.no_consistent_six` |
| [PauliPairs](../Theoretical/Foundations/MagicSquare/PauliPairs.lean#L15) | Via I 3.1 · `Magic.pauli_star` `Magic.pauli_squares`<br>Via P012 · `Magic.xz` `Magic.zx`<br>Via I 3.1 · `Magic.tensor_star` `Magic.tensor_one`<br>Via P012 · `Magic.tensor_mul` `Magic.tensor_scale`<br>P012 · `Magic.two_crossings` `Magic.last_crossing` |
| [SignFactors](../Theoretical/Foundations/MagicSquare/SignFactors.lean#L15) | Via I 3.1 · `Magic.signed_mul` `Magic.mul_signed` `Magic.signed_twice` `Magic.signed_star` `Magic.select_star` `Magic.select_sum` `Magic.select_eigen` `Magic.left_accept` `Magic.right_accept` `Magic.rejects` `Magic.select_projection` |
| [AtomLogic](../Theoretical/Foundations/Oracle/AtomLogic.lean#L13) | Via I 27.1 · `Effective.Computes.flag_run`<br>Via P030 · `Effective.Computes.ext`<br>Via II 32.3 · `Effective.Computes.swap`<br>Via I 30.2 · `Effective.Computes.lift`<br>Via I 5.1 · `Effective.Computes.comp`<br>Via I 12.1 · `Effective.Computes.codes`<br>Via I 27.1 · `Effective.Computes.ite`<br>Via P027 · `Effective.Computes.not` `Effective.Computes.and` `Effective.Computes.or`<br>Via II 32.3 · `Effective.Computes.imp`<br>Via I 5.1 · `Effective.Computes.iff`<br>Via I 29.2 · `Effective.Computes.reject`<br>Via I 13.1 · `Effective.Computes.pair_eq` |
| [BasicRaw](../Theoretical/Foundations/Oracle/BasicRaw.lean#L13) | Via I 30.2 · `Effective.Raw.oracle`<br>Via I 5.1 · `Effective.Raw.of_computable`<br>Via II 32.1 · `Effective.Raw.computable`<br>Via I 30.2 · `Effective.Raw.swap`<br>Via I 5.1 · `Effective.Raw.comp` `Effective.Raw.pair` `Effective.Raw.left` `Effective.Raw.right`<br>Via I 27.1 · `Effective.Raw.prim` |
| [BasicRun](../Theoretical/Foundations/Oracle/BasicRun.lean#L13) | Via I 27.1 · `Effective.Run.ext`<br>Via II 31.3 · `Effective.Run.iff_raw`<br>Via I 27.1 · `Effective.Run.of_computable`<br>Via II 31.3 · `Effective.Run.computable`<br>Via I 30.2 · `Effective.Run.oracle` `Effective.Run.swap`<br>Via I 5.1 · `Effective.Run.id` `Effective.Run.const`<br>Via I 30.2 · `Effective.Run.lift`<br>Via I 5.1 · `Effective.Run.comp` `Effective.Run.pair` `Effective.Run.fst` `Effective.Run.snd`<br>Via P368 · `Effective.Run.left` `Effective.Run.right`<br>Via II 32.1 · `Effective.Run.decode`<br>Via I 5.1 · `Effective.Run.codes`<br>Library · `Effective.Run.eval` `Effective.Run.uncurry`<br>Via I 5.1 · `Effective.Run.prim` |
| [BoolSearch](../Theoretical/Foundations/Oracle/BoolSearch.lean#L16) | Via P381 · `Effective.bounded_stages`<br>Via I 29.3 · `Effective.Lists.all_lt`<br>Library · `Effective.Lists.ex_lt` `Effective.Lists.all_le` `Effective.Lists.ex_le`<br>Via P195 · `Effective.Computes.number` |
| [BoundedSum](../Theoretical/Foundations/Oracle/BoundedSum.lean#L16) | Via P330 · `Effective.Run.nsum`<br>Via II 32.3 · `Effective.Run.qsum`<br>Library · `Effective.Run.nprod` `Effective.Run.qprod` |
| [CountedSteps](../Theoretical/Foundations/Oracle/CountedSteps.lean#L13) | Via II 32.1 · `Effective.Raw.steps` `Effective.Run.steps` `Effective.Run.loop` |
| [FiniteSimulation](../Theoretical/Foundations/Oracle/FiniteSimulation.lean#L16) | Via I 30.2 · `Effective.simulation`<br>Via II 31.3 · `Effective.sees`<br>Via II 32.1 · `Effective.seen_iff`<br>Via P381 · `Effective.seen_mono` `Effective.seen_halt`<br>Via II 32.1 · `Effective.halt_seen`<br>Via II 28.1 · `Effective.halting_list` |
| [Halting](../Theoretical/Foundations/Oracle/Halting.lean#L14) | I 28.3 · `Effective.no_complement`<br>Via P029 · `Effective.no_decision`<br>Via I 29.3 · `Effective.Lists.jump_decides`<br>Via P079 · `Effective.Lists.decided`<br>P029 · `Effective.complete_jump` |
| [JumpClosed](../Theoretical/Foundations/Oracle/JumpClosed.lean#L13) | Via I 29.3 · `Effective.PiTwo.complement` `Effective.piTwo_of_complement`<br>I 29.3 · `Effective.post_two` |
| [LimitClosure](../Theoretical/Foundations/Oracle/LimitClosure.lean#L15) | Via I 29.3 · `Effective.jump_stages` `Effective.recursive_stages` `Effective.Run.stages` |
| [LimitFind](../Theoretical/Foundations/Oracle/LimitFind.lean#L16) | Via P205 · `Effective.Computes.minimum`<br>Via I 29.3 · `Effective.Stages.find` |
| [LimitPair](../Theoretical/Foundations/Oracle/LimitPair.lean#L16) | Via I 29.3 · `Effective.Stages.total` `Effective.Stages.pair` `Effective.Stages.comp` |
| [LimitStep](../Theoretical/Foundations/Oracle/LimitStep.lean#L14) | Via I 29.3 · `Effective.Stages.recursion` |
| [NatRules](../Theoretical/Foundations/Oracle/NatRules.lean#L15) | Via II 31.3 · `Effective.Run.nadd`<br>Via I 28.2 · `Effective.Run.nsub`<br>Via I 5.1 · `Effective.Run.nmul`<br>Via P381 · `Effective.Run.ndiv`<br>Via I 5.1 · `Effective.Run.nmod`<br>Library · `Effective.Run.nmin`<br>Via I 28.2 · `Effective.Run.nmax`<br>Via II 31.3 · `Effective.Run.npair`<br>Via I 27.1 · `Effective.Run.unpair`<br>Via II 32.1 · `Effective.Run.succ`<br>Via I 12.1 · `Effective.Run.nle`<br>Via P027 · `Effective.Run.nlt`<br>Via P368 · `Effective.Run.neqNat` |
| [OracleLoop](../Theoretical/Foundations/Oracle/OracleLoop.lean#L19) | Via I 5.1 · `Effective.Run.npow`<br>Via P205 · `Effective.Run.sup`<br>Via I 29.2 · `Effective.Computes.ex_lt`<br>Via I 30.2 · `Effective.Computes.all_lt`<br>Via P030 · `Effective.Computes.ex_le`<br>Via I 12.1 · `Effective.Computes.all_le` |
| [OracleSearch](../Theoretical/Foundations/Oracle/OracleSearch.lean#L14) | Via I 29.1 · `Effective.Computes.select`<br>Via I 30.2 · `Effective.Run.of_graph`<br>Via P257 · `Effective.Computes.lists`<br>Via I 5.1 · `Effective.Lists.ext`<br>Via II 32.3 · `Effective.Lists.swap` `Effective.Lists.lift`<br>Via I 5.1 · `Effective.Lists.comp`<br>Via I 29.2 · `Effective.Lists.select`<br>Via P257 · `Effective.Lists.exists_code` `Effective.Lists.and`<br>Via II 32.3 · `Effective.Lists.or`<br>Via P257 · `Effective.Lists.decide` |
| [PiLogic](../Theoretical/Foundations/Oracle/PiLogic.lean#L13) | Via I 28.2 · `Effective.ManyOne.trans`<br>Via II 32.4 · `Effective.ManyOne.compl` `Effective.ManyOne.pull`<br>Via P401 · `Effective.PiTwo.ext` `Effective.PiTwo.comp`<br>Via I 27.1 · `Effective.PiTwo.of_all` `Effective.PiTwo.tests`<br>Via I 13.1 · `Effective.PiTwo.and`<br>Via I 28.2 · `Effective.Computes.piTwo` `Effective.Lists.compl_piTwo`<br>Via I 13.1 · `Effective.PiTwo.all_nat`<br>P401 · `Effective.ManyOne.piTwo`<br>Library · `Effective.HardPiTwo.trans` |
| [PiThreeLogic](../Theoretical/Foundations/Oracle/PiThreeLogic.lean#L13) | Via I 28.2 · `Effective.PiThree.ext` `Effective.PiThree.of_negatives` `Effective.PiTwo.piThree` `Effective.PiThree.and` |
| [RatArray](../Theoretical/Foundations/Oracle/RatArray.lean#L18) | Via II 31.3 · `Effective.Run.fraction_read`<br>Via P381 · `Effective.Run.frac` `Effective.Run.toRat`<br>Via I 27.1 · `Effective.Run.qbinary` `Effective.Run.qadd`<br>Via II 31.3 · `Effective.Run.qneg` `Effective.Run.qsub`<br>Via I 29.1 · `Effective.Run.qmul`<br>Via P027 · `Effective.Run.qle`<br>Via II 31.3 · `Effective.Run.qlt`<br>Via I 13.1 · `Effective.Run.qeq` |
| [RatRules](../Theoretical/Foundations/Oracle/RatRules.lean#L17) | Via P381 · `Effective.Run.qinv` `Effective.Run.qdiv`<br>Via I 29.3 · `Effective.Run.qpow`<br>Via I 29.2 · `Effective.Run.qabs`<br>Via P079 · `Effective.Run.qmax`<br>Library · `Effective.Run.qmin` |
| [RawSearch](../Theoretical/Foundations/Oracle/RawSearch.lean#L13) | Via II 32.1 · `Effective.Raw.first` `Effective.Computes.first` |
| [SearchMachine](../Theoretical/Foundations/Oracle/SearchMachine.lean#L16) | Via P204 · `Effective.search_program`<br>Via I 30.2 · `Effective.search_halt`<br>Via II 31.3 · `Effective.list_code` |
| [ReadBasic](../Theoretical/Foundations/OracleValues/ReadBasic.lean#L15) | Via II 32.3 · `Effective.Measures.ext`<br>Via P257 · `Effective.Measures.comp`<br>Via II 28.1 · `Effective.Measures.swap` `Effective.Measures.lift`<br>Via II 32.3 · `Effective.Measures.at_input`<br>Via P257 · `Effective.Reads.measure`<br>Via P391 · `Effective.Reads.name`<br>Via P257 · `Effective.Run.measure`<br>Via II 32.3 · `Effective.Measures.const`<br>Via II 28.1 · `Effective.Measures.neg`<br>Via P257 · `Effective.Measures.add`<br>Via II 28.1 · `Effective.Measures.sub` |
| [ReadCompare](../Theoretical/Foundations/OracleValues/ReadCompare.lean#L16) | Via P257 · `Effective.Measures.positive` `Effective.Measures.lt`<br>Via II 32.4 · `Effective.Measures.ne`<br>Via I 13.1 · `Effective.Measures.lower` `Effective.Measures.upper` |
| [ReadCuts](../Theoretical/Foundations/OracleValues/ReadCuts.lean#L15) | Via P257 · `Effective.measure_cuts`<br>P197 · `Effective.measures_iff_cuts` |
| [CountBound](../Theoretical/Foundations/OrbitResidual/CountBound.lean#L15) | Via I 14.2 · `CyclicCost.additive_bound`<br>I 14.2 · `CyclicCost.cover_count` |
| [ShiftLines](../Theoretical/Foundations/OrbitResidual/ShiftLines.lean#L15) | Via I 14.2 · `CyclicCost.step_unitary` `CyclicCost.step_pow` `CyclicCost.translated` `CyclicCost.residual_zero` |
| [EqualRanks](../Theoretical/Foundations/OrderComparisons/EqualRanks.lean#L13) | Via I 22.1 · `OrderAudit.projection_rank_loss`<br>I 22.1 · `OrderAudit.projection_intersection` |
| [ExactDistance](../Theoretical/Foundations/OrderComparisons/ExactDistance.lean#L14) | I 9.2 · `OrderAudit.projection_distance` |
| [LeastClearing](../Theoretical/Foundations/OrderComparisons/LeastClearing.lean#L14) | Via I 9.1 · `OrderAudit.cleared_multiple` `OrderAudit.cleared_residue` `OrderAudit.least_clearing_dvd` |
| [NormCompression](../Theoretical/Foundations/OrderComparisons/NormCompression.lean#L16) | Via I 8.2 · `OrderAudit.column_frame` `OrderAudit.intertwines_realify` |
| [RangeKernels](../Theoretical/Foundations/OrderComparisons/RangeKernels.lean#L14) | Via I 22.1 · `OrderAudit.stacked_kernel` `OrderAudit.joined_ranges` `OrderAudit.fixed_on_range` `OrderAudit.kernel_split` |
| [RealIsometry](../Theoretical/Foundations/OrderComparisons/RealIsometry.lean#L14) | Via I 8.2 · `OrderAudit.frame_norm`<br>I 8.2 · `OrderAudit.realify_norm` |
| [ScalarExtension](../Theoretical/Foundations/OrderComparisons/ScalarExtension.lean#L13) | Via I 8.1 · `OrderAudit.idempotent_trace`<br>I 8.1 · `OrderAudit.scalar_rank` |
| [CycleKernel](../Theoretical/Foundations/Packing/CycleKernel.lean#L12) | P019 · `Cycle.kernel_path` |
| [CyclePath](../Theoretical/Foundations/Packing/CyclePath.lean#L14) | P019 · `Cycle.angle_along_path` `Cycle.excess_angle`<br>Via II 8.1 · `Cycle.below_jump` |
| [CyclePlane](../Theoretical/Foundations/Packing/CyclePlane.lean#L14) | Via P016 · `Cycle.ray_dot`<br>Via P019 · `Cycle.ray_isometry`<br>Via P018 · `Cycle.ray_norm` `Cycle.plane_proj`<br>Via P019 · `Cycle.plane_rank`<br>Via P018 · `Cycle.plane_real` `Cycle.plane_edge`<br>P020 · `Cycle.jump_positive` `Cycle.step_cos`<br>Via P018 · `Cycle.edge_angle`<br>P018 · `Cycle.plane_fits` |
| [ProjectionAngle](../Theoretical/Foundations/Packing/ProjectionAngle.lean#L16) | Via P488 · `Cycle.apply_twice`<br>Via P019 · `Cycle.hermitian_move` `Cycle.neighbor_norm`<br>P019 · `Cycle.residual_ne_zero`<br>Via P019 · `Cycle.angle_projected` `Cycle.angle_closing` |
| [PaddedLower](../Theoretical/Foundations/Padded/PaddedLower.lean#L17) | Via P201 · `Saturation.lift_left` `Saturation.lift_right`<br>Via I 30.2 · `Saturation.extend_padding`<br>Via P201 · `Saturation.base_independent` |
| [PaddedNear](../Theoretical/Foundations/Padded/PaddedNear.lean#L17) | P201 · `Saturation.remove_padding` |
| [PaddedSize](../Theoretical/Foundations/Padded/PaddedSize.lean#L17) | Via I 30.1 · `Saturation.padded_card` `Saturation.padded_connected` `Saturation.Constant.base_pos`<br>Via P201 · `Saturation.Constant.size_bound` `Saturation.Constant.side_size` `Saturation.Constant.cap_floor` `Saturation.Constant.cap_side` |
| [PeelBlock](../Theoretical/Foundations/Padded/PeelBlock.lean#L16) | Via P201 · `Saturation.mask_entry` `Saturation.remove_one` |
| [PeelRadius](../Theoretical/Foundations/Padded/PeelRadius.lean#L14) | Via I 2.1 · `Saturation.next_window`<br>Via P201 · `Saturation.peel_step`<br>Via I 27.1 · `Saturation.peeled_error` |
| [StripClique](../Theoretical/Foundations/Padded/StripClique.lean#L17) | Via P201 · `Saturation.strip_ranks` `Saturation.strip_cap` |
| [CorrectEdges](../Theoretical/Foundations/PreciseOrders/CorrectEdges.lean#L15) | I 10.1 · `OrderAudit.correct_edges` |
| [ExactGrid](../Theoretical/Foundations/PreciseOrders/ExactGrid.lean#L15) | I 8.1 · `OrderAudit.fixed_grid` `OrderAudit.integer_grid` |
| [LeastDenominators](../Theoretical/Foundations/PreciseOrders/LeastDenominators.lean#L14) | Via I 9.1 · `OrderAudit.clear_fraction` `OrderAudit.least_denominator` |
| [LargeControl](../Theoretical/Foundations/PrimePacking/LargeControl.lean#L15) | Via P091 · `RootTable.main_quota_ge_three` |
| [ShortResiduals](../Theoretical/Foundations/PrimePacking/ShortResiduals.lean#L18) | Via P091 · `RootTable.numerator_zero_iff` `RootTable.short_residuals` |
| [EvaluatePrime](../Theoretical/Foundations/PrimeProgram/EvaluatePrime.lean#L16) | Via I 25.1 · `RootTable.prime_item_val` `RootTable.prime_letter_val` `RootTable.prime_word_val` `RootTable.prime_multiplication` `RootTable.prime_word_test` `RootTable.prime_quartic_test` |
| [PrimeOccurrence](../Theoretical/Foundations/PrimeProgram/PrimeOccurrence.lean#L16) | P091 · `RootTable.prime_numerator`<br>Via I 25.1 · `RootTable.prime_constant_cost` |
| [SharedPrimeKeys](../Theoretical/Foundations/PrimeProgram/SharedPrimeKeys.lean#L15) | Via I 20.1 · `RootTable.primary_key` `RootTable.prime_read_one` `RootTable.prime_read_link`<br>Via I 25.1 · `RootTable.prime_write_feasible` `RootTable.prime_read_write` |
| [CloneNumbers](../Theoretical/Foundations/PrintedCorrection/CloneNumbers.lean#L13) | Via I 28.1 · `PrintedCorrection.frame_count` `PrintedCorrection.clone_count` `PrintedCorrection.weight_bound` `PrintedCorrection.size` |
| [FillerCost](../Theoretical/Foundations/PrintedCorrection/FillerCost.lean#L19) | Via I 28.1 · `PrintedCorrection.close_active` `PrintedCorrection.close_spares` `PrintedCorrection.resolved_panel` |
| [FrameBalance](../Theoretical/Foundations/PrintedCorrection/FrameBalance.lean#L15) | Via I 28.1 · `PrintedCorrection.first_deficit` `PrintedCorrection.corrected_zero` `PrintedCorrection.budget_arithmetic` `PrintedCorrection.score_bound` |
| [FrameInjection](../Theoretical/Foundations/PrintedCorrection/FrameInjection.lean#L14) | Via I 28.1 · `PrintedCorrection.width` `PrintedCorrection.extra_count` `PrintedCorrection.slot_injective` `PrintedCorrection.slot_bijective` `PrintedCorrection.pick_injective` `PrintedCorrection.row_frame` `PrintedCorrection.row_injective` `PrintedCorrection.cross_ne` |
| [FrameLoss](../Theoretical/Foundations/PrintedCorrection/FrameLoss.lean#L16) | Via I 28.1 · `PrintedCorrection.losses` `PrintedCorrection.one_panel` `PrintedCorrection.panel_loss` |
| [FrameTests](../Theoretical/Foundations/PrintedCorrection/FrameTests.lean#L16) | Via I 28.1 · `PrintedCorrection.irreflexive` `PrintedCorrection.graph_iff`<br>I 28.1 · `PrintedCorrection.edge_bit`<br>Via I 28.1 · `PrintedCorrection.lift_graph` `PrintedCorrection.main_fits` `PrintedCorrection.row_fits` `PrintedCorrection.cross_fits` |
| [PanelRecovery](../Theoretical/Foundations/PrintedCorrection/PanelRecovery.lean#L19) | Via I 28.1 · `PrintedCorrection.panel_recovery` `PrintedCorrection.rank_remainder` `PrintedCorrection.scale_large` |
| [BudgetClosure](../Theoretical/Foundations/Quantifiers/BudgetClosure.lean#L14) | Via I 11.1 · `strict_cost_of_window_budget` `cost_at_closure` `complex_positive_cost` `real_positive_cost` |
| [CostAlternatives](../Theoretical/Foundations/Quantifiers/CostAlternatives.lean#L13) | P060 · `unbounded_alternatives` |
| [CostConvergence](../Theoretical/Foundations/Quantifiers/CostConvergence.lean#L15) | I 11.1 · `tendsto_positive_cost`<br>P060 · `escape_iff_positive_cost`<br>P156 · `Escapes.unbounded` |
| [FixedMetric](../Theoretical/Foundations/Quantifiers/FixedMetric.lean#L18) | I 19.2 · `Forms.CentralPair.stationary_energy` `Forms.CentralPair.near_energy` |
| [GaussianColumns](../Theoretical/Foundations/Quantifiers/GaussianColumns.lean#L14) | Via I 11.1 · `gaussian_columns`<br>Via P046 · `rectangular_mul_limit`<br>P046 · `column_projection_tendsto` |
| [GaussianDensity](../Theoretical/Foundations/Quantifiers/GaussianDensity.lean#L13) | Via I 11.1 · `gaussian_projection` `gaussian_table`<br>I 11.1 · `Reaches.gaussian_of_complex` |
| [MidpointLoss](../Theoretical/Foundations/Quantifiers/MidpointLoss.lean#L17) | I 19.2 · `Forms.midpointLoss_eq`<br>P114 · `Forms.metricLoss_eq`<br>Via I 19.2 · `Forms.log_arithmetic_mean` `Forms.pairLoss_identity_lower` `Forms.midpointLoss_nonneg`<br>I 19.2 · `Forms.metricLoss_nonneg` |
| [NearEnergy](../Theoretical/Foundations/Quantifiers/NearEnergy.lean#L16) | I 19.1 · `Forms.nearAt_of_totalLoss`<br>I 19.2 · `Forms.CentralPair.energy_of_near_minimum` |
| [PointCostComparison](../Theoretical/Foundations/Quantifiers/PointCostComparison.lean#L14) | Via I 11.1 · `cost_le_of_transfer` `cost_complex_le`<br>I 11.1 · `order_of_window_budget` |
| [UniformWindows](../Theoretical/Foundations/Quantifiers/UniformWindows.lean#L16) | I 11.1 · `finite_below_soft` `uniform_escape` `cost_tendsto_top` `uniform_above_soft` |
| [CirclePair](../Theoretical/Foundations/Quartic/CirclePair.lean#L11) | Via I 16.1 · `RankCost.small_real`<br>I 16.1 · `RankCost.nonreal_pair`<br>Via P219 · `RankCost.four_points` |
| [DegreeFix](../Theoretical/Foundations/Quartic/DegreeFix.lean#L12) | I 16.1 · `RankCost.orbit_degree` `RankCost.test_irreducible` |
| [FixedGaussian](../Theoretical/Foundations/Quartic/FixedGaussian.lean#L12) | P150 · `RankCost.fix_imaginary`<br>Via P150 · `RankCost.fixed_entry` `RankCost.fixed_matrix`<br>P150 · `RankCost.full_quartic` |
| [Orbit](../Theoretical/Foundations/Quartic/Orbit.lean#L11) | Via I 16.1 · `RankCost.carry_root` `RankCost.orbit_roots` `RankCost.orbit_card` |
| [RealRoots](../Theoretical/Foundations/Quartic/RealRoots.lean#L13) | Via I 16.1 · `RankCost.test_degree` `RankCost.test_monic` `RankCost.same_trace` `RankCost.conj_pair`<br>I 16.1 · `RankCost.real_expanding`<br>Via I 16.1 · `RankCost.test_root` |
| [Conjugation](../Theoretical/Foundations/RankObstruction/Conjugation.lean#L12) | Via P150 · `Conjugates.extend_coefficients` `Conjugates.conjugate_sqrt13` |
| [Integral](../Theoretical/Foundations/RankObstruction/Integral.lean#L19) | Via I 9.1 · `gaussian_integer_norm` `positive_eigenvalue_product` `psd_trace_rank` `psd_trace_le_rank_norm`<br>Via II 28.2 · `positive_rank_of_ne_zero`<br>I 9.1 · `integral_product` `cleared_edge`<br>P050 · `Fits.exact_of_denominator`<br>Via P464 · `denominator_lower` |
| [MetricClip](../Theoretical/Foundations/RankObstruction/MetricClip.lean#L14) | P117 · `Forms.clip_interval` `Forms.clip_rank` `Forms.clip_norm`<br>Via P117 · `Forms.rank_three`<br>P117 · `Forms.form_approximation` |
| [MetricTriangle](../Theoretical/Foundations/RankObstruction/MetricTriangle.lean#L20) | Via P117 · `Forms.rank_symm`<br>Via I 19.2 · `Forms.Adjacent.reverse`<br>P101 · `Forms.energy_comm`<br>Via I 19.2 · `Forms.energy_pos`<br>Via I 19.3 · `Forms.energy_self`<br>P116 · `Forms.root_sum`<br>I 19.2 · `Forms.CentralPair.cross_bound` `Forms.CentralPair.common_forms` |
| [MetricWord](../Theoretical/Foundations/RankObstruction/MetricWord.lean#L14) | Via P117 · `Forms.similar_rank`<br>Via I 19.3 · `Forms.similar_word`<br>Via P118 · `Forms.similar_shift`<br>Via P117 · `Forms.invariant_change`<br>P117 · `Forms.metric_letter`<br>P118 · `Forms.metric_word` `Forms.metric_limit` `Forms.word_expansion` |
| [Quartic](../Theoretical/Foundations/RankObstruction/Quartic.lean#L17) | Via P150 · `RankCost.trace_change`<br>P219 · `RankCost.expanding_root`<br>P119 · `RankCost.factor_quartic` `RankCost.factor_real` `RankCost.real_shifts_unit` `RankCost.rank_of_unitary_quartic` |
| [RankCharge](../Theoretical/Foundations/RankObstruction/RankCharge.lean#L12) | P119 · `RankCost.conjugate_quadratic` `RankCost.two_expanding_ranks`<br>Via P119 · `RankCost.perturb_shift`<br>P119 · `RankCost.inverse_shift` `RankCost.rank_charge`<br>Via I 20.1 · `RankCost.weighted_charge` `RankCost.unweighted_charge`<br>Via I 24.4 · `RankCost.identity_attains` |
| [RankCost](../Theoretical/Foundations/RankObstruction/RankCost.lean#L16) | Via P115 · `RankCost.add`<br>Via P118 · `RankCost.neg`<br>Via P124 · `RankCost.sub`<br>Via P117 · `RankCost.triangle`<br>Via II 18.2 · `RankCost.sylvester`<br>Via P150 · `RankCost.coeff_rank`<br>P124 · `RankCost.power_shortening` `RankCost.power_sharp`<br>P123 · `RankCost.prefix_step` |
| [Word](../Theoretical/Foundations/RankObstruction/Word.lean#L13) | P118 · `RankCost.product_rank`<br>Via I 19.3 · `RankCost.product_norm` `RankCost.sum_rank`<br>Via P118 · `RankCost.outside_shift`<br>P118 · `RankCost.geometric_power` `RankCost.word_shift` |
| [WordPullback](../Theoretical/Foundations/RankObstruction/WordPullback.lean#L16) | I 19.3 · `Forms.word_pullback` `Forms.word_on_subspace` `Forms.exponential_budget` |
| [AxisBases](../Theoretical/Foundations/Reader/AxisBases.lean#L17) | Via III 15.1 · `Reader.axis_basis`<br>Via P128 · `Reader.chosen_bases` `Reader.Bases.support` `Reader.Bases.reverse` `Reader.Bases.gram` `Reader.Bases.cover` `Reader.Bases.ext` |
| [AxisColumns](../Theoretical/Foundations/Reader/AxisColumns.lean#L15) | Via III 15.1 · `Reader.AxisMap.flipped`<br>Via I 21.2 · `Reader.AxisMap.source_proj` `Reader.AxisMap.graph_factor` `Reader.AxisMap.cross` `Reader.AxisMap.graph_fixes`<br>I 21.2 · `Reader.AxisMap.graph_columns` `Reader.AxisMap.graph_zero` |
| [AxisLaws](../Theoretical/Foundations/Reader/AxisLaws.lean#L15) | P128 · `Reader.AxisMap.adjoint`<br>Via III 15.1 · `Reader.AxisMap.ranks`<br>Via P127 · `Reader.map_of_exchange` `Reader.AxisMap.swap` |
| [AxisTransport](../Theoretical/Foundations/Reader/AxisTransport.lean#L14) | Via P127 · `Reader.flip_mul`<br>Via P269 · `Reader.mul_flip` `Reader.flip_neg` `Reader.transport_event` `Reader.commute_event`<br>P269 · `Reader.swap_axes` |
| [CellEvent](../Theoretical/Foundations/Reader/CellEvent.lean#L15) | Via P138 · `Reader.Resolution.mul`<br>Via P139 · `Reader.Resolution.answer_right`<br>Via P137 · `Reader.Resolution.answer_left`<br>Via P128 · `Reader.Resolution.proj_total`<br>Via P137 · `Reader.Resolution.partition` `Reader.Resolution.event_left` `Reader.Resolution.event_right` `Reader.Resolution.event_proj`<br>Via P138 · `Reader.Resolution.exclusion`<br>Via P254 · `Reader.Resolution.selects` `Reader.Resolution.selects_right` |
| [CliqueRank](../Theoretical/Foundations/Reader/CliqueRank.lean#L20) | Via P149 · `Reader.Clique.left` `Reader.Clique.projection` `Reader.Clique.rank_total`<br>Via P250 · `Reader.Clique.full_iff`<br>Via III 15.1 · `Reader.from_edges` |
| [FieldQuestions](../Theoretical/Foundations/Reader/FieldQuestions.lean#L16) | Via I 21.2 · `Reader.field_sign` `Reader.field_shift`<br>Via P250 · `Reader.field_spectral`<br>Via P254 · `Reader.field_joint` `Reader.field_questions` |
| [LinkEvent](../Theoretical/Foundations/Reader/LinkEvent.lean#L14) | Via P127 · `Reader.Links.events_zero`<br>P127 · `Reader.Links.equal` `Reader.Links.sign_eq`<br>Via P254 · `Reader.link_of_equal` |
| [ReaderBlock](../Theoretical/Foundations/Reader/ReaderBlock.lean#L17) | Via P254 · `Reader.sum_answers`<br>Via I 21.2 · `Reader.active_full` `Reader.answer_at`<br>Via III 15.1 · `Reader.reader_clique`<br>Via I 21.2 · `Reader.reader_active` `Reader.reader_link` |
| [ReaderExact](../Theoretical/Foundations/Reader/ReaderExact.lean#L16) | Via P127 · `Reader.Resolution.answer_rev`<br>P127 · `Reader.Complete.exchange`<br>Via P127 · `Reader.Complete.map`<br>P127 · `Reader.Complete.outputs`<br>Via I 21.2 · `Reader.exact_read` |
| [ReaderSign](../Theoretical/Foundations/Reader/ReaderSign.lean#L15) | Via P254 · `Reader.link_of_sign`<br>P127 · `Reader.Complete.middle_B` `Reader.Complete.BH` `Reader.Complete.GD` `Reader.Complete.HG` `Reader.Complete.middle_A` |
| [SignRules](../Theoretical/Foundations/Reader/SignRules.lean#L14) | Via P252 · `Reader.Resolution.sign_star`<br>Via P138 · `Reader.Resolution.sign_left` `Reader.Resolution.sign_right` `Reader.Resolution.sign_square`<br>Via P139 · `Reader.Resolution.event_eq` `Reader.Resolution.answer_eq`<br>Via P138 · `Reader.Resolution.pair_sign` `Reader.Resolution.sign_comm` `Reader.odd_sign` `Reader.Resolution.first_third` `Reader.Resolution.second_third` `Reader.Resolution.third_first` `Reader.Resolution.third_second` |
| [BinaryDigits](../Theoretical/Foundations/RealInput/BinaryDigits.lean#L13) | Via I 12.1 · `RealInput.powers_two` `RealInput.binary_length` `RealInput.single_bit`<br>I 12.1 · `RealInput.binary_number` |
| [ClearingFractions](../Theoretical/Foundations/RealInput/ClearingFractions.lean#L13) | I 12.1 · `RealInput.ones_elementary` `RealInput.ones_eval` `RealInput.represents.add` `RealInput.represents.mul` `RealInput.represents_constant` `RealInput.parts_correct` |
| [ElementaryPrinter](../Theoretical/Foundations/RealInput/ElementaryPrinter.lean#L12) | I 12.1 · `RealInput.sumWord_prim` `RealInput.mulWord_prim` `RealInput.ones_prim` `RealInput.parts_ops` `RealInput.partsRow_prim` |
| [ElementaryTest](../Theoretical/Foundations/RealInput/ElementaryTest.lean#L13) | I 12.1 · `RealInput.parts_prior` `RealInput.parts_row_exact` `RealInput.parts_prim` `RealInput.cleared_equation` `RealInput.cleared_test` |
| [NumberedFields](../Theoretical/Foundations/RealInput/NumberedFields.lean#L13) | I 12.1 · `RealInput.rational_digits` |
| [ParseEvaluation](../Theoretical/Foundations/RealInput/ParseEvaluation.lean#L15) | I 12.1 · `RealInput.test_equivalence` `RealInput.ordinary_machine` `RealInput.effective_test` |
| [RationalDigits](../Theoretical/Foundations/RealInput/RationalDigits.lean#L13) | Via I 12.1 · `RealInput.gcd_succ` `RealInput.positive_digits`<br>I 12.1 · `RealInput.fraction_digits` |
| [TableBuilder](../Theoretical/Foundations/RealInput/TableBuilder.lean#L14) | I 12.1 · `RealInput.builder`<br>Via I 12.1 · `RealInput.prior`<br>I 12.1 · `RealInput.build_exact` `RealInput.primitive_translation` |
| [WordLiterals](../Theoretical/Foundations/RealInput/WordLiterals.lean#L13) | Via I 12.1 · `RealInput.unary_field` `RealInput.bit_field` `RealInput.append_word` `RealInput.append_const` `RealInput.at_left` `RealInput.at_right` `RealInput.pair_digits` `RealInput.tuple_digits`<br>I 12.1 · `RealInput.key_digits` |
| [AllRealSamples](../Theoretical/Foundations/RealSampling/AllRealSamples.lean#L15) | Via I 12.1 · `FiniteTest.minimal_regular` `FiniteTest.rational_samples` `FiniteTest.all_samples` |
| [LiftedPolynomial](../Theoretical/Foundations/RealSampling/LiftedPolynomial.lean#L16) | Via I 12.1 · `FiniteTest.polynomial_samples`<br>I 12.1 · `FiniteTest.lift_regular_root` |
| [MaximalSamples](../Theoretical/Foundations/RealSampling/MaximalSamples.lean#L15) | Via I 12.1 · `FiniteTest.sample_constants` `FiniteTest.maximal_samples` |
| [RootBrackets](../Theoretical/Foundations/RealSampling/RootBrackets.lean#L17) | Via I 12.1 · `FiniteTest.bracket_real_zero` `FiniteTest.algebraic_real_root` `FiniteTest.bracket_sample` |
| [SampleEvaluation](../Theoretical/Foundations/RealSampling/SampleEvaluation.lean#L15) | Via I 12.1 · `FiniteTest.sampled_assignment` `FiniteTest.Term.sample_value`<br>I 12.1 · `FiniteTest.algebraic_sample` `FiniteTest.realSampling` |
| [SampleExtension](../Theoretical/Foundations/RealSampling/SampleExtension.lean#L15) | Via I 12.1 · `FiniteTest.Approximates.pow` `FiniteTest.Approximates.polynomial` `FiniteTest.extend_samples` |
| [SampleInverses](../Theoretical/Foundations/RealSampling/SampleInverses.lean#L15) | Via I 12.1 · `FiniteTest.cleared_samples` `FiniteTest.maximal_samples_units` |
| [SampleLimits](../Theoretical/Foundations/RealSampling/SampleLimits.lean#L15) | Via I 12.1 · `FiniteTest.Approximates.constant` `FiniteTest.Approximates.one` `FiniteTest.Approximates.zero` `FiniteTest.Approximates.add` `FiniteTest.Approximates.mul` `FiniteTest.Approximates.neg` `FiniteTest.Approximates.invert` |
| [SampleRoots](../Theoretical/Foundations/RealSampling/SampleRoots.lean#L15) | Via I 12.1 · `FiniteTest.nearby_samples` `FiniteTest.sample_root_sequence` |
| [BusySimulation](../Theoretical/Foundations/RefineClock/BusySimulation.lean#L15) | Via I 30.2 · `Effective.Universal.compile_search` `Effective.Universal.simulates` `Effective.clock_le_bound`<br>I 30.2 · `Effective.Universal.rescale` |
| [ClockChange](../Theoretical/Foundations/RefineClock/ClockChange.lean#L12) | Via I 30.2 · `Effective.GrowthScale.after`<br>I 30.2 · `Effective.Universal.scales` |
| [TimedCompilation](../Theoretical/Foundations/RefineClock/TimedCompilation.lean#L15) | I 30.2 · `Effective.standard_universal`<br>Via I 30.2 · `Effective.Universal.test` `Effective.Universal.receipt` `Effective.Universal.stop_test` `Effective.stopped_iff` `Effective.clock_zero` |
| [IndexedPredicate](../Theoretical/Foundations/RefineCuts/IndexedPredicate.lean#L14) | I 27.1 · `Effective.checker_code` `Effective.sentence_code` `Effective.sentence_level` |
| [RationalAxisRead](../Theoretical/Foundations/RefineCuts/RationalAxisRead.lean#L13) | Via I 13.1 · `Effective.jump_from_lower` |
| [FiniteLiterals](../Theoretical/Foundations/RefineOffset/FiniteLiterals.lean#L12) | Via I 28.1 · `Effective.Computes.literal` `Effective.Computes.finite_choice` |
| [NumberedReaderEdges](../Theoretical/Foundations/RefineOffset/NumberedReaderEdges.lean#L16) | Via I 28.1 · `Effective.records_port` `Effective.joinsSites_iff`<br>I 28.1 · `Effective.numbered_reader_adj` |
| [ReaderCompiler](../Theoretical/Foundations/RefineOffset/ReaderCompiler.lean#L15) | Via I 28.1 · `Effective.Run.joins_sites`<br>I 28.1 · `Effective.Run.reader`<br>Via I 28.1 · `Effective.Run.reader_cap` |
| [ShiftArithmetic](../Theoretical/Foundations/RefineOffset/ShiftArithmetic.lean#L14) | Via I 29.2 · `Effective.floor_parts` `Effective.Run.integer_parts` |
| [SiteChecks](../Theoretical/Foundations/RefineOffset/SiteChecks.lean#L15) | Via I 28.1 · `Effective.Run.site_eq` `Effective.Run.port_eq` `Effective.Run.read_site` `Effective.Run.records_port` |
| [SiteReadback](../Theoretical/Foundations/RefineOffset/SiteReadback.lean#L14) | Via I 28.1 · `Effective.siteId_injective` `Effective.port_eq` `Effective.records_iff` `Effective.records_at` |
| [RowSizes](../Theoretical/Foundations/Retained/RowSizes.lean#L15) | Via I 29.1 · `Saturation.Arena.row_subset` `Saturation.Arena.row_size` `Saturation.Arena.two_sizes` `Saturation.Arena.window_cap` |
| [TrimCap](../Theoretical/Foundations/Retained/TrimCap.lean#L16) | Via P173 · `Saturation.Arena.trimmed_le`<br>P173 · `Saturation.Arena.trimmed_cap`<br>P181 · `Saturation.Arena.trimmed_limited`<br>Via I 27.1 · `Saturation.Arena.trimmed_strict` `Saturation.Arena.nonempty_of_approach` |
| [TrimCosts](../Theoretical/Foundations/Retained/TrimCosts.lean#L15) | Via I 29.1 · `Saturation.cost_restricted` `Saturation.cross_survivors` `Saturation.surviving_total` |
| [TrimLoss](../Theoretical/Foundations/Retained/TrimLoss.lean#L17) | P174 · `Saturation.permitted_diagonal`<br>Via I 29.1 · `Saturation.retained_loss` `Saturation.Arena.vertex_window` |
| [TrimRanks](../Theoretical/Foundations/Retained/TrimRanks.lean#L17) | Via I 27.1 · `Saturation.Arena.remove_anchor`<br>I 27.1 · `Saturation.Arena.trimmed_charge`<br>Via I 29.1 · `Saturation.Arena.trimmed_perfect` |
| [TrimRepair](../Theoretical/Foundations/Retained/TrimRepair.lean#L16) | Via I 29.1 · `Saturation.repair_kept` `Saturation.repaired_survivors` |
| [CompactPrinting](../Theoretical/Foundations/RetainedCode/CompactPrinting.lean#L15) | Via I 30.1 · `Effective.PrintedGames.survive` `Effective.PrintedGames.kept_graph` `Effective.PrintedGames.kept_label` `Effective.PrintedGames.listed_uniform` `Effective.PrintedGames.listed_label` |
| [CompletePrint](../Theoretical/Foundations/RetainedCode/CompletePrint.lean#L15) | I 27.1 · `Effective.Games.listed_numbering` |
| [KeptNames](../Theoretical/Foundations/RetainedCode/KeptNames.lean#L16) | Via I 27.1 · `Effective.Games.kept_iff`<br>Via I 30.1 · `Effective.Games.kept_count`<br>Via I 27.1 · `Effective.Games.compact_indices` |
| [LabelKept](../Theoretical/Foundations/RetainedCode/LabelKept.lean#L15) | Via I 27.1 · `Effective.Games.direct_edge`<br>I 27.1 · `Effective.Games.kept_numbering` |
| [OldNames](../Theoretical/Foundations/RetainedCode/OldNames.lean#L17) | Via I 30.1 · `Effective.PrintedGames.kept` `Effective.PrintedGames.width` `Effective.PrintedGames.before` `Effective.PrintedGames.restore` |
| [PrintedRows](../Theoretical/Foundations/RetainedCode/PrintedRows.lean#L16) | Via I 27.1 · `Effective.Games.kept_rows` |
| [RankedMask](../Theoretical/Foundations/RetainedCode/RankedMask.lean#L14) | Via I 30.1 · `Effective.Games.before_card`<br>Via I 27.1 · `Effective.Games.before_lt` `Effective.Games.before_injective` `Effective.Games.restore_before` |
| [RowsSurvive](../Theoretical/Foundations/RetainedCode/RowsSurvive.lean#L16) | Via I 27.1 · `Effective.Games.survive_iff`<br>Via I 30.1 · `Effective.separate.all_vertices` `Effective.separate.survives` |
| [SmallFallback](../Theoretical/Foundations/RetainedCode/SmallFallback.lean#L16) | Via I 27.1 · `Effective.Graph.fallback_cap` `Effective.Graph.fallback_partition` |
| [CapRead](../Theoretical/Foundations/Safe/CapRead.lean#L19) | Via I 12.1 · `Effective.Run.finite_value`<br>Via I 29.3 · `Effective.Run.finite_cap` |
| [RoundedDyadic](../Theoretical/Foundations/Safe/RoundedDyadic.lean#L14) | Via I 29.1 · `Effective.rounded_up_run` `Effective.standard_run` `Effective.standard_pos` `Effective.standard_limit` `Effective.standard_four` |
| [BranchNumbers](../Theoretical/Foundations/SafeZone/BranchNumbers.lean#L15) | Via I 29.2 · `Effective.UnitGraph.branch_size` `Effective.UnitGraph.zone_bounded` |
| [BranchRecognition](../Theoretical/Foundations/SafeZone/BranchRecognition.lean#L15) | Via I 29.2 · `Effective.UnitGraph.branch_check` |
| [ZoneRecognition](../Theoretical/Foundations/SafeZone/ZoneRecognition.lean#L13) | I 29.2 · `Effective.UnitGraph.zone_decision` |
| [AcceptedRows](../Theoretical/Foundations/Saturation/AcceptedRows.lean#L23) | Via I 27.1 · `Saturation.anchored_proj` `Saturation.test_zero` `Saturation.anchor_fits` `Saturation.strict_rows` |
| [DirectedCharge](../Theoretical/Foundations/Saturation/DirectedCharge.lean#L20) | Via P172 · `Saturation.flat_violations`<br>P172 · `Saturation.directed_charge` |
| [PartitionMass](../Theoretical/Foundations/Saturation/PartitionMass.lean#L19) | Via I 28.3 · `Saturation.Arena.total_weight`<br>Via P172 · `Saturation.Arena.weight_nonneg`<br>Via I 27.1 · `Saturation.Arena.floor_weight` `Saturation.Arena.average_le` |
| [QuestionEdges](../Theoretical/Foundations/Saturation/QuestionEdges.lean#L19) | Via I 27.1 · `Saturation.Arena.partition` `Saturation.Arena.row_edge` `Saturation.Arena.cross_edge` `Saturation.Arena.diagonal_edge`<br>Via I 30.1 · `Saturation.volume_pos`<br>Via I 29.1 · `Saturation.volume_card`<br>Via I 27.1 · `Saturation.Arena.answers_le` `Saturation.Arena.two_rows` |
| [QuestionRows](../Theoretical/Foundations/Saturation/QuestionRows.lean#L21) | Via I 27.1 · `Saturation.row_fits` `Saturation.Arena.row_radius` `Saturation.row_cap` `Saturation.table_count` `Saturation.full_count` `Saturation.anchored_count` `Saturation.full_score` |
| [QuestionScore](../Theoretical/Foundations/Saturation/QuestionScore.lean#L20) | Via I 27.1 · `Saturation.rank_cap` `Saturation.Arena.cap` `Saturation.Arena.soft_le` `Saturation.Arena.strict_le` |
| [StrategyCharge](../Theoretical/Foundations/Saturation/StrategyCharge.lean#L20) | Via P172 · `Saturation.reject_nonneg` `Saturation.joint_projection`<br>P172 · `Saturation.per_reject` |
| [StrictSaturation](../Theoretical/Foundations/Saturation/StrictSaturation.lean#L19) | Via I 27.1 · `Saturation.repaired_score`<br>I 27.1 · `Saturation.strict_deficit`<br>Via I 27.1 · `Saturation.Arena.strict_approach` |
| [CancelScale](../Theoretical/Foundations/Scales/CancelScale.lean#L14) | Via I 24.3 · `Factor.zero_high`<br>I 24.3 · `Factor.scale_cancel`<br>P296 · `Factor.scale_mod` |
| [ClearSquares](../Theoretical/Foundations/Scales/ClearSquares.lean#L14) | Via I 24.3 · `Factor.clear_three` `Factor.square_descent` |
| [ColumnPairs](../Theoretical/Foundations/Scales/ColumnPairs.lean#L14) | Via I 24.3 · `Factor.split_gram` `Factor.high_pad` `Factor.low_pad` `Factor.fields_pad` `Factor.column_gram` `Factor.column_cross` |
| [ScaleParity](../Theoretical/Foundations/Scales/ScaleParity.lean#L15) | I 24.3 · `Factor.gaussian_even` `Factor.rational_four` |
| [SevenSquares](../Theoretical/Foundations/Scales/SevenSquares.lean#L13) | Via P296 · `Factor.square_residue` `Factor.local_seven` `Factor.no_sixty_three` |
| [SmallScale](../Theoretical/Foundations/Scales/SmallScale.lean#L14) | Via P296 · `Factor.scale_column` `Factor.gaussian_modulus`<br>Via I 24.3 · `Factor.gaussian_one` `Factor.rational_two` `Factor.gaussian_of_rational` |
| [ThreeSquares](../Theoretical/Foundations/Scales/ThreeSquares.lean#L13) | Via I 24.3 · `Factor.three_local` `Factor.three_numerator`<br>I 24.3 · `Factor.no_three` |
| [ColumnKernels](../Theoretical/Foundations/ScoreRecovery/ColumnKernels.lean#L15) | I 21.1 · `Compiler.Row.kernel_image` |
| [MissingSum](../Theoretical/Foundations/ScoreRecovery/MissingSum.lean#L16) | Via I 21.1 · `Compiler.data_budget` `Compiler.positive_weight` |
| [PortMap](../Theoretical/Foundations/Similarity/PortMap.lean#L17) | Via P151 · `Reader.AxisMap.identity`<br>Via III 15.1 · `Reader.AxisMap.port_value` `Reader.AxisMap.port_field`<br>Via P129 · `Reader.AxisMap.corner_eq` |
| [SumSimilarity](../Theoretical/Foundations/Similarity/SumSimilarity.lean#L18) | Via P151 · `Reader.AxisMap.disjoint_left` `Reader.scaled_copy` `Reader.disjoint_copies`<br>P151 · `Reader.sum_similarity` |
| [TriangleCompression](../Theoretical/Foundations/Similarity/TriangleCompression.lean#L17) | Via P129 · `Reader.three_axes`<br>Via P151 · `Reader.triple_map` |
| [EdgeOrientation](../Theoretical/Foundations/SingleCharge/EdgeOrientation.lean#L15) | P054 · `Pricing.choose_orientation`<br>I 4.1 · `Pricing.same_fits`<br>Via I 3.1 · `Pricing.same_envelope`<br>I 4.1 · `Pricing.double_edges` |
| [CompressionMoment](../Theoretical/Foundations/SingleProjection/CompressionMoment.lean#L14) | Via I 14.1 · `OrderAudit.compression_positive` `OrderAudit.compression_trace` |
| [HalfError](../Theoretical/Foundations/SingleProjection/HalfError.lean#L13) | Via I 14.1 · `OrderAudit.supported_trace` `OrderAudit.supported_rounding` |
| [SpectralHalf](../Theoretical/Foundations/SingleProjection/SpectralHalf.lean#L14) | Via I 14.1 · `OrderAudit.half_error_scalar` `OrderAudit.half_projection` |
| [TraceChange](../Theoretical/Foundations/SingleProjection/TraceChange.lean#L13) | Via I 14.1 · `OrderAudit.trace_change` |
| [WeightCorners](../Theoretical/Foundations/SingleProjection/WeightCorners.lean#L13) | P085 · `OrderAudit.score_times_order`<br>P084 · `OrderAudit.concrete_radius` |
| [ProgramSpecialization](../Theoretical/Foundations/SourcePrograms/ProgramSpecialization.lean#L10) | I 5.1 · `Effective.specialize_blank`<br>I 27.1 · `Effective.specialize_level`<br>I 5.1 · `Effective.programHalts_enumerable`<br>I 27.1 · `Effective.haltingSentence_iff` |
| [NonrationalLine](../Theoretical/Foundations/SpectralExample/NonrationalLine.lean#L15) | Via I 10.1 · `SpectralExample.leading_root` `SpectralExample.leading_unique` `SpectralExample.line_direction` `SpectralExample.slope_irrational` |
| [PlaneRelations](../Theoretical/Foundations/SpectralExample/PlaneRelations.lean#L14) | Via I 10.1 · `SpectralExample.first_projection` `SpectralExample.second_hermitian` `SpectralExample.second_square` `SpectralExample.second_projection` `SpectralExample.compressed` |
| [CutProjection](../Theoretical/Foundations/SpectralPair/CutProjection.lean#L16) | I 17.1 · `Forms.cutoff_projection` |
| [UnaryGates](../Theoretical/Foundations/StackArithmetic/UnaryGates.lean#L11) | Via I 12.3 · `Bounded.Stack.initial_tally`<br>I 12.3 · `Bounded.Stack.division_tally` `Bounded.Stack.width_tally` `Bounded.Stack.shift_tally` `Bounded.Stack.bit_tally` |
| [StackDataSteps](../Theoretical/Foundations/StackLower/StackDataSteps.lean#L12) | Via I 12.3 · `Bounded.Stack.Layout.pass_step` `Bounded.Stack.Layout.push_step` `Bounded.Stack.Layout.pop_step` `Bounded.Stack.Layout.copy_step` |
| [StackGuardSteps](../Theoretical/Foundations/StackLower/StackGuardSteps.lean#L12) | Via I 12.3 · `Bounded.Stack.Layout.seq_step` `Bounded.Stack.Layout.branch_step` `Bounded.Stack.Layout.done_step` `Bounded.Stack.Layout.repeat_step` |
| [StackIteration](../Theoretical/Foundations/StackLower/StackIteration.lean#L14) | Via I 12.3 · `Bounded.Stack.Layout.after_one` `Bounded.Stack.Layout.after_add` `Bounded.Stack.Layout.after_two` |
| [StackOutput](../Theoretical/Foundations/StackLower/StackOutput.lean#L13) | I 12.3 · `Bounded.Stack.Runs.output`<br>P077 · `Bounded.Stack.Runs.in_time` |
| [StackRealization](../Theoretical/Foundations/StackLower/StackRealization.lean#L9) | I 12.3 · `Bounded.Stack.Can.binary_tm2` `Bounded.Stack.Can.tm2` |
| [StackSimulation](../Theoretical/Foundations/StackLower/StackSimulation.lean#L14) | I 12.3 · `Bounded.Stack.Runs.simulate`<br>Via I 12.3 · `Bounded.Stack.Runs.finish` |
| [StackTape](../Theoretical/Foundations/StackLower/StackTape.lean#L9) | Via I 12.3 · `Bounded.Stack.Command.input_eq` `Bounded.Stack.Command.output_eq` |
| [StorageLabels](../Theoretical/Foundations/StackLower/StorageLabels.lean#L12) | Via I 12.3 · `Bounded.Stack.Layout.label_val` `Bounded.Stack.Layout.label_empty` `Bounded.Stack.Layout.reg_val` `Bounded.Stack.Layout.read_cell` `Bounded.Stack.Layout.step_at` `Bounded.Stack.Layout.last_step` |
| [StorageUpdates](../Theoretical/Foundations/StackLower/StorageUpdates.lean#L12) | Via I 12.3 · `Bounded.Stack.Layout.cells_put`<br>I 12.3 · `Bounded.Stack.Layout.distinct_io` |
| [Amplification](../Theoretical/Foundations/Tables/Amplification.lean#L12) | Via III 15.1 · `amplify_mul`<br>Via III 13.1 · `amplify_star`<br>Via III 10.3 · `amplify_rank` `Fits.amplified`<br>Via P151 · `amplify_score`<br>I 8.1 · `Reaches.multiple`<br>P135 · `optimum_multiple` |
| [Compactness](../Theoretical/Foundations/Tables/Compactness.lean#L22) | Via II 12.1 · `IsProjection.norm_le_one`<br>Via P510 · `IsProjection.trace_eq_rank`<br>Via P006 · `traceScore_eq`<br>Via I 11.1 · `traceScore_continuous` `close_fixed_order_in`<br>Via I 8.3 · `close_fixed_order`<br>Via I 8.2 · `rational_closure`<br>Via I 11.2 · `fixed_order_limit`<br>Via II 23.1 · `escape_budget` |
| [DirectSum](../Theoretical/Foundations/Tables/DirectSum.lean#L13) | Via P045 · `diagonalPair_proj`<br>Via III 10.3 · `diagonalPair_rank`<br>P045 · `Fits.directSum`<br>Via III 10.3 · `Fits.le_peakRank`<br>P453 · `peakRank_attained`<br>P045 · `peakRank_superadditive`<br>I 8.1 · `optimum_eq_peakRank` |
| [Edge](../Theoretical/Foundations/Tables/Edge.lean#L13) | Via III 20.2 · `projection_one`<br>Via P149 · `projection_zero`<br>Via I 12.2 · `admits_one_matrix`<br>Via P230 · `rank_pair` `Fits.edge_rank`<br>P040 · `all_one`<br>Via P155 · `edgeless`<br>Via I 10.1 · `single_edge`<br>P517 · `grid_lock` |
| [Endpoints](../Theoretical/Foundations/Tables/Endpoints.lean#L12) | Via III 11.1 · `spectrum_nonempty`<br>Via III 18.3 · `spectrum_bdd` `Fits.le_envelope`<br>Via III 17.2 · `envelope_le`<br>Via P494 · `envelope_mono`<br>Via III 15.5 · `strict_le_complex`<br>Via III 12.3 · `soft_le_envelope`<br>Via P494 · `le_soft`<br>P021 · `strict_le_soft`<br>I 8.2 · `three_domains` `separation`<br>Via P391 · `witness_below_envelope`<br>Via I 11.1 · `below_soft`<br>I 11.1 · `above_soft`<br>Via I 8.3 · `soft_ge_iff`<br>Via III 18.2 · `strict_gt_iff`<br>Via I 11.3 · `recover_endpoints` `interior_gap` |
| [FamilyLimits](../Theoretical/Foundations/Tables/FamilyLimits.lean#L10) | Via P034 · `Family.cap_bdd`<br>Via I 6.1 · `Family.window_bdd`<br>Via P034 · `Family.le_allOrders`<br>Via I 6.1 · `Family.local_le` `Family.base_le_local` `Family.local_mono`<br>P034 · `Family.allOrders_mono`<br>Via I 6.1 · `Family.local_bdd` `Family.local_le_bounded` `Family.limit_le`<br>P034 · `Family.three_values`<br>Via I 6.2 · `Family.local_window`<br>Via I 6.1 · `Family.global_window`<br>Via I 6.2 · `Family.below_allOrders` `Family.below_bounded` |
| [Optimality](../Theoretical/Foundations/Tables/Optimality.lean#L13) | Via P297 · `Coeff.zero` `Coeff.one`<br>Via III 18.3 · `fits_zero`<br>Via III 11.1 · `Fits.widen`<br>Via III 10.3 · `Fits.extend`<br>Via P025 · `Fits.strictEdge`<br>Via III 10.3 · `totalRank_le`<br>Via III 18.3 · `score_nonneg`<br>I 8.1 · `score_le`<br>Via III 13.2 · `scores_nonempty` `scores_bdd`<br>Via III 18.2 · `Fits.le_optimum`<br>I 8.1 · `optimum_attained`<br>Via III 13.2 · `reaches_iff`<br>Via I 8.2 · `optimum_mono`<br>Via II 10.1 · `Reaches.relax`<br>Via III 13.2 · `Reaches.cost_le`<br>Via I 8.1 · `cost_le_iff`<br>Via II 10.2 · `cost_eq_top_iff`<br>P060 · `cost_anti` |
| [RankClosure](../Theoretical/Foundations/Tables/RankClosure.lean#L18) | Via P052 · `GridCost.limit_ranks`<br>P052 · `GridCost.stabilize_ranks` |
| [Repair](../Theoretical/Foundations/Tables/Repair.lean#L20) | Via P411 · `projection_onto`<br>Via I 10.1 · `intersection_budget`<br>I 10.1 · `repair` `penalty_max` |
| [Transport](../Theoretical/Foundations/Tables/Transport.lean#L16) | Via I 8.2 · `contractive`<br>Via P047 · `reindex_trace`<br>Via III 13.1 · `map_projection`<br>Via P047 · `transport_fits` `scaled_score` |
| [AnswerPadding](../Theoretical/Foundations/TaggedGames/AnswerPadding.lean#L17) | Via I 27.1 · `Effective.pad_on_range` `Effective.pad_off_range` `Effective.pad_clique` `Effective.pad_total` `Effective.pad_commute` `Effective.pad_loss` |
| [BranchMass](../Theoretical/Foundations/TaggedGames/BranchMass.lean#L17) | P177 · `Effective.branch_pos`<br>Via I 27.1 · `Effective.branch_average` |
| [CompressionInput](../Theoretical/Foundations/TaggedGames/CompressionInput.lean#L21) | I 27.1 · `Effective.MNYCompression.games` |
| [CompressionStages](../Theoretical/Foundations/TaggedGames/CompressionStages.lean#L17) | I 27.1 · `Effective.compressed_table` `Effective.MNYCompression.stages` |
| [PrefixMass](../Theoretical/Foundations/TaggedGames/PrefixMass.lean#L14) | I 27.1 · `Effective.prefix_count` `Effective.prefix_mass` `Effective.PrefixTest.tagged` |
| [SuperBranches](../Theoretical/Foundations/TaggedGames/SuperBranches.lean#L18) | P170 · `Effective.mixedPlay.block`<br>I 27.1 · `Effective.CodedStages.true_prefix` `Effective.CodedStages.false_prefix` |
| [TaggedCopies](../Theoretical/Foundations/TaggedGames/TaggedCopies.lean#L19) | Via I 27.1 · `Effective.amplified_one` `Effective.manyCopies_measurement` `Effective.manyCopies_commute`<br>Via P176 · `Effective.manyCopies_cost`<br>P176 · `Effective.manyCopies_loss`<br>Via I 27.1 · `Effective.lift_play` |
| [TaggedLoss](../Theoretical/Foundations/TaggedGames/TaggedLoss.lean#L24) | Via I 27.1 · `Effective.TaggedTest.cost`<br>I 27.1 · `Effective.TaggedTest.loss`<br>Via I 27.1 · `Effective.TaggedTest.play` |
| [TaggedMeasurement](../Theoretical/Foundations/TaggedGames/TaggedMeasurement.lean#L18) | Via I 27.1 · `Effective.TaggedTest.measurement`<br>I 27.1 · `Effective.TaggedTest.oracular` |
| [CenterFrame](../Theoretical/Foundations/TangentCoordinates/CenterFrame.lean#L13) | I 17.1 · `Forms.tangent_coordinates` |
| [MidpointFrame](../Theoretical/Foundations/TangentCoordinates/MidpointFrame.lean#L13) | I 17.1 · `Forms.midpoint_coordinates` `Forms.swap_tangent_sign` |
| [TransferOffset](../Theoretical/Foundations/TangentCoordinates/TransferOffset.lean#L13) | Via I 17.1 · `Forms.unitary_offset`<br>I 17.1 · `Forms.center_contraction` |
| [CommonAlphabet](../Theoretical/Foundations/TapeComposition/CommonAlphabet.lean#L13) | Via I 12.3 · `FiniteTape.finite_domains`<br>I 12.3 · `FiniteTape.collapse_certificate` |
| [InstructionGrowth](../Theoretical/Foundations/TapeComposition/InstructionGrowth.lean#L12) | Via I 12.3 · `FiniteTape.instruction_growth` `FiniteTape.one_transition` |
| [InterfaceWord](../Theoretical/Foundations/TapeComposition/InterfaceWord.lean#L13) | Via P077 · `FiniteTape.initial_word` `FiniteTape.final_word` `FiniteTape.first_inj` `FiniteTape.second_inj`<br>Via I 12.3 · `FiniteTape.start_port`<br>P077 · `FiniteTape.handoff`<br>Via I 12.3 · `FiniteTape.end_port` |
| [MachineGrowth](../Theoretical/Foundations/TapeComposition/MachineGrowth.lean#L13) | Via I 12.3 · `FiniteTape.stack_growth` `FiniteTape.final_length`<br>I 12.3 · `FiniteTape.output_length`<br>Via I 12.3 · `FiniteTape.monotone_cost` `FiniteTape.joint_time` |
| [OneMachine](../Theoretical/Foundations/TapeComposition/OneMachine.lean#L13) | Via I 12.3 · `FiniteTape.compose_binary` `FiniteTape.collapse` `FiniteTape.collapse_step`<br>I 12.3 · `FiniteTape.single_iff` |
| [PolynomialSplice](../Theoretical/Foundations/TapeComposition/PolynomialSplice.lean#L14) | I 12.3 · `FiniteTape.compose_timed`<br>Via I 12.3 · `FiniteTape.compose_machine` |
| [ProgramSplice](../Theoretical/Foundations/TapeComposition/ProgramSplice.lean#L13) | I 12.3 · `FiniteTape.splice_steps`<br>Via I 12.3 · `FiniteTape.finite_splice` |
| [RelocatedStacks](../Theoretical/Foundations/TapeComposition/RelocatedStacks.lean#L13) | Via P077 · `FiniteTape.Relocation.stacks_at` `FiniteTape.Relocation.stacks_empty` `FiniteTape.Relocation.stacks_update`<br>Via I 12.3 · `FiniteTape.Relocation.stacks_top` |
| [TapeExecution](../Theoretical/Foundations/TapeComposition/TapeExecution.lean#L14) | Via I 12.3 · `FiniteTape.Relocation.execution` |
| [TapeInstruction](../Theoretical/Foundations/TapeComposition/TapeInstruction.lean#L14) | Via I 12.3 · `FiniteTape.Relocation.instruction` |
| [CentralResolution](../Theoretical/Foundations/TracialGames/CentralResolution.lean#L18) | I 27.1 · `Effective.finite_spectral_resolution` |
| [TraceDensity](../Theoretical/Foundations/TracialGames/TraceDensity.lean#L16) | I 27.1 · `Effective.tracePairing_injective` `Effective.tracePairing_surjective` `Effective.FiniteTrace.density` |
| [TraceRestriction](../Theoretical/Foundations/TracialGames/TraceRestriction.lean#L17) | I 27.1 · `Effective.finitePlay.extract` `Effective.finitePlay.mixture` |
| [TraceSelection](../Theoretical/Foundations/TracialGames/TraceSelection.lean#L15) | I 27.1 · `Effective.FiniteTrace.choose_projection` |
| [TraceSupremum](../Theoretical/Foundations/TracialGames/TraceSupremum.lean#L40) | I 27.1 · `Effective.finitePlay_of_measurement` `Effective.finitePlay_of_table` `Effective.finitePlay.mono` `Effective.not_fullSync_iff` |
| [TracialBudget](../Theoretical/Foundations/TracialGames/TracialBudget.lean#L16) | I 27.1 · `Effective.rejection_mem` `Effective.rejection_trace` `Effective.rejection_restrict` `Effective.acceptance_add_rejection` `Effective.FiniteTrace.total` `Effective.finiteScore_iff` `Effective.fullSync_iff` |
| [HaltingStrategies](../Theoretical/Foundations/TwoPlayers/HaltingStrategies.lean#L16) | I 28.3 · `Effective.MIPHalting.vector_games` |
| [PlayerCodes](../Theoretical/Foundations/TwoPlayers/PlayerCodes.lean#L18) | Via P179 · `Effective.Games.joined_weight_at` `Effective.Games.joined_weight` `Effective.Games.joined_bad_at` `Effective.Games.joined_bad` |
| [PlayerLoss](../Theoretical/Foundations/TwoPlayers/PlayerLoss.lean#L18) | Via I 28.3 · `Effective.separate_joined`<br>P179 · `Effective.joined_vector_loss`<br>Via I 28.3 · `Effective.joined_measurement` `Effective.joined_consistent` `Effective.joined_exact` `Effective.joined_soundness` |
| [PlayerPrinting](../Theoretical/Foundations/TwoPlayers/PlayerPrinting.lean#L18) | Via P179 · `Effective.PrintedGames.joined_weight` `Effective.PrintedGames.joined_bad`<br>P179 · `Effective.PrintedGames.separate_players` |
| [SeparateInput](../Theoretical/Foundations/TwoPlayers/SeparateInput.lean#L21) | I 28.3 · `Effective.MIPHalting.games` |
| [StateNormalization](../Theoretical/Foundations/TwoPlayers/StateNormalization.lean#L13) | I 28.3 · `Effective.perfect_vector` `Effective.sound_vector` |
| [TensorProbabilities](../Theoretical/Foundations/TwoPlayers/TensorProbabilities.lean#L15) | I 28.3 · `Effective.tensorAction_eq` `Effective.selfConsistent.matrix` `Effective.tensor_energy` `Effective.tensor_total` `Effective.tensor_budget` `Effective.tensor_scale` `Effective.energy_scale_real` |
| [CentralAction](../Theoretical/Foundations/Unitary/CentralAction.lean#L16) | Via P112 · `VectorAction.central_shift`<br>P112 · `VectorAction.central_mean`<br>Via P112 · `VectorAction.passive`<br>P112 · `VectorAction.exceptional` |
| [CommutingAverages](../Theoretical/Foundations/Unitary/CommutingAverages.lean#L20) | Via I 18.2 · `VectorAction.split_now` `VectorAction.split_keep`<br>P112 · `VectorAction.split_energy` |
| [Exceptional](../Theoretical/Foundations/Unitary/Exceptional.lean#L18) | Via P112 · `VectorAction.overlap`<br>P112 · `VectorAction.zero_overlap` `VectorAction.split_bound` |
| [InvariantMean](../Theoretical/Foundations/Unitary/InvariantMean.lean#L16) | Via P112 · `VectorAction.generated` `VectorAction.mean_subgroup` `VectorAction.switch_mean`<br>Via I 18.2 · `VectorAction.preserves`<br>P112 · `VectorAction.averages_commute` |
| [OrthogonalMean](../Theoretical/Foundations/Unitary/OrthogonalMean.lean#L16) | Via I 18.2 · `VectorAction.fixed_inner_right`<br>Library · `VectorAction.fixed_inner_left`<br>Via I 18.2 · `VectorAction.Away.mean_away` `VectorAction.mean_inner`<br>Via P112 · `VectorAction.mean_energy`<br>Via I 18.2 · `VectorAction.energy_deficit`<br>Via P112 · `VectorAction.mean_expansion` |
| [VectorAverage](../Theoretical/Foundations/Unitary/VectorAverage.lean#L16) | Via P112 · `VectorAction.unit` `VectorAction.product` `VectorAction.restrict`<br>Via I 18.2 · `VectorAction.fixed_iff`<br>Via P112 · `VectorAction.fixed_inv`<br>Via I 18.2 · `VectorAction.Fixed.sub` `VectorAction.Away.sub`<br>Via P112 · `VectorAction.mean_apply` `VectorAction.mean_fixed`<br>Via I 18.2 · `VectorAction.Fixed.mean_eq` |
| [VectorSplit](../Theoretical/Foundations/Unitary/VectorSplit.lean#L17) | I 18.2 · `VectorAction.projection_bound` |
| [AlongAlgebra](../Theoretical/Foundations/VariableTrace/AlongAlgebra.lean#L13) | Via I 12.2 · `Along.ideal_star` `Along.quotient_out` `Along.quotient_onto` `Along.quotient_star` `Along.polynomial_image` `Along.polynomial_at` `Along.unitary_image` |
| [AlongColumns](../Theoretical/Foundations/VariableTrace/AlongColumns.lean#L14) | Via I 12.2 · `Along.axis_star` `Along.axis_multiply` `Along.axis_trace`<br>I 12.2 · `Along.axis_error`<br>Via I 12.2 · `Along.entry_at` `Along.entry_sub` `Along.entry_star` `Along.entry_multiply` `Along.entry_off` |
| [ChargeTest](../Theoretical/Foundations/WindowPrices/ChargeTest.lean#L15) | I 10.1 · `Pricing.sharp_edge` |
| [CommonDeficits](../Theoretical/Foundations/WindowPrices/CommonDeficits.lean#L15) | P059 · `Pricing.deficit_nonnegative` `Pricing.band_count`<br>I 10.1 · `Pricing.deficit_identity` `Pricing.common_bounds` |
| [EdgeCardinal](../Theoretical/Foundations/WindowPrices/EdgeCardinal.lean#L13) | Via I 10.2 · `Pricing.oriented_card` |
| [MarginCode](../Theoretical/Foundations/WindowSearch/MarginCode.lean#L13) | Via I 12.1 · `Effective.margin_test_run` |
| [ParameterBitLength](../Theoretical/Foundations/WindowSearch/ParameterBitLength.lean#L12) | I 30.1 · `Effective.parameter_length` |
| [SelectionCode](../Theoretical/Foundations/WindowSearch/SelectionCode.lean#L14) | I 12.1 · `Effective.Computes.partial_select` |

</details>

<details>
<summary>Volume II · 4,096 theorems</summary>

| Source | Declarations and uses |
| --- | --- |
| [ScaledResidual](../Theoretical/Inverse/ActualControls/ScaledResidual.lean#L13) | P274 · `Compiler.normalized_edge` |
| [SelectCopies](../Theoretical/Inverse/ActualControls/SelectCopies.lean#L13) | Via P275 · `Compiler.vanishes`<br>P275 · `Compiler.actual_representatives` |
| [ArcDelta](../Theoretical/Inverse/Advance/ArcDelta.lean#L14) | Via II 26.2 · `Clock.Curve.ratio_eq` `Clock.Curve.ratio_step` `Clock.Curve.fraction_interval` `Clock.Curve.fraction_mono` |
| [CapEstimate](../Theoretical/Inverse/Advance/CapEstimate.lean#L14) | Via II 26.2 · `Clock.Curve.cap_estimate` `Clock.Curve.excess_upper` |
| [LocalExcess](../Theoretical/Inverse/Advance/LocalExcess.lean#L15) | Via II 26.2 · `Clock.Curve.advance_pos` `Clock.Curve.advance_mono` `Clock.Curve.one_discrepancy` `Clock.Curve.uniform_discrepancy` |
| [OrbitBasics](../Theoretical/Inverse/Advance/OrbitBasics.lean#L14) | Via II 26.2 · `Clock.Curve.slow_pos`<br>Via P357 · `Clock.Curve.level_zero`<br>Via II 26.4 · `Clock.Curve.level_next`<br>Via II 26.2 · `Clock.Curve.level_mem`<br>Via II 26.4 · `Clock.Curve.level_closed`<br>Via II 26.2 · `Clock.Curve.order_mem` `Clock.Curve.order_closed` `Clock.Curve.order_read` `Clock.Curve.step_pos`<br>Via II 26.4 · `Clock.Curve.level_step`<br>Via P355 · `Clock.Curve.level_decreasing` `Clock.Curve.order_decreasing`<br>Via II 26.4 · `Clock.Curve.step_decreasing` |
| [PowerIncrements](../Theoretical/Inverse/Advance/PowerIncrements.lean#L14) | Via II 26.2 · `Clock.Curve.cap_between` `Clock.Curve.tangent_increment` `Clock.Curve.small_gain` |
| [PriceShape](../Theoretical/Inverse/Advance/PriceShape.lean#L14) | Via II 26.2 · `Clock.Curve.factor_power`<br>Via P355 · `Clock.Curve.factor_mono`<br>Via II 26.2 · `Clock.Curve.factor_bounds` `Clock.Curve.factor_cancel` `Clock.Curve.power_step_tangent` `Clock.Curve.power_lower_tangent` |
| [SmallStep](../Theoretical/Inverse/Advance/SmallStep.lean#L14) | Via II 26.2 · `Clock.Curve.fractional_drop` `Clock.Curve.arc_drop` `Clock.Curve.drop_bounds` |
| [StepBounds](../Theoretical/Inverse/Advance/StepBounds.lean#L13) | Via II 26.2 · `Clock.Curve.step_shrink` `Clock.Curve.step_ratio` `Clock.Curve.step_ratio_cost` `Clock.Curve.factor_step` |
| [StepRatio](../Theoretical/Inverse/Advance/StepRatio.lean#L13) | Via II 26.2 · `Clock.Curve.step_loss`<br>Via P355 · `Clock.Curve.first_payment` |
| [Brackets](../Theoretical/Inverse/AlgebraicInput/Brackets.lean#L12) | Via II 4.2 · `Isolator.linear_identity` `Isolator.linear_interior` `Isolator.bracket_interior` `Isolator.zero_iff` `Isolator.represented_algebraic` |
| [ListRecovery](../Theoretical/Inverse/AlgebraicInput/ListRecovery.lean#L15) | Via II 4.2 · `Isolator.eval_dense` `Isolator.row_value` `Isolator.row_charge`<br>II 4.2 · `Isolator.row_price`<br>Via II 4.2 · `Isolator.row_infimum` |
| [OrientationSearch](../Theoretical/Inverse/AlgebraicInput/OrientationSearch.lean#L13) | Via II 4.2 · `Isolator.oriented_divisor` `Isolator.cut_points`<br>II 4.2 · `Isolator.certificate_exists` |
| [RationalEvaluation](../Theoretical/Inverse/AlgebraicInput/RationalEvaluation.lean#L12) | Via II 4.2 · `Isolator.eval_at`<br>Via P462 · `Isolator.aeval_poly` `Isolator.cast_at` `Isolator.coefs_cover`<br>Via II 4.2 · `Isolator.degree_le` `Isolator.scale_pos` `Isolator.scaled_bound` `Isolator.interval_eval` `Isolator.eval_substitute` `Isolator.aeval_substitute` `Isolator.degree_substitute` |
| [RealRootSearch](../Theoretical/Inverse/AlgebraicInput/RealRootSearch.lean#L15) | II 4.2 · `Isolator.search_terminates`<br>Via II 9.1 · `Isolator.search_zero`<br>Via II 4.2 · `Isolator.search_certified`<br>II 4.2 · `Isolator.search_spec` |
| [ShiftIsolation](../Theoretical/Inverse/AlgebraicInput/ShiftIsolation.lean#L13) | Via II 4.2 · `Isolator.test_root` `Isolator.negative_left` `Isolator.positive_right`<br>II 4.2 · `Isolator.test_isolates` |
| [SubstitutionProof](../Theoretical/Inverse/AlgebraicInput/SubstitutionProof.lean#L12) | Via II 4.2 · `Isolator.candidate_surjective`<br>II 4.2 · `Isolator.divide_iff` `Isolator.accepts_iff`<br>Via II 4.2 · `Isolator.shifted_root` `Isolator.shifted_unique` `Isolator.divisor_unique` |
| [DenomGrowth](../Theoretical/Inverse/AlgebraicPrice/DenomGrowth.lean#L14) | Via P388 · `Discount.cubic_room`<br>P388 · `Discount.Weights.dominates`<br>Via II 31.3 · `Discount.Weights.limit_lt` |
| [LiouvilleProof](../Theoretical/Inverse/AlgebraicPrice/LiouvilleProof.lean#L17) | II 31.3 · `Discount.Tracks.liouville` |
| [PartialFraction](../Theoretical/Inverse/AlgebraicPrice/PartialFraction.lean#L17) | Via II 31.3 · `Discount.Weights.common_next` `Discount.Weights.common_pos` `Discount.Weights.combined_gt`<br>Via P388 · `Discount.scaled_term`<br>Via II 31.3 · `Discount.scaled_prefix` |
| [PartialProduct](../Theoretical/Inverse/AlgebraicPrice/PartialProduct.lean#L15) | P388 · `Discount.Weights.common_le` `Discount.Weights.combined_le` |
| [TotalDenominator](../Theoretical/Inverse/AlgebraicPrice/TotalDenominator.lean#L14) | Via II 31.3 · `Discount.translated_prefix` |
| [InvariantSum](../Theoretical/Inverse/AllOrders/InvariantSum.lean#L13) | Via II 24.3 · `Phase.translation_sum` `Phase.full_by_translation` |
| [ResidueBound](../Theoretical/Inverse/AllOrders/ResidueBound.lean#L13) | II 24.3 · `Phase.bounded_conductor` |
| [ResidueGrowth](../Theoretical/Inverse/AllOrders/ResidueGrowth.lean#L14) | Via II 24.3 · `Phase.reached_growth` `Phase.reached_all` |
| [ResidueReach](../Theoretical/Inverse/AllOrders/ResidueReach.lean#L15) | Via II 24.3 · `Phase.reached_iff` `Phase.reached_zero` `Phase.reached_mono` `Phase.reached_next` |
| [WitnessSum](../Theoretical/Inverse/AllOrders/WitnessSum.lean#L16) | Via II 24.3 · `Phase.zero_order` `Phase.orders_add` |
| [AllocatePair](../Theoretical/Inverse/Allocation/AllocatePair.lean#L14) | Via II 22.1 · `Minimum.allocate` |
| [FillPartition](../Theoretical/Inverse/Allocation/FillPartition.lean#L15) | Via II 22.1 · `Minimum.allocate_range` `Minimum.subspace_bound` |
| [FillProjection](../Theoretical/Inverse/Allocation/FillProjection.lean#L15) | Via II 22.1 · `Minimum.split_piece` |
| [IsometricPair](../Theoretical/Inverse/Allocation/IsometricPair.lean#L16) | Via P335 · `Minimum.equivalent_ranges` |
| [MapRanges](../Theoretical/Inverse/Allocation/MapRanges.lean#L14) | Via II 22.1 · `Minimum.fill_fibers` |
| [SplitWitness](../Theoretical/Inverse/Allocation/SplitWitness.lean#L15) | II 22.1 · `Minimum.matched_slots` |
| [SupplyFlow](../Theoretical/Inverse/Allocation/SupplyFlow.lean#L14) | Via II 22.1 · `Minimum.remove_one` `Minimum.capacity_step` |
| [TransportPair](../Theoretical/Inverse/Allocation/TransportPair.lean#L14) | Via P335 · `Minimum.null_cross` `Minimum.unitary_pair` |
| [MatrixAction](../Theoretical/Inverse/Amplification/MatrixAction.lean#L15) | Via II 20.2 · `Tracial.FiniteFactor.length_sum` `Tracial.FiniteFactor.product_entry` `Tracial.FiniteFactor.matrix_bounded` |
| [MatrixCenter](../Theoretical/Inverse/Amplification/MatrixCenter.lean#L14) | Via II 20.2 · `Tracial.star_matrix_scalar` `Tracial.FiniteFactor.matrix_scalarStar` `Tracial.FiniteFactor.matrix_center` `Tracial.FiniteFactor.matrix_traces` |
| [MatrixEnergy](../Theoretical/Inverse/Amplification/MatrixEnergy.lean#L15) | Via II 20.2 · `Tracial.FiniteFactor.matrix_energy` `Tracial.FiniteFactor.matrix_nonneg` `Tracial.FiniteFactor.matrix_entry` `Tracial.FiniteFactor.matrix_faithful` |
| [MatrixEntries](../Theoretical/Inverse/Amplification/MatrixEntries.lean#L15) | Via II 20.2 · `Tracial.FiniteFactor.single_energy` `Tracial.FiniteFactor.matrix_entry_ball` `Tracial.FiniteFactor.matrix_entry_cauchy` |
| [MatrixFactor](../Theoretical/Inverse/Amplification/MatrixFactor.lean#L17) | II 20.2 · `Tracial.FiniteFactor.amplify` |
| [MatrixLimits](../Theoretical/Inverse/Amplification/MatrixLimits.lean#L15) | Via II 20.2 · `Tracial.FiniteFactor.limit_sum` `Tracial.FiniteFactor.matrix_limit` `Tracial.FiniteFactor.matrix_limit_ball` `Tracial.FiniteFactor.matrix_complete` |
| [MatrixReadings](../Theoretical/Inverse/Amplification/MatrixReadings.lean#L13) | II 20.2 · `Tracial.matrixTrace_re`<br>Via II 20.2 · `Tracial.matrixTrace_scalar` `Tracial.FiniteFactor.sum_trace` `Tracial.FiniteFactor.matrix_add` `Tracial.FiniteFactor.matrix_linear` `Tracial.FiniteFactor.matrix_star` `Tracial.FiniteFactor.matrix_cyclic` `Tracial.FiniteFactor.matrix_normalized` |
| [BlockBounds](../Theoretical/Inverse/AmplifiedCorners/BlockBounds.lean#L13) | Via II 32.2 · `Tracial.Blocks.atSize_bounded`<br>II 32.2 · `Tracial.Blocks.lift_blocks` |
| [BlockCoordinates](../Theoretical/Inverse/AmplifiedCorners/BlockCoordinates.lean#L13) | Via II 32.2 · `Tracial.Blocks.entry` `Tracial.Blocks.atSize_entry` `Tracial.Blocks.atSize_star` `Tracial.Blocks.atSize_trace` |
| [BlockSelector](../Theoretical/Inverse/AmplifiedCorners/BlockSelector.lean#L13) | Via II 32.2 · `Tracial.Blocks.slot_entry` `Tracial.Blocks.slot_isometry` `Tracial.Blocks.slot_norm` `Tracial.Blocks.block_expansion` |
| [AscendingBranch](../Theoretical/Inverse/Ancestors/AscendingBranch.lean#L14) | Via II 26.3 · `Clock.Curve.upper_branch` `Clock.Curve.lower_branch` |
| [DyadicMeet](../Theoretical/Inverse/Ancestors/DyadicMeet.lean#L14) | Via II 26.3 · `Clock.Curve.same_ancestor`<br>II 26.3 · `Clock.Curve.meet_depth`<br>Via II 26.3 · `Clock.Curve.next_parent` `Clock.Curve.binary_meet` |
| [SpectralBranches](../Theoretical/Inverse/Ancestors/SpectralBranches.lean#L15) | II 26.3 · `Clock.Curve.branches` |
| [TwoAncestors](../Theoretical/Inverse/Ancestors/TwoAncestors.lean#L14) | Via II 26.3 · `Clock.Curve.upper_prop` `Clock.Curve.lower_prop`<br>Via II 26.2 · `Clock.Curve.fast_iterate` |
| [ContestAnswers](../Theoretical/Inverse/ArenaTransfer/ContestAnswers.lean#L15) | Via P368 · `Controller.owner_membership`<br>P368 · `Controller.ContestData.owner_test` |
| [ContestEffective](../Theoretical/Inverse/ArenaTransfer/ContestEffective.lean#L13) | II 31.1 · `Controller.contestData` |
| [ContestIndices](../Theoretical/Inverse/ArenaTransfer/ContestIndices.lean#L13) | Via II 31.1 · `Controller.expanded_owner` `Controller.listed_cross` |
| [ContestPerfect](../Theoretical/Inverse/ArenaTransfer/ContestPerfect.lean#L17) | Via II 28.1 · `Controller.perfect_row_entries`<br>II 28.1 · `Controller.expanded_perfect` |
| [ContestRun](../Theoretical/Inverse/ArenaTransfer/ContestRun.lean#L16) | Via II 31.1 · `Controller.owner_run` `Controller.cross_run` |
| [ContestSound](../Theoretical/Inverse/ArenaTransfer/ContestSound.lean#L15) | II 28.1 · `Controller.expanded_sound` |
| [ContestVerdict](../Theoretical/Inverse/ArenaTransfer/ContestVerdict.lean#L14) | II 28.1 · `Controller.contest_decides` |
| [CornerBasis](../Theoretical/Inverse/ArenaTransfer/CornerBasis.lean#L18) | Via II 28.2 · `Controller.partial_entry_orthogonal` `Controller.partial_entry_row` `Controller.corner_joint_trace` |
| [CornerLoss](../Theoretical/Inverse/ArenaTransfer/CornerLoss.lean#L17) | II 28.2 · `Controller.partial_corner_bound` |
| [CornerPartial](../Theoretical/Inverse/ArenaTransfer/CornerPartial.lean#L16) | Via II 28.2 · `Controller.support_rows` `Controller.support_ranks` `Controller.support_traces` |
| [CrossSums](../Theoretical/Inverse/ArenaTransfer/CrossSums.lean#L13) | Via II 28.1 · `Controller.cross_sum` |
| [GroupLabels](../Theoretical/Inverse/ArenaTransfer/GroupLabels.lean#L14) | P365 · `Controller.entry_index`<br>Via II 28.1 · `Controller.source_entry` `Controller.response_entry` `Controller.entry_decode` `Controller.inside_question` `Controller.cross_test` `Controller.cross_rejection` |
| [GroupedSums](../Theoretical/Inverse/ArenaTransfer/GroupedSums.lean#L13) | Via II 28.1 · `Controller.question_sum` `Controller.query_sums` |
| [HaltingContests](../Theoretical/Inverse/ArenaTransfer/HaltingContests.lean#L15) | II 31.3 · `Controller.halting_contests` |
| [ComplexOne](../Theoretical/Inverse/AverageOrders/ComplexOne.lean#L15) | Via P370 · `Factor.repeat_unitary`<br>P370 · `Factor.complex_average` |
| [RealDoubling](../Theoretical/Inverse/AverageOrders/RealDoubling.lean#L18) | Via P291 · `Factor.two_real_entry` `Factor.two_real_field` `Factor.two_real_repeat` `Factor.two_real_unitary`<br>P291 · `Factor.real_average` |
| [ScalarMean](../Theoretical/Inverse/AverageOrders/ScalarMean.lean#L15) | Via P296 · `Factor.eight_norm` `Factor.skew_gram` `Factor.scalar_deviation` |
| [ScalarOrders](../Theoretical/Inverse/AverageOrders/ScalarOrders.lean#L15) | Via P296 · `Factor.repeat_scalar`<br>P296 · `Factor.scalar_obstruction`<br>Via P296 · `Factor.no_pair_63`<br>P296 · `Factor.scalar_minimum` |
| [SkewColumns](../Theoretical/Inverse/AverageOrders/SkewColumns.lean#L14) | Via P296 · `Factor.skew_re` `Factor.skew_real_zero`<br>P296 · `Factor.skew_one` `Factor.skew_two` `Factor.skew_four` |
| [BalancedValue](../Theoretical/Inverse/Averages/BalancedValue.lean#L14) | Via II 14.2 · `Short.compact_pure` `Short.compact_value` `Short.balanced_value` |
| [Changes](../Theoretical/Inverse/Averages/Changes.lean#L14) | Via II 14.2 · `Short.changes_constant` `Short.constant_run`<br>Via P263 · `Short.changes_append` `Short.changes_take_drop`<br>Via II 14.2 · `Short.repeated_changes` `Short.repeat_cuts` `Short.padded_cuts`<br>P263 · `Short.compact_count`<br>Via II 14.2 · `Short.balanced_count` |
| [GateEval](../Theoretical/Inverse/Averages/GateEval.lean#L15) | Via I 21.1 · `Short.atom_neg`<br>Via P093 · `Short.atom_one`<br>Via P264 · `Short.atom_bound`<br>Via P163 · `Short.contract_midpoint` `Short.tree_bound`<br>Via I 21.1 · `Short.record_value`<br>Via P162 · `Short.root_value`<br>P162 · `Short.mean_value`<br>Via I 21.1 · `Short.rename_atom`<br>Via I 20.1 · `Short.rename_pair` `Short.rename_gate`<br>Via P264 · `Short.rename_rows`<br>Via II 22.1 · `Short.joined_feasible` |
| [MeanBuild](../Theoretical/Inverse/Averages/MeanBuild.lean#L13) | P163 · `Short.realize_midpoint` `Short.tree_exact` |
| [MeanEstimate](../Theoretical/Inverse/Averages/MeanEstimate.lean#L14) | Via P163 · `Short.count_small_factor` `Short.count_half` `Short.count_expand` `Short.half_sub` `Short.count_branch`<br>P163 · `Short.tree_charge` |
| [MeanWire](../Theoretical/Inverse/Averages/MeanWire.lean#L14) | Via P163 · `Short.pure_read` `Short.pure_charge` `Short.left_value` `Short.right_value` `Short.branch_read` `Short.branch_charge` `Short.branch_decompose`<br>Via II 14.2 · `Short.tree_size` |
| [RunTotal](../Theoretical/Inverse/Averages/RunTotal.lean#L16) | Via P162 · `Short.blank_zero` `Short.sumPairs_append` `Short.sumPairs_replicate` `Short.repeat_total`<br>P162 · `Short.padded_total`<br>Via II 14.2 · `Short.padded_length` |
| [TwoPhases](../Theoretical/Inverse/Averages/TwoPhases.lean#L15) | Via II 14.2 · `Program.circle_pair`<br>II 14.2 · `Program.two_phases` |
| [AxisFrame](../Theoretical/Inverse/Axes/AxisFrame.lean#L17) | Via II 15.2 · `Compiler.standard_orthogonal`<br>Via I 12.2 · `Compiler.Orthogonal.iso`<br>Via P144 · `Compiler.plane_proj`<br>Via II 15.2 · `Compiler.plane_rank`<br>Via I 12.2 · `Compiler.Orthogonal.clique` `Compiler.Orthogonal.space_rank` `Compiler.Orthogonal.full` `Compiler.Orthogonal.cover`<br>Via P297 · `Compiler.Orthogonal.move`<br>P129 · `Compiler.private_frame` |
| [AxisScale](../Theoretical/Inverse/Axes/AxisScale.lean#L14) | Via P144 · `Compiler.factor_pos` `Compiler.factor_le_one`<br>Via P131 · `Compiler.normalize_iso` `Compiler.normalize_product` `Compiler.unitary_sum` `Compiler.normalized_stack` |
| [AxisStack](../Theoretical/Inverse/Axes/AxisStack.lean#L14) | Via P131 · `Compiler.Orthogonal.coord_stack`<br>Via P146 · `Compiler.stack_coord`<br>Via P131 · `Compiler.stack_product`<br>Via P270 · `Compiler.coord_product`<br>Via P269 · `Compiler.Orthogonal.axis_unitary` |
| [AxisTest](../Theoretical/Inverse/Axes/AxisTest.lean#L15) | Via P269 · `Compiler.inject_left`<br>Via P272 · `Compiler.coords_zero`<br>Via P269 · `Compiler.coords_signed`<br>P269 · `Compiler.coords_forward` `Compiler.coords_back`<br>Via P272 · `Compiler.on_plane` |
| [LayoutOrder](../Theoretical/Inverse/Axes/LayoutOrder.lean#L14) | P126 · `Compiler.first_block`<br>Via P272 · `Compiler.combining` `Compiler.combine_map`<br>P126 · `Compiler.chosen_output`<br>Via II 15.2 · `Compiler.combine_other` |
| [LayoutSlot](../Theoretical/Inverse/Axes/LayoutSlot.lean#L14) | Via P136 · `Compiler.rest_avoids` `Compiler.rest_first` `Compiler.place_injective` `Compiler.place_bijective`<br>Via P273 · `Compiler.extra_card` |
| [Representatives](../Theoretical/Inverse/Axes/Representatives.lean#L16) | P228 · `Compiler.largest_copy`<br>P133 · `Compiler.copy_fits`<br>P228 · `Compiler.representative_fits`<br>P133 · `Compiler.representatives`<br>II 17.3 · `Compiler.weighted_optimum` |
| [Retained](../Theoretical/Inverse/Axes/Retained.lean#L17) | Via P274 · `Compiler.retain` `Compiler.compress_projection` `Compiler.two_isometries`<br>Via P132 · `Compiler.final_vertex` |
| [Coordinates](../Theoretical/Inverse/Balance/Coordinates.lean#L15) | Via P142 · `Compiler.coordinates_of_frame` |
| [EqualAxes](../Theoretical/Inverse/Balance/EqualAxes.lean#L18) | Via P142 · `Compiler.double_charge`<br>P142 · `Compiler.balanced_axes` |
| [FillAxes](../Theoretical/Inverse/Balance/FillAxes.lean#L15) | Via P142 · `Compiler.fill_axes` `Compiler.trim_axes` |
| [SplitSpace](../Theoretical/Inverse/Balance/SplitSpace.lean#L14) | Library · `Compiler.allocate_ranks` |
| [Trim](../Theoretical/Inverse/Balance/Trim.lean#L17) | Via II 21.1 · `Compiler.take_rank`<br>Via P149 · `Compiler.remove_rank` `Compiler.reverse_zero` `Compiler.combine_rank` |
| [AllProducts](../Theoretical/Inverse/BinaryContexts/AllProducts.lean#L15) | Via P250 · `Binary.product_projection` `Binary.product_entries` `Binary.product_absorb`<br>Via II 12.1 · `Binary.product_fixed` |
| [ContextRank](../Theoretical/Inverse/BinaryContexts/ContextRank.lean#L15) | Via P249 · `Binary.context_clique`<br>P249 · `Binary.context_rank`<br>Via P249 · `Binary.context_total`<br>P249 · `Binary.context_cap`<br>II 12.1 · `Binary.context_optimum` |
| [ExactRows](../Theoretical/Inverse/BinaryContexts/ExactRows.lean#L15) | Via P250 · `Binary.context_orthogonal`<br>P250 · `Binary.context_full` |
| [JointCover](../Theoretical/Inverse/BinaryContexts/JointCover.lean#L13) | Via P250 · `Binary.sum_products` `Binary.accepted_sum` |
| [RecordedSigns](../Theoretical/Inverse/BinaryContexts/RecordedSigns.lean#L14) | Via II 12.1 · `Binary.margin_square` `Binary.observable_properties` `Binary.recorded_spectral` `Binary.choose_signs` |
| [SharedMargins](../Theoretical/Inverse/BinaryContexts/SharedMargins.lean#L14) | P250 · `Binary.same_margin` `Binary.observable_formula`<br>Via II 12.1 · `Binary.same_sign` `Binary.row_commutes` |
| [SplitEvents](../Theoretical/Inverse/BinaryContexts/SplitEvents.lean#L15) | Via P250 · `Binary.margin_total`<br>Via II 12.1 · `Binary.margin_star` `Binary.margin_entries` `Binary.margin_on_answer`<br>Via P250 · `Binary.margin_cross` |
| [DepthCharge](../Theoretical/Inverse/BinaryCost/DepthCharge.lean#L14) | II 14.2 · `Short.depth_bits` `Short.gate_bits` |
| [DivideBits](../Theoretical/Inverse/BinaryCost/DivideBits.lean#L13) | II 14.2 · `Short.denominator_bits`<br>Via II 14.2 · `Short.denominator_bound` `Short.multiplicity_bound` |
| [EntryMatrix](../Theoretical/Inverse/BlockRanks/EntryMatrix.lean#L15) | Via II 20.4 · `RankRing.entry_matrix` `RankRing.rebuild` |
| [EntryRank](../Theoretical/Inverse/BlockRanks/EntryRank.lean#L13) | Via II 20.4 · `RankRing.entry_rank` |
| [FiniteRows](../Theoretical/Inverse/BlockRanks/FiniteRows.lean#L15) | Via P310 · `RankRing.rows_add`<br>Via II 20.4 · `RankRing.rows_sum` `RankRing.rows_diff` |
| [FlatProduct](../Theoretical/Inverse/BlockRanks/FlatProduct.lean#L13) | Via II 20.4 · `RankRing.flat_mul` `RankRing.flat_sub` `RankRing.flat_star` `RankRing.flat_one` |
| [FlatRepeat](../Theoretical/Inverse/BlockRanks/FlatRepeat.lean#L14) | Via II 20.5 · `RankRing.copies_reindex` `RankRing.copies_rank`<br>Via II 20.4 · `RankRing.flat_copies_rank` |
| [BlockCost](../Theoretical/Inverse/Calibration/BlockCost.lean#L22) | Via P144 · `Compiler.signed_compression`<br>P144 · `Compiler.signed_comparison`<br>P283 · `Compiler.Accurate.signed`<br>Via P130 · `Compiler.Accurate.forward` |
| [ChangeMap](../Theoretical/Inverse/Calibration/ChangeMap.lean#L22) | Via P325 · `Free.Layout.Near.replace` `Free.Layout.Near.next` |
| [ColumnPath](../Theoretical/Inverse/Calibration/ColumnPath.lean#L21) | Via II 21.1 · `Free.Tree.recover` `Free.Tree.contains`<br>Via P325 · `Free.Tree.full_rank` |
| [ColumnRank](../Theoretical/Inverse/Calibration/ColumnRank.lean#L21) | Via II 21.2 · `Free.Tree.card_ne` `Free.Tree.fixes` `Free.Tree.proj` `Free.Tree.amount` `Free.Tree.hit` |
| [Compression](../Theoretical/Inverse/Calibration/Compression.lean#L20) | P143 · `Compiler.adj_bound`<br>P280 · `Compiler.Related.compressed`<br>Via P280 · `Compiler.Related.restrict_middle`<br>P280 · `Compiler.Related.axes_unitary` |
| [CopyWalk](../Theoretical/Inverse/Calibration/CopyWalk.lean#L19) | II 21.1 · `Free.four_paths` |
| [CrossPort](../Theoretical/Inverse/Calibration/CrossPort.lean#L21) | Via II 21.2 · `Free.Between.swap_port` `Free.Between.port_row` `Free.Between.vanish` |
| [EdgeCost](../Theoretical/Inverse/Calibration/EdgeCost.lean#L22) | Via P144 · `Compiler.edge_on_column`<br>P144 · `Compiler.edge_on_planes`<br>Via P283 · `Compiler.Accurate.ban`<br>P283 · `Compiler.Accurate.excluded` |
| [FinalResidual](../Theoretical/Inverse/Calibration/FinalResidual.lean#L22) | Via P325 · `Free.Tree.pin`<br>Via II 21.2 · `Free.Tree.pin_value` `Free.Frame.separate` `Free.Tree.final_edge`<br>Via P325 · `Free.Tree.charge` |
| [IdealPorts](../Theoretical/Inverse/Calibration/IdealPorts.lean#L17) | P143 · `Compiler.read_ports` |
| [LastPin](../Theoretical/Inverse/Calibration/LastPin.lean#L21) | Via P325 · `Free.Layout.Near.restrict`<br>Via II 21.1 · `Free.Layout.Near.sign` |
| [LinkRank](../Theoretical/Inverse/Calibration/LinkRank.lean#L18) | Via P325 · `Free.Scale.image_distance` `Free.port_change` |
| [MatchBase](../Theoretical/Inverse/Calibration/MatchBase.lean#L20) | Via P129 · `Compiler.fix_with_rotation`<br>P129 · `Compiler.fix_references` |
| [PathAssign](../Theoretical/Inverse/Calibration/PathAssign.lean#L21) | Via II 21.1 · `Free.Between.signed`<br>Via II 21.2 · `Free.Tree.ne` `Free.Tree.mapping`<br>Via II 21.1 · `Free.Tree.at_root` `Free.Tree.step`<br>Via II 21.2 · `Free.Tree.transport` |
| [PathClosure](../Theoretical/Inverse/Calibration/PathClosure.lean#L22) | Via P325 · `Free.Tree.agree` `Free.Layout.update` |
| [PathSpan](../Theoretical/Inverse/Calibration/PathSpan.lean#L20) | Via II 21.2 · `Free.Tree.row` `Free.Tree.off` `Free.Tree.right` `Free.Tree.gram` |
| [PinHierarchy](../Theoretical/Inverse/Calibration/PinHierarchy.lean#L23) | P325 · `Free.Layout.Valid.iterate` |
| [RootLength](../Theoretical/Inverse/Calibration/RootLength.lean#L24) | Via P270 · `Compiler.Decoded.gram` `Compiler.Decoded.bounded`<br>P144 · `Compiler.transport_gram` `Compiler.root_length` |
| [RootStar](../Theoretical/Inverse/Calibration/RootStar.lean#L19) | II 21.1 · `Free.radial` |
| [Rotations](../Theoretical/Inverse/Calibration/Rotations.lean#L24) | Via P129 · `Compiler.Orthogonal.rebase`<br>Via P146 · `Compiler.plane_rebase`<br>Via P129 · `Compiler.spaces_rebase` `Compiler.axis_rebase` `Compiler.graph_rebase` `Compiler.Decoded.root_identity` |
| [SignedWire](../Theoretical/Inverse/Calibration/SignedWire.lean#L21) | Via II 21.2 · `Free.Tree.link` `Free.Tree.written`<br>Via II 21.1 · `Free.Tree.follow` |
| [TestEdge](../Theoretical/Inverse/Calibration/TestEdge.lean#L22) | Via II 21.1 · `Free.Layout.Valid.test_proj`<br>Via P326 · `Free.Scale.Close.cross`<br>Via II 21.1 · `Free.Layout.Near.hold` |
| [TestMass](../Theoretical/Inverse/Calibration/TestMass.lean#L23) | Via II 21.2 · `Free.Layout.loss_sum`<br>Via P325 · `Free.Layout.Valid.charge` `Free.Layout.Valid.start` |
| [TriangleTree](../Theoretical/Inverse/Calibration/TriangleTree.lean#L19) | II 21.1 · `Free.triangle` |
| [TwoPorts](../Theoretical/Inverse/Calibration/TwoPorts.lean#L18) | Via P280 · `Compiler.near_flip`<br>P282 · `Compiler.Related.B_event`<br>Via P280 · `Compiler.Related.selected_eq` `Compiler.Related.opposite`<br>P280 · `Compiler.Related.output_pair` |
| [WholeTest](../Theoretical/Inverse/Calibration/WholeTest.lean#L24) | Via P270 · `Compiler.script_bound` `Compiler.Decoded.whole_test`<br>Via P146 · `Compiler.Decoded.stack_test` `Compiler.Decoded.trial_plane` |
| [WriteTests](../Theoretical/Inverse/Calibration/WriteTests.lean#L22) | Via II 21.2 · `Free.Tree.writes` `Free.Layout.Agreement.last` |
| [CellContacts](../Theoretical/Inverse/Cells/CellContacts.lean#L19) | P137 · `Compiler.Related.positive`<br>Via P137 · `Compiler.sign_positive`<br>P137 · `Compiler.Related.change` |
| [CellSupports](../Theoretical/Inverse/Cells/CellSupports.lean#L22) | P137 · `Compiler.Related.corners`<br>Via P137 · `Compiler.Related.events`<br>Via P138 · `Compiler.sign_norm` `Compiler.Related.bound` |
| [CellVersions](../Theoretical/Inverse/Cells/CellVersions.lean#L19) | Via P138 · `Compiler.Related.matchA` `Compiler.Related.matchB` `Compiler.Related.matchC` `Compiler.Related.matchD` `Compiler.Related.matchE` `Compiler.Related.matchF` `Compiler.Related.matchG` `Compiler.Related.matchH` `Compiler.Related.matchI` |
| [ColumnProducts](../Theoretical/Inverse/Cells/ColumnProducts.lean#L20) | P138 · `Compiler.Related.BH` `Compiler.Related.GD` `Compiler.Related.HG`<br>Via P280 · `Compiler.Related.middle_bound` `Compiler.Related.middle_star`<br>P138 · `Compiler.Related.middle_square` |
| [MarkCharges](../Theoretical/Inverse/Cells/MarkCharges.lean#L19) | Via P285 · `Compiler.row_charge`<br>Via P147 · `Compiler.ChargedRow.frame`<br>Via II 16.1 · `Compiler.ChargedRow.reader`<br>Via P143 · `Compiler.ChargedRow.main_star`<br>Via P147 · `Compiler.ChargedRow.private_base`<br>Via P143 · `Compiler.ChargedRow.private_star`<br>Via P130 · `Compiler.active_w`<br>Via P284 · `Compiler.active_t` |
| [Movements](../Theoretical/Inverse/Cells/Movements.lean#L19) | Via P139 · `Compiler.Related.flipped_A`<br>P139 · `Compiler.Related.first_event` `Compiler.Related.second_event` `Compiler.Related.through_axis` `Compiler.Related.swap` |
| [SwapRanks](../Theoretical/Inverse/Cells/SwapRanks.lean#L20) | Via P140 · `Compiler.Related.one_rank` `Compiler.Related.rank_error` `Compiler.average_rank` |
| [SwapSign](../Theoretical/Inverse/Cells/SwapSign.lean#L19) | P138 · `Compiler.Related.through_A` `Compiler.Related.through_B` `Compiler.Related.through_corner` |
| [BlockQuad](../Theoretical/Inverse/Clifford/BlockQuad.lean#L16) | Via P294 · `Factor.oriented_rules` `Factor.fourth_rules` `Factor.oriented_pair` `Factor.fourth_pair`<br>P294 · `Factor.extend_rules` |
| [FinalMean](../Theoretical/Inverse/Clifford/FinalMean.lean#L15) | II 18.1 · `Factor.finish_average`<br>Via P295 · `Factor.skew_average` |
| [FourGram](../Theoretical/Inverse/Clifford/FourGram.lean#L15) | P295 · `Factor.mean_from_four` |
| [FourSum](../Theoretical/Inverse/Clifford/FourSum.lean#L15) | P295 · `Factor.quad_cancel` `Factor.skew_square` `Factor.skew_tensor_star` `Factor.skew_tensor_comm` |
| [ImaginaryTriple](../Theoretical/Inverse/Clifford/ImaginaryTriple.lean#L13) | P294 · `Factor.imaginary_three` |
| [PauliBase](../Theoretical/Inverse/Clifford/PauliBase.lean#L14) | Via P294 · `Factor.pauli_entries` `Factor.spin_rules` `Factor.spin_pairs` |
| [RealTriple](../Theoretical/Inverse/Clifford/RealTriple.lean#L14) | P294 · `Factor.real_three` |
| [TensorSquare](../Theoretical/Inverse/Clifford/TensorSquare.lean#L19) | Via P294 · `Factor.tensor_mul` `Factor.tensor_star` `Factor.tensor_neg` `Factor.neg_tensor`<br>Via P295 · `Factor.tensor_repeat`<br>Via P294 · `Factor.tensor_identity`<br>Via P295 · `Factor.tensor_entries` |
| [ComparisonPowers](../Theoretical/Inverse/ClockAudit/ComparisonPowers.lean#L14) | Via II 6.2 · `Clock.between_scales` `Clock.Trajectory.power_theta` |
| [ExactBlock](../Theoretical/Inverse/ClockAudit/ExactBlock.lean#L13) | II 6.4 · `Clock.Trajectory.exact_error` `Clock.Trajectory.eight_sites` |
| [OrbitProgress](../Theoretical/Inverse/ClockAudit/OrbitProgress.lean#L15) | II 6.2 · `Clock.Trajectory.increment_bounds` `Clock.Trajectory.power_bounds` |
| [PowerUpper](../Theoretical/Inverse/ClockAudit/PowerUpper.lean#L13) | P224 · `Clock.upper_increment` |
| [ReadoutScale](../Theoretical/Inverse/ClockAudit/ReadoutScale.lean#L13) | II 6.1 · `Clock.scale_product` |
| [RationalProcedure](../Theoretical/Inverse/ClockLift/RationalProcedure.lean#L12) | II 6.2 · `Clock.Lift.search` `Clock.Lift.select_spec` |
| [StrictLift](../Theoretical/Inverse/ClockLift/StrictLift.lean#L13) | Via II 6.2 · `Clock.Lift.strictly_inside` |
| [AccountLower](../Theoretical/Inverse/ClockProgram/AccountLower.lean#L20) | Via P369 · `Controller.Metric.one_less` `Controller.Metric.one_less_adj` `Controller.Prepared.price` |
| [ClockMetric](../Theoretical/Inverse/ClockProgram/ClockMetric.lean#L17) | Via P369 · `Controller.matrix_metric`<br>Via P370 · `Controller.matrix_value` |
| [ClockNames](../Theoretical/Inverse/ClockProgram/ClockNames.lean#L20) | Via P373 · `Controller.wire_first`<br>P371 · `Controller.wire_step` `Controller.wire_cross` `Controller.wire_iso` `Controller.wire_row` `Controller.wire_clock` |
| [Execute](../Theoretical/Inverse/ClockProgram/Execute.lean#L20) | P370 · `Controller.realize_boxes` `Controller.execute_boxes` |
| [FormEvaluation](../Theoretical/Inverse/ClockProgram/FormEvaluation.lean#L19) | Via P371 · `Controller.value_subst` `Controller.value_one` `Controller.value_zero`<br>Via P374 · `Controller.value_sub`<br>Via P379 · `Controller.value_mid`<br>Via P371 · `Controller.value_cross` |
| [GateEvaluation](../Theoretical/Inverse/ClockProgram/GateEvaluation.lean#L21) | Via P379 · `Controller.value_pair`<br>Via P371 · `Controller.value_pointer` `Controller.value_lift` `Controller.value_branch`<br>Via P380 · `Controller.value_payment` |
| [InitialError](../Theoretical/Inverse/ClockProgram/InitialError.lean#L19) | Via P373 · `Controller.combine_read`<br>P373 · `Controller.Tested.snapshot` |
| [MatrixLower](../Theoretical/Inverse/ClockProgram/MatrixLower.lean#L16) | Via P369 · `Controller.strict_charges` |
| [PriceIndex](../Theoretical/Inverse/ClockProgram/PriceIndex.lean#L23) | Via P379 · `Controller.cost_sum`<br>P379 · `Controller.cost_join`<br>Via P369 · `Controller.tested_cost` `Controller.wire_nonneg` |
| [RealFrame](../Theoretical/Inverse/ClockProgram/RealFrame.lean#L16) | Via P369 · `Controller.pull_field` `Controller.read_field` `Controller.trajectory_field` |
| [SourceMetric](../Theoretical/Inverse/ClockProgram/SourceMetric.lean#L18) | Via II 32.1 · `Controller.factor_metric` |
| [TranslateClock](../Theoretical/Inverse/ClockProgram/TranslateClock.lean#L21) | Via P369 · `Controller.half_eq` `Controller.Metric.half_adj` `Controller.Metric.half_small` `Controller.Metric.paired` `Controller.Prepared.dial_bound` `Controller.Metric.dial_adj` |
| [WireRead](../Theoretical/Inverse/ClockProgram/WireRead.lean#L21) | Via P369 · `Controller.Tested.law`<br>Via P373 · `Controller.Tested.commute`<br>Via P369 · `Controller.Tested.compl` |
| [Clock](../Theoretical/Inverse/Clocks/Clock.lean#L18) | II 6.2 · `Clock.rational_lift`<br>Via P226 · `Clock.first_level` `Clock.parent_level` `Clock.top_level` `Clock.binary_matching` |
| [ClockDyadic](../Theoretical/Inverse/Clocks/ClockDyadic.lean#L14) | Via II 6.3 · `Clock.dyadic_path` |
| [ClockOrder](../Theoretical/Inverse/Clocks/ClockOrder.lean#L15) | Via II 26.3 · `Clock.clock_bracket` `Clock.clock_positive`<br>Via II 6.1 · `Clock.clock_profiles` |
| [ClockPair](../Theoretical/Inverse/Clocks/ClockPair.lean#L14) | Via II 6.3 · `Clock.twice_sorted` `Clock.ones_sorted`<br>II 6.3 · `Clock.block_comparison` |
| [ClockScalar](../Theoretical/Inverse/Clocks/ClockScalar.lean#L14) | Via II 6.1 · `Clock.power_difference` `Clock.clock_mono`<br>Via II 6.2 · `Clock.clock_constants`<br>Via II 6.1 · `Clock.power_ratio` |
| [ClockScale](../Theoretical/Inverse/Clocks/ClockScale.lean#L13) | Via II 6.2 · `Clock.scale_bounds` |
| [ClockSpectrum](../Theoretical/Inverse/Clocks/ClockSpectrum.lean#L13) | Via II 6.1 · `Clock.clock_bounds`<br>II 6.1 · `Clock.ordered_estimates` |
| [WindowScale](../Theoretical/Inverse/Clocks/WindowScale.lean#L13) | P225 · `Clock.crossing_scale`<br>Via II 6.3 · `Clock.count_to_log` |
| [AxisCoordinates](../Theoretical/Inverse/CommonKernel/AxisCoordinates.lean#L19) | Via II 21.2 · `Common.Columns.adjoint` `Common.Columns.compose` `Common.Columns.at_self` `Common.Columns.to_axis` `Common.Columns.reversed` `Common.Columns.then_transport` `Common.Columns.first_transport` `Common.Columns.between` `Common.Columns.maps` |
| [BranchKernel](../Theoretical/Inverse/CommonKernel/BranchKernel.lean#L18) | Via II 21.2 · `Common.Columns.axis_zero` `Common.Columns.port_zero` `Common.Columns.path_zero` |
| [ColumnLength](../Theoretical/Inverse/CommonKernel/ColumnLength.lean#L18) | Via II 21.2 · `Common.Columns.at_lift` `Common.Columns.idle_lift`<br>II 21.2 · `Common.Columns.lift_length`<br>Via II 21.2 · `Common.Columns.root_left_inverse` `Common.Columns.lift_injective` |
| [CommonSubspace](../Theoretical/Inverse/CommonKernel/CommonSubspace.lean#L17) | Via II 21.2 · `Common.in_joint` `Common.projected_range` `Common.range_image` `Common.greatest_dimension` |
| [DirectSumFrames](../Theoretical/Inverse/CommonKernel/DirectSumFrames.lean#L18) | Via II 21.2 · `Common.ref_route` `Common.axis_dimension` `Common.coordinates_exists` |
| [FourReading](../Theoretical/Inverse/CommonKernel/FourReading.lean#L19) | Via II 21.2 · `Common.Columns.rear_read` `Common.Columns.path_read` `Common.Columns.reader_pins` |
| [FrameRecovery](../Theoretical/Inverse/CommonKernel/FrameRecovery.lean#L21) | Via II 21.2 · `Common.recover_readers` |
| [FrameRoutes](../Theoretical/Inverse/CommonKernel/FrameRoutes.lean#L16) | Via II 21.2 · `Common.base_member` `Common.routes` `Common.unique_pin` `Common.covers_pin` |
| [GaugeReadout](../Theoretical/Inverse/CommonKernel/GaugeReadout.lean#L18) | Via II 21.2 · `Common.Columns.decode` `Common.Columns.decode_main` |
| [JointContactRead](../Theoretical/Inverse/CommonKernel/JointContactRead.lean#L20) | II 21.2 · `Common.Columns.contacts` |
| [JointLayoutRules](../Theoretical/Inverse/CommonKernel/JointLayoutRules.lean#L16) | II 21.2 · `Common.wiring_exists`<br>Via II 21.2 · `Common.Wiring.pinned` |
| [JointTreeRules](../Theoretical/Inverse/CommonKernel/JointTreeRules.lean#L19) | Via II 21.2 · `Common.Wiring.root` `Common.Wiring.step` `Common.Wiring.rear_join` `Common.Wiring.path_join` |
| [OccurrenceIdentity](../Theoretical/Inverse/CommonKernel/OccurrenceIdentity.lean#L17) | Via II 21.2 · `Common.signed_copies` `Common.read_sum` `Common.read_kernel` |
| [PathRecursion](../Theoretical/Inverse/CommonKernel/PathRecursion.lean#L17) | Via II 21.2 · `Common.parent_ne` `Common.ends_ne` `Common.final_inj` `Common.original_mem` `Common.run_mem` `Common.letter_read` `Common.run_step` `Common.run_end` |
| [PrefixKernel](../Theoretical/Inverse/CommonKernel/PrefixKernel.lean#L19) | Via II 21.2 · `Common.Columns.propagate` `Common.Columns.prefix_read` `Common.Columns.prefix_write` |
| [SignKernel](../Theoretical/Inverse/CommonKernel/SignKernel.lean#L17) | Via II 21.2 · `Common.tree_ortho` `Common.Columns.final_row` `Common.Columns.sign_zero` |
| [SignReading](../Theoretical/Inverse/CommonKernel/SignReading.lean#L19) | Via II 21.2 · `Common.Columns.final_sign` `Common.Columns.sign_column` |
| [SlotChoices](../Theoretical/Inverse/CommonKernel/SlotChoices.lean#L17) | Via II 21.2 · `Common.axis_count` `Common.slots_injective` `Common.frame_exists` |
| [CompareTrace](../Theoretical/Inverse/Comparison/CompareTrace.lean#L19) | Via II 20.2 · `RankRing.trace_preserved` |
| [CopyTrace](../Theoretical/Inverse/Comparison/CopyTrace.lean#L16) | Via II 20.4 · `RankRing.proj_one` `RankRing.proj_copies` `RankRing.mtrace_copies` `RankRing.mtrace_one`<br>Via II 20.2 · `RankRing.rk_map_one`<br>P313 · `RankRing.rk_map_copies` |
| [FaithfulMap](../Theoretical/Inverse/Comparison/FaithfulMap.lean#L15) | Via II 20.2 · `RankRing.matrix_faithful` `RankRing.zero_image` |
| [OrderApprox](../Theoretical/Inverse/Comparison/OrderApprox.lean#L14) | Via II 20.2 · `RankRing.select_multiple` `RankRing.multiple_squeeze` `RankRing.rk_nonnegative` |
| [SupportLower](../Theoretical/Inverse/Comparison/SupportLower.lean#L15) | Via II 20.2 · `RankRing.Supports.absorb` `RankRing.Supports.unique` |
| [SupportUpper](../Theoretical/Inverse/Comparison/SupportUpper.lean#L16) | Via II 20.2 · `RankRing.rank_upper` `RankRing.rank_lower` `RankRing.rank_from_cuts` |
| [TraceFactor](../Theoretical/Inverse/Comparison/TraceFactor.lean#L15) | Via II 20.4 · `RankRing.tau_sum` `RankRing.gram_trace_nonneg` `RankRing.projection_trace_nonneg` |
| [WitnessRank](../Theoretical/Inverse/Comparison/WitnessRank.lean#L17) | Via II 20.2 · `RankRing.map_adjoint` `RankRing.rank_of_witness` `RankRing.rank_mono` |
| [CostTranslation](../Theoretical/Inverse/ContestSeries/CostTranslation.lean#L18) | Via II 31.3 · `Discount.weight_power`<br>II 31.3 · `Discount.cost_formula` |
| [DegreeData](../Theoretical/Inverse/ContestSeries/DegreeData.lean#L17) | Via II 31.3 · `Discount.price_data`<br>Via II 28.1 · `Discount.reflected_degree` |
| [LongWeights](../Theoretical/Inverse/ContestSeries/LongWeights.lean#L19) | II 31.3 · `Discount.game_weights` |
| [NegLiouville](../Theoretical/Inverse/ContestSeries/NegLiouville.lean#L16) | P388 · `Discount.reflected_liouville` |
| [PatternSeries](../Theoretical/Inverse/ContestSeries/PatternSeries.lean#L18) | Via II 31.3 · `Discount.term_payout` |
| [PrescribedBits](../Theoretical/Inverse/ContestSeries/PrescribedBits.lean#L19) | II 31.3 · `Discount.prescribed` |
| [AnswerRows](../Theoretical/Inverse/ContestWords/AnswerRows.lean#L17) | Via II 31.3 · `Counter.answer_membership` `Counter.answers_eq` |
| [CertMembers](../Theoretical/Inverse/ContestWords/CertMembers.lean#L19) | Via II 31.3 · `Counter.mem_certs` |
| [ComputeAnswers](../Theoretical/Inverse/ContestWords/ComputeAnswers.lean#L19) | Via II 31.3 · `Counter.filter_print` `Counter.compute_answers` |
| [ContestPrinter](../Theoretical/Inverse/ContestWords/ContestPrinter.lean#L19) | II 31.3 · `Counter.contest_printer` |
| [ContestSpelling](../Theoretical/Inverse/ContestWords/ContestSpelling.lean#L20) | Via II 31.3 · `Counter.contest_membership` `Counter.encodes_contest` |
| [ContestWordInput](../Theoretical/Inverse/ContestWords/ContestWordInput.lean#L20) | Via II 31.3 · `Counter.contest_computable` |
| [CountPairs](../Theoretical/Inverse/ContestWords/CountPairs.lean#L17) | Via II 31.3 · `Counter.grid_sum` `Counter.crosses_fin` |
| [EarlierCount](../Theoretical/Inverse/ContestWords/EarlierCount.lean#L16) | Via II 31.3 · `Counter.fin_count` `Counter.order_count` |
| [EffectiveInner](../Theoretical/Inverse/ContestWords/EffectiveInner.lean#L20) | Via II 31.3 · `Counter.inside_run` `Counter.inside_fin` |
| [EffectiveSlots](../Theoretical/Inverse/ContestWords/EffectiveSlots.lean#L17) | Via II 31.3 · `Counter.slots_run` `Counter.slot_run` |
| [LabelRecursive](../Theoretical/Inverse/ContestWords/LabelRecursive.lean#L14) | Via II 31.3 · `Counter.label_primitive` |
| [ListCorrect](../Theoretical/Inverse/ContestWords/ListCorrect.lean#L17) | Via II 31.3 · `Counter.mem_questions` |
| [MatchSlots](../Theoretical/Inverse/ContestWords/MatchSlots.lean#L20) | Via II 31.3 · `Counter.count_entry` `Counter.before_run` |
| [PrimSamples](../Theoretical/Inverse/ContestWords/PrimSamples.lean#L14) | Via II 31.3 · `Counter.samples_primitive` `Counter.question_primitive` |
| [PrintCertificate](../Theoretical/Inverse/ContestWords/PrintCertificate.lean#L19) | Via II 31.3 · `Counter.certificate_word` `Counter.compute_certificates` |
| [PrintQuestions](../Theoretical/Inverse/ContestWords/PrintQuestions.lean#L19) | Via II 31.3 · `Counter.compute_questions` |
| [SumReject](../Theoretical/Inverse/ContestWords/SumReject.lean#L17) | Via II 31.3 · `Counter.sum_reject` |
| [SumSlots](../Theoretical/Inverse/ContestWords/SumSlots.lean#L18) | Via II 31.3 · `Counter.count_slots` `Counter.slot_check` |
| [TestMembers](../Theoretical/Inverse/ContestWords/TestMembers.lean#L18) | Via II 31.3 · `Counter.mem_inside` |
| [MaximalBlock](../Theoretical/Inverse/ContextGram/MaximalBlock.lean#L15) | Via II 12.1 · `Binary.maximal_piece` `Binary.eigenvalue_bound` |
| [RowOperator](../Theoretical/Inverse/ContextGram/RowOperator.lean#L13) | Via II 12.1 · `Binary.block_bound` |
| [LightReading](../Theoretical/Inverse/Continuity/LightReading.lean#L15) | Via II 17.2 · `Compiler.light_rank_scale` `Compiler.light_mean_scale` |
| [ModelBounds](../Theoretical/Inverse/Continuity/ModelBounds.lean#L18) | Via II 17.2 · `Compiler.vanishing_square` `Compiler.light_reading` |
| [ChargeBound](../Theoretical/Inverse/CornerPayment/ChargeBound.lean#L15) | Via II 32.2 · `Payment.graph_range` |
| [ChargeProbe](../Theoretical/Inverse/CornerPayment/ChargeProbe.lean#L18) | P367 · `Payment.trim_table`<br>Via II 32.2 · `Payment.paid_le` `Payment.defects_pos` |
| [CompressRanges](../Theoretical/Inverse/CornerPayment/CompressRanges.lean#L16) | Via II 32.1 · `Payment.compress_entries` `Payment.compress_adj` `Payment.compress_mul` `Payment.compress_rank` |
| [CornerCharge](../Theoretical/Inverse/CornerPayment/CornerCharge.lean#L17) | Via II 32.2 · `Payment.corner_payment` |
| [ExtendCharge](../Theoretical/Inverse/CornerPayment/ExtendCharge.lean#L17) | Via II 32.2 · `Payment.extend_account` |
| [ExtendProbe](../Theoretical/Inverse/CornerPayment/ExtendProbe.lean#L17) | Via II 32.2 · `Payment.probe_factor` `Payment.extend_probe` `Payment.extend_post` |
| [MatrixCells](../Theoretical/Inverse/CornerPayment/MatrixCells.lean#L17) | Via II 32.1 · `Payment.corner_table` |
| [ProofTraces](../Theoretical/Inverse/CornerPayment/ProofTraces.lean#L16) | Via II 32.1 · `Payment.corner_total` `Payment.matrix_corner` |
| [ReduceShift](../Theoretical/Inverse/CornerPayment/ReduceShift.lean#L17) | Via II 32.2 · `Payment.extend_move` `Payment.extend_power` |
| [RepeatCorner](../Theoretical/Inverse/CornerPayment/RepeatCorner.lean#L19) | Via II 32.2 · `Payment.corner_join` `Payment.squeeze_join` |
| [Excess](../Theoretical/Inverse/CostGraph/Excess.lean#L19) | Via P141 · `Compiler.data_sum`<br>P287 · `Compiler.sharp_margin` |
| [LossSums](../Theoretical/Inverse/CostGraph/LossSums.lean#L19) | Via P140 · `Compiler.missing_contains`<br>Via P275 · `Compiler.local_total` `Compiler.lost_columns` |
| [Restriction](../Theoretical/Inverse/CostGraph/Restriction.lean#L20) | Via P141 · `Compiler.layout_fits`<br>Via P147 · `Compiler.sharp_control` `Compiler.data_product` `Compiler.data_sign`<br>Via II 26.5 · `Compiler.named_optimum` |
| [Substitution](../Theoretical/Inverse/CostGraph/Substitution.lean#L21) | Via P140 · `Compiler.substitute_fits` `Compiler.replace_total` |
| [CostJoinBound](../Theoretical/Inverse/CostSwitching/CostJoinBound.lean#L20) | II 28.1 · `Joint.field_join_score` |
| [FieldCornerRank](../Theoretical/Inverse/CostSwitching/FieldCornerRank.lean#L21) | II 28.1 · `Joint.field_restriction`<br>Via II 28.1 · `Joint.field_support_bound` |
| [FourTests](../Theoretical/Inverse/CostSwitching/FourTests.lean#L20) | Via II 28.1 · `Joint.four_rational_order` `Joint.four_rational` `Joint.four_complex_order` `Joint.four_complex` `Joint.four_positive` |
| [WindowSoft](../Theoretical/Inverse/CostSwitching/WindowSoft.lean#L17) | Via II 28.1 · `Joint.CostLayer.hit` `Joint.CostLayer.soft_value` |
| [CommandBounds](../Theoretical/Inverse/Counter/CommandBounds.lean#L16) | Via P374 · `Controller.allowance_one` `Controller.allowance_bound`<br>P374 · `Controller.snapshot_error`<br>Via P374 · `Controller.snapshot_state` |
| [ControlProgress](../Theoretical/Inverse/Counter/ControlProgress.lean#L18) | Via P374 · `Controller.Accurate.advance`<br>P374 · `Controller.initial_accurate` |
| [CounterValue](../Theoretical/Inverse/Counter/CounterValue.lean#L15) | Via P369 · `Controller.dyad_pos`<br>Via P372 · `Controller.dyad_le` `Controller.dyad_small` `Controller.dyad_zero`<br>Via P374 · `Controller.motion_mul` |
| [LocalRows](../Theoretical/Inverse/Counter/LocalRows.lean#L15) | Via P374 · `Controller.value_rename` `Controller.value_control` `Controller.value_data` `Controller.value_command` `Controller.value_gain` |
| [MeteredStep](../Theoretical/Inverse/Counter/MeteredStep.lean#L18) | P374 · `Controller.emitted` |
| [NextRegister](../Theoretical/Inverse/Counter/NextRegister.lean#L18) | Via P374 · `Controller.Machine.gain_eq` `Controller.Machine.gain_at` `Controller.Machine.target_at` |
| [OneSelect](../Theoretical/Inverse/Counter/OneSelect.lean#L16) | P372 · `Controller.zero_bit`<br>Via P372 · `Controller.read_bit` |
| [PayTrigger](../Theoretical/Inverse/Counter/PayTrigger.lean#L20) | P372 · `Controller.selected`<br>Via P374 · `Controller.active_rows` |
| [PickValues](../Theoretical/Inverse/Counter/PickValues.lean#L16) | Via P372 · `Controller.value_now` `Controller.value_other` `Controller.value_on` `Controller.value_prod` `Controller.value_selector` `Controller.value_first_bit` `Controller.value_second_bit` |
| [RealEntry](../Theoretical/Inverse/Counter/RealEntry.lean#L17) | Via P372 · `Controller.scalar_one` `Controller.scalar_zero` `Controller.scalar_sub` `Controller.scalar_mul`<br>Via II 32.1 · `Controller.scalar_smul`<br>Via P372 · `Controller.drop_scalar`<br>Via P375 · `Controller.keep_left` |
| [ZeroSelect](../Theoretical/Inverse/Counter/ZeroSelect.lean#L17) | Via P372 · `Controller.sub_error`<br>P372 · `Controller.nonzero_bit` |
| [Folder](../Theoretical/Inverse/CounterCode/Folder.lean#L14) | Via II 32.1 · `Counter.here` `Counter.away` `Counter.back` `Counter.replace`<br>Library · `Counter.interchange`<br>Via II 32.1 · `Counter.Keeps.refl` `Counter.Keeps.trans` `Counter.Keeps.weaken` `Counter.Keeps.written` |
| [LoopRun](../Theoretical/Inverse/CounterCode/LoopRun.lean#L14) | Via II 32.1 · `Counter.loop_invariant` `Counter.complete_loop` |
| [ResetCounter](../Theoretical/Inverse/CounterCode/ResetCounter.lean#L14) | Via II 32.1 · `Counter.reset_time` `Counter.reset` `Counter.lower_succ` |
| [SeqRun](../Theoretical/Inverse/CounterCode/SeqRun.lean#L14) | Via II 32.1 · `Counter.Does.seq` `Counter.Does.more` `Counter.Does.done` `Counter.Exec.steps` `Counter.up` `Counter.down` |
| [SumCounters](../Theoretical/Inverse/CounterCode/SumCounters.lean#L14) | Via II 32.1 · `Counter.distribute` `Counter.copy_value` |
| [Sweeps](../Theoretical/Inverse/CounterCode/Sweeps.lean#L14) | Via II 32.1 · `Counter.transfer` `Counter.returning` |
| [ActionRows](../Theoretical/Inverse/CounterPath/ActionRows.lean#L17) | Via P372 · `Controller.gate_exact`<br>P372 · `Controller.selectors_exact`<br>Via P369 · `Controller.check_exact` |
| [StateBox](../Theoretical/Inverse/CounterPath/StateBox.lean#L19) | Via P369 · `Controller.scalar_box` `Controller.lamp_box` `Controller.follow_box` |
| [StateInit](../Theoretical/Inverse/CounterPath/StateInit.lean#L17) | Via P369 · `Controller.slack_le` `Controller.slack_eq` `Controller.flag_real` `Controller.flag_aux` |
| [StateStep](../Theoretical/Inverse/CounterPath/StateStep.lean#L19) | Via P369 · `Controller.command_exact` `Controller.row_exact` |
| [WindowControl](../Theoretical/Inverse/CounterPath/WindowControl.lean#L23) | Via P369 · `Controller.stopped_before` `Controller.Path.window` |
| [AntiPair](../Theoretical/Inverse/CoupledSquares/AntiPair.lean#L15) | Via P252 · `Coupled.product_norm` `Coupled.substitute` `Coupled.cancel_pair` `Coupled.flip_factors` |
| [CornerEstimates](../Theoretical/Inverse/CoupledSquares/CornerEstimates.lean#L18) | P252 · `Coupled.between`<br>Via P252 · `Coupled.side_pairs`<br>P252 · `Coupled.diagonal_pairs`<br>Via P252 · `Coupled.same_square` |
| [CrossCorners](../Theoretical/Inverse/CoupledSquares/CrossCorners.lean#L18) | P252 · `Coupled.extracted` |
| [LinksAsEdges](../Theoretical/Inverse/CoupledSquares/LinksAsEdges.lean#L18) | Via II 25.1 · `Coupled.row_fits`<br>P350 · `Coupled.repaired_conflict` `Coupled.read_consistent` |
| [OppositePair](../Theoretical/Inverse/CoupledSquares/OppositePair.lean#L15) | Via P252 · `Coupled.opposite_estimates`<br>P252 · `Coupled.square_anti` |
| [RowTransfer](../Theoretical/Inverse/CoupledSquares/RowTransfer.lean#L18) | Via P252 · `Coupled.read_sign`<br>P252 · `Coupled.read_mul`<br>Via P252 · `Coupled.read_commute`<br>P252 · `Coupled.read_pair` `Coupled.read_odd` |
| [SignBounds](../Theoretical/Inverse/CoupledSquares/SignBounds.lean#L19) | Via P350 · `Coupled.event_bound` `Coupled.sign_difference` `Coupled.sign_bound` |
| [Slots](../Theoretical/Inverse/CoupledSquares/Slots.lean#L15) | Via P252 · `Coupled.occurs_left` `Coupled.occurs_right`<br>Via P350 · `Coupled.occurs_home` `Coupled.home_unique`<br>Via II 25.1 · `Coupled.same_test`<br>Via P350 · `Coupled.cross_test` |
| [SquareCount](../Theoretical/Inverse/CoupledSquares/SquareCount.lean#L16) | Via P251 · `Coupled.count_pairs`<br>P251 · `Coupled.count_contexts` `Coupled.count_vertices`<br>Via P252 · `Coupled.pair_link` |
| [AllSlots](../Theoretical/Inverse/DiagramInput/AllSlots.lean#L20) | P393 · `Controller.stock_witness`<br>Via II 32.1 · `Controller.multiples_stock` |
| [BankSum](../Theoretical/Inverse/DiagramInput/BankSum.lean#L18) | Via P393 · `Controller.pool_stock` `Controller.pool_part` `Controller.in_pool` `Controller.bank_rank` |
| [FirstRecord](../Theoretical/Inverse/DiagramInput/FirstRecord.lean#L20) | Via P393 · `Controller.look_stock` `Controller.move_place` `Controller.portion_stock` `Controller.place_small` |
| [GraphNumbers](../Theoretical/Inverse/DiagramInput/GraphNumbers.lean#L19) | Via II 32.1 · `Controller.GraphPrint.strict_unit` `Controller.GraphPrint.soft_unit` |
| [GraphTests](../Theoretical/Inverse/DiagramInput/GraphTests.lean#L19) | Via II 32.1 · `Controller.graph_account` `Controller.pool_paid` `Controller.graph_reader` |
| [PrintedBound](../Theoretical/Inverse/DiagramInput/PrintedBound.lean#L15) | Via P375 · `Controller.two_count` `Controller.printable_charge`<br>Via II 32.1 · `Controller.graph_charge` |
| [ReadEdges](../Theoretical/Inverse/DiagramInput/ReadEdges.lean#L18) | P393 · `Controller.stock_tests` |
| [RowCost](../Theoretical/Inverse/DiagramInput/RowCost.lean#L20) | Via II 32.1 · `Controller.arcs_cover` `Controller.observed_le` `Controller.printed_size`<br>Via II 31.3 · `Controller.count_tests` `Controller.arc_card` `Controller.shift_card` |
| [StrictSupply](../Theoretical/Inverse/DiagramInput/StrictSupply.lean#L19) | II 32.1 · `Controller.GraphPrint.strict_supply` `Controller.GraphPrint.soft_supply` |
| [BalancePiece](../Theoretical/Inverse/Dimension/BalancePiece.lean#L14) | Via II 21.1 · `Free.Scale.trim` `Free.Scale.below` |
| [CornerRules](../Theoretical/Inverse/Dimension/CornerRules.lean#L14) | Via P325 · `Free.sq`<br>Via II 28.1 · `Free.sa`<br>Via P326 · `Free.flip`<br>Via P367 · `Free.rev`<br>Via II 21.2 · `Free.nest`<br>Library · `Free.cut_eq`<br>Via II 31.3 · `Free.cut_zero`<br>Via II 32.2 · `Free.Between.symm`<br>Via P325 · `Free.Between.trans`<br>Via II 21.1 · `Free.between_self` |
| [CutFamily](../Theoretical/Inverse/Dimension/CutFamily.lean#L16) | Via P326 · `Free.Scale.constrain_all` |
| [CutKernel](../Theoretical/Inverse/Dimension/CutKernel.lean#L16) | Via P384 · `Free.Scale.cut`<br>Via II 22.1 · `Free.Scale.constrain` |
| [DimensionLaw](../Theoretical/Inverse/Dimension/DimensionLaw.lean#L16) | Via II 21.2 · `Free.Scale.le` `Free.Scale.rs_le`<br>Via II 31.3 · `Free.Scale.rank_proj`<br>Via II 22.1 · `Free.Scale.rank_zero`<br>Via P379 · `Free.Scale.rank_one`<br>Via II 28.1 · `Free.Scale.rank_star`<br>Via P373 · `Free.Scale.rank_nonneg`<br>Via II 31.3 · `Free.Scale.rank_le`<br>Via II 22.1 · `Free.Scale.rank_mul`<br>Via II 21.2 · `Free.Scale.rank_right`<br>Via P372 · `Free.Scale.rank_neg` |
| [DimensionSum](../Theoretical/Inverse/Dimension/DimensionSum.lean#L16) | Via II 28.1 · `Free.Scale.rank_add`<br>Library · `Free.Scale.rank_sub`<br>Via P372 · `Free.Scale.rank_symm`<br>Via II 28.1 · `Free.Scale.rank_diff`<br>Via P370 · `Free.Scale.rank_sum`<br>Via II 21.2 · `Free.Scale.tr_zero`<br>Via II 32.1 · `Free.Scale.proper`<br>Via II 21.2 · `Free.Scale.tr_eq` |
| [EqualFrame](../Theoretical/Inverse/Dimension/EqualFrame.lean#L16) | Via II 21.1 · `Free.Scale.equalize`<br>Via II 21.2 · `Free.Scale.private_frame` |
| [EqualizeMap](../Theoretical/Inverse/Dimension/EqualizeMap.lean#L17) | Via P326 · `Free.kill`<br>Via II 32.1 · `Free.Between.add` `Free.Scale.extend` |
| [MissingPieces](../Theoretical/Inverse/Dimension/MissingPieces.lean#L16) | Via II 21.1 · `Free.Scale.restore` |
| [OrthogonalSum](../Theoretical/Inverse/Dimension/OrthogonalSum.lean#L17) | Via II 21.1 · `Free.Family.select`<br>Via P367 · `Free.Family.total`<br>Via P324 · `Free.Family.cap`<br>Via II 21.1 · `Free.Family.full` `Free.Family.sub` |
| [PartialMap](../Theoretical/Inverse/Dimension/PartialMap.lean#L17) | Via II 32.1 · `Free.Scale.source` `Free.Scale.image`<br>Via II 21.1 · `Free.Scale.take`<br>Via II 21.2 · `Free.Scale.transport` |
| [PolarComplete](../Theoretical/Inverse/Dimension/PolarComplete.lean#L15) | Via II 32.1 · `Free.Scale.polar` |
| [RankCalculus](../Theoretical/Inverse/Dimension/RankCalculus.lean#L16) | P370 · `Free.Scale.Close.sum`<br>Via P373 · `Free.Scale.Close.scale`<br>Via II 21.2 · `Free.Scale.Close.equal`<br>Via II 28.1 · `Free.Scale.Close.zero` `Free.Scale.of_zero`<br>Via II 32.1 · `Free.Scale.agree`<br>Via II 21.1 · `Free.Scale.overlap` |
| [RankChange](../Theoretical/Inverse/Dimension/RankChange.lean#L16) | Via P373 · `Free.Scale.near`<br>Via P369 · `Free.Scale.Close.weak`<br>Via P375 · `Free.Scale.Close.symm`<br>Via II 28.1 · `Free.Scale.Close.trans`<br>Via P373 · `Free.Scale.Close.adj`<br>Via P324 · `Free.Scale.Close.neg`<br>Via II 28.1 · `Free.Scale.Close.left` `Free.Scale.Close.right`<br>Via P373 · `Free.Scale.Close.mul` `Free.Scale.Close.add`<br>Via P372 · `Free.Scale.Close.sub`<br>P370 · `Free.Scale.Close.trace` |
| [TerminalIntersection](../Theoretical/Inverse/Dimension/TerminalIntersection.lean#L13) | II 21.2 · `Free.Scale.corner_meet` `Free.Scale.occurrence_charge` `Free.Scale.identical_charge` `Free.test_on_pieces` |
| [DiscountError](../Theoretical/Inverse/Discount/DiscountError.lean#L17) | P377 · `Controller.telescope`<br>Via P377 · `Controller.limited_geometric` |
| [DiscountLimit](../Theoretical/Inverse/Discount/DiscountLimit.lean#L20) | Via P377 · `Controller.limit_charge` |
| [DiscountSum](../Theoretical/Inverse/Discount/DiscountSum.lean#L17) | Via P400 · `Controller.ratio_nonneg` `Controller.ratio_small`<br>Via P377 · `Controller.weight_nonneg`<br>P377 · `Controller.weight_upper`<br>Via P377 · `Controller.weight_sum` `Controller.UnitStream.compl` `Controller.UnitStream.sums`<br>P377 · `Controller.UnitStream.debit_eq` |
| [PriceCore](../Theoretical/Inverse/Discount/PriceCore.lean#L18) | P379 · `Controller.Metric.ledger_bound` |
| [DecodeCosts](../Theoretical/Inverse/DiscountCode/DecodeCosts.lean#L15) | Via P381 · `Discount.Tracks.read_iff` `Discount.read_sub`<br>P381 · `Discount.Tracks.price_reads` |
| [Distinguish](../Theoretical/Inverse/DiscountCode/Distinguish.lean#L17) | Via P381 · `Discount.Tracks.decode` `Discount.Tracks.advance` |
| [HaltingPattern](../Theoretical/Inverse/DiscountCode/HaltingPattern.lean#L15) | Via II 31.3 · `Discount.halting_pattern` |
| [InterlaceBits](../Theoretical/Inverse/DiscountCode/InterlaceBits.lean#L15) | Via P381 · `Discount.odd`<br>Via II 31.3 · `Discount.guaranteed`<br>P381 · `Discount.interlace_decides`<br>Via II 31.3 · `Discount.interlace_lists` |
| [NextPayment](../Theoretical/Inverse/DiscountCode/NextPayment.lean#L16) | Via P381 · `Discount.Weights.read_next` `Discount.Weights.run_step` |
| [OracleWeights](../Theoretical/Inverse/DiscountCode/OracleWeights.lean#L16) | Via P381 · `Discount.Weights.run_denom`<br>P381 · `Discount.Weights.run_weight`<br>Via P381 · `Discount.Weights.run_precision` `Discount.Weights.run_sum` |
| [PartialComputation](../Theoretical/Inverse/DiscountCode/PartialComputation.lean#L17) | Via P381 · `Discount.Tracks.recover` |
| [PriceBound](../Theoretical/Inverse/DiscountCode/PriceBound.lean#L15) | Via P388 · `Discount.Weights.pow_floor` `Discount.Weights.slots_bound` `Discount.Weights.initial_bound` |
| [PriceDegree](../Theoretical/Inverse/DiscountCode/PriceDegree.lean#L15) | II 31.3 · `Discount.Tracks.interlaced`<br>Via II 28.1 · `Discount.complementary_reads` |
| [TailFraction](../Theoretical/Inverse/DiscountCode/TailFraction.lean#L14) | P381 · `Discount.Weights.remainder` |
| [TermBound](../Theoretical/Inverse/DiscountCode/TermBound.lean#L15) | Via P388 · `Discount.term_nonneg`<br>Via P381 · `Discount.term_yes` `Discount.term_no` `Discount.prefix_add`<br>Via P388 · `Discount.prefix_mono` |
| [TermPrefix](../Theoretical/Inverse/DiscountCode/TermPrefix.lean#L15) | Via P381 · `Discount.Tracks.approx`<br>P381 · `Discount.Tracks.present` `Discount.Tracks.absent`<br>P388 · `Discount.Tracks.strict_tail` |
| [TimingGain](../Theoretical/Inverse/DiscountCode/TimingGain.lean#L14) | Via P381 · `Discount.Weights.dyadic`<br>P381 · `Discount.Weights.error` |
| [WeightCeiling](../Theoretical/Inverse/DiscountCode/WeightCeiling.lean#L14) | Via P388 · `Discount.Weights.denom_bound`<br>Via P381 · `Discount.Weights.room` `Discount.Weights.next_bound` |
| [WeightFloor](../Theoretical/Inverse/DiscountCode/WeightFloor.lean#L14) | Via II 31.3 · `Discount.Weights.base_pos` `Discount.Weights.denom_floor`<br>Via P381 · `Discount.Weights.denom_pos`<br>Via P388 · `Discount.Weights.weight_pos`<br>Via P381 · `Discount.Weights.weight_cast` |
| [Commutation](../Theoretical/Inverse/Division/Commutation.lean#L16) | Via II 3.1 · `Program.crossing_adjoint` `Program.expression_crossing` |
| [CycleStep](../Theoretical/Inverse/Division/CycleStep.lean#L17) | Via P379 · `Program.cycle_slot` `Program.reverse_cycle_slot` `Program.cycle_unitary`<br>Via II 3.1 · `Program.cycle_field`<br>Via P393 · `Program.cycle_power`<br>Via II 3.1 · `Program.cycle_commutes` `Program.cycle_total` |
| [CycleTuple](../Theoretical/Inverse/Division/CycleTuple.lean#L15) | Via P370 · `Program.amplified_eval`<br>Via II 3.1 · `Program.Feasible.amplify` `Program.mark_unitary` `Program.mark_field`<br>II 3.1 · `Program.Feasible.cyclic`<br>Via II 3.1 · `Program.cycle_crossing_zero` `Program.cycle_marker` `Program.cycle_cover_zero` `Program.cycle_marked_test` |
| [DivisionEval](../Theoretical/Inverse/Division/DivisionEval.lean#L15) | Via I 12.2 · `Program.eval_rename`<br>Via P357 · `Program.eval_difference`<br>Via P219 · `Program.eval_power`<br>Via II 3.1 · `Program.eval_marker` `Program.eval_orbit` `Program.eval_cover` `Program.eval_crossing` `Program.Feasible.restrict`<br>Via P322 · `Program.weight_nonneg`<br>Via II 3.1 · `Program.length_nonneg` `Program.scale_nonneg` `Program.common_one` `Program.scale_le` `Program.divided_cost` |
| [PowerCharge](../Theoretical/Inverse/Division/PowerCharge.lean#L14) | Via II 3.1 · `pow_contraction` `crossing_power` `pair_sum` `orbit_count` `crossing_sum` |
| [Slot](../Theoretical/Inverse/Division/Slot.lean#L16) | Via P379 · `Program.times_slot` `Program.slot_ext` `Program.slot_ortho`<br>Via II 3.1 · `Program.slot_self`<br>Via P393 · `Program.slot_isProjection`<br>Via II 3.1 · `Program.slot_sum`<br>Via P393 · `Program.slot_field` `Program.slot_star_field`<br>Via P379 · `Program.amplified_slot`<br>Via P370 · `Program.amplified_scalar`<br>Via II 31.2 · `Program.amplified_identity` |
| [WeightedCount](../Theoretical/Inverse/Division/WeightedCount.lean#L14) | Via II 3.1 · `badCount_left` `badCount_right`<br>Via II 14.2 · `badCount_sum`<br>Via II 3.1 · `badCount_isometry` |
| [AdjustedFactor](../Theoretical/Inverse/Divisors/AdjustedFactor.lean#L14) | Via II 24.2 · `Phase.interior_nonzero` `Phase.adjusted_factor`<br>II 24.2 · `Phase.adjusted_test` |
| [AdjustedProduct](../Theoretical/Inverse/Divisors/AdjustedProduct.lean#L13) | Via II 24.2 · `Phase.product_units` `Phase.product_nondvd` |
| [ExceptionalPrime](../Theoretical/Inverse/Divisors/ExceptionalPrime.lean#L14) | Via II 24.2 · `Phase.exceptional_lt`<br>II 24.2 · `Phase.exceptional_unique`<br>Via II 24.2 · `Phase.omit_one` |
| [GeometricUnit](../Theoretical/Inverse/Divisors/GeometricUnit.lean#L13) | Via II 24.2 · `Phase.residue_iff` `Phase.geometric_split` `Phase.geometric_unit` `Phase.common_factor` |
| [PrimeLossCase](../Theoretical/Inverse/Divisors/PrimeLossCase.lean#L17) | P347 · `Phase.line_nondvd`<br>Via II 24.2 · `Phase.avoids_characteristic` `Phase.avoids_short_order` `Phase.avoids_nonexceptional` |
| [ResidueOrder](../Theoretical/Inverse/Divisors/ResidueOrder.lean#L13) | Via II 24.2 · `Phase.order_factor` `Phase.order_lift` `Phase.exceptional_factor` `Phase.order_divides` `Phase.absent_residue` |
| [SmallChoice](../Theoretical/Inverse/Divisors/SmallChoice.lean#L13) | Via II 24.2 · `Phase.indices_six` `Phase.prime_away_six` `Phase.small_step` `Phase.choose_step` |
| [AlignCircular](../Theoretical/Inverse/EdgePhases/AlignCircular.lean#L11) | Via II 23.1 · `Phase.aligned_scalar` |
| [OffsetBounds](../Theoretical/Inverse/EdgePhases/OffsetBounds.lean#L14) | Via II 23.1 · `Phase.start_bump` `Phase.end_bump` `Phase.bump_increment` `Phase.unitary_smul` |
| [OffsetNames](../Theoretical/Inverse/EdgePhases/OffsetNames.lean#L16) | Via II 23.1 · `Phase.shifted_target` `Phase.shifted_next` `Phase.shifted_five` `Phase.shifted_partial` |
| [OffsetStep](../Theoretical/Inverse/EdgePhases/OffsetStep.lean#L16) | Via II 23.1 · `Phase.shifted_step`<br>II 23.1 · `Phase.shifted_word_bound` |
| [OffsetTable](../Theoretical/Inverse/EdgePhases/OffsetTable.lean#L17) | Via II 23.1 · `Phase.shifted_feasible` `Phase.shifted_entry` `Phase.shifted_letter` `Phase.shifted_group` |
| [OffsetTests](../Theoretical/Inverse/EdgePhases/OffsetTests.lean#L15) | Via II 23.1 · `Phase.shifted_tests` |
| [ProjectionOverlap](../Theoretical/Inverse/EdgePhases/ProjectionOverlap.lean#L14) | P134 · `Phase.edge_overlap` |
| [ChosenPair](../Theoretical/Inverse/EffectiveCubic/ChosenPair.lean#L12) | Via II 8.1 · `CodeGraph.firstFin_spec` `CodeGraph.first_unused` `CodeGraph.first_mate` |
| [CodeTransfer](../Theoretical/Inverse/EffectiveCubic/CodeTransfer.lean#L14) | Via II 31.1 · `CodeGraph.iso_reaches`<br>Via II 8.1 · `CodeGraph.iso_window` |
| [FullMatching](../Theoretical/Inverse/EffectiveCubic/FullMatching.lean#L13) | Via II 8.1 · `CodeGraph.pairsAfter_spec`<br>II 8.1 · `CodeGraph.fullPairs_spec` `CodeGraph.fullPairs_port` |
| [MatchingSteps](../Theoretical/Inverse/EffectiveCubic/MatchingSteps.lean#L13) | Via II 8.1 · `CodeGraph.first_far`<br>II 8.1 · `CodeGraph.nextPairs_spec` |
| [NumberedPaths](../Theoretical/Inverse/EffectiveCubic/NumberedPaths.lean#L17) | II 8.1 · `CodeGraph.paths_spec` |
| [NumberedSockets](../Theoretical/Inverse/EffectiveCubic/NumberedSockets.lean#L14) | Via II 8.1 · `CodeGraph.degree_bound` `CodeGraph.socket_count` `CodeGraph.seal_window` |
| [PathPortIso](../Theoretical/Inverse/EffectiveCubic/PathPortIso.lean#L14) | Via II 8.1 · `CodeGraph.path_bounds` |
| [ReplacePair](../Theoretical/Inverse/EffectiveCubic/ReplacePair.lean#L11) | Via II 8.1 · `CodeGraph.exchange_at` `CodeGraph.extendAt_spec` |
| [RingNeighbors](../Theoretical/Inverse/EffectiveCubic/RingNeighbors.lean#L12) | Via II 8.1 · `CodeGraph.siteAt_mark` `CodeGraph.mem_ringNeighbors` `CodeGraph.mem_contacts` |
| [ShortReach](../Theoretical/Inverse/EffectiveCubic/ShortReach.lean#L12) | II 8.1 · `CodeGraph.mem_shortWalks` |
| [PaymentDates](../Theoretical/Inverse/EffectiveDates/PaymentDates.lean#L12) | II 32.1 · `Counter.printed_forever` `Counter.nextDate_spec`<br>Via II 32.1 · `Counter.nextDate_start`<br>II 32.1 · `Counter.timestamp_eq`<br>P392 · `Counter.timestamp_strictMono` |
| [PaymentDifference](../Theoretical/Inverse/EffectiveDates/PaymentDifference.lean#L13) | Via II 32.1 · `Effective.rational_range`<br>II 32.1 · `Effective.payment_difference`<br>Via II 32.1 · `Effective.weighted_u` `Effective.weighted_v` |
| [TimestampRun](../Theoretical/Inverse/EffectiveDates/TimestampRun.lean#L14) | Via II 32.1 · `Counter.nextDate_run`<br>II 32.1 · `Counter.timestamp_run` |
| [ZeroGaps](../Theoretical/Inverse/EffectiveDates/ZeroGaps.lean#L11) | Via II 32.1 · `Effective.zero_payments`<br>II 32.1 · `Effective.weighted_u_zero` `Effective.weighted_v_zero` |
| [NumberedTransfer](../Theoretical/Inverse/EffectiveLayers/NumberedTransfer.lean#L13) | II 31.1 · `CodeGraph.triple_transfer` |
| [ChangeCount](../Theoretical/Inverse/EffectiveOrder/ChangeCount.lean#L9) | Via II 22.1 · `Short.runChanges_eq` `Short.runTree_eq` |
| [CodedRows](../Theoretical/Inverse/EffectiveOrder/CodedRows.lean#L10) | Via II 22.1 · `Short.averageTree_eq` `Short.rowCircuit_eq` `Short.circuits_eq` |
| [IndexSums](../Theoretical/Inverse/EffectiveOrder/IndexSums.lean#L9) | Via P264 · `Short.sum_indices`<br>Via II 14.2 · `Short.length_indices` |
| [FiniteStage](../Theoretical/Inverse/EffectivePrice/FiniteStage.lean#L18) | Via P381 · `Discount.stage_le` `Discount.exact_stage` |
| [Semicomputable](../Theoretical/Inverse/EffectivePrice/Semicomputable.lean#L16) | II 31.3 · `Discount.Tracks.upper` |
| [StageError](../Theoretical/Inverse/EffectivePrice/StageError.lean#L18) | P381 · `Discount.Tracks.upper_iff` |
| [StageSum](../Theoretical/Inverse/EffectivePrice/StageSum.lean#L17) | Via II 31.3 · `Discount.stage_sum` |
| [LocalComparison](../Theoretical/Inverse/EffectiveSharp/LocalComparison.lean#L12) | Via II 31.1 · `Compiler.SharpCode.arm_owner` `Compiler.SharpCode.rail_owner` `Compiler.SharpCode.rail_edge` `Compiler.SharpCode.through_eq` `Compiler.SharpCode.through_sound` `Compiler.SharpCode.inside_eq` `Compiler.SharpCode.blocked_eq` `Compiler.SharpCode.control_eq` `Compiler.SharpCode.data_eq` |
| [RecordedEquality](../Theoretical/Inverse/EffectiveSharp/RecordedEquality.lean#L9) | Via II 31.1 · `Compiler.SharpCode.tests_eq` `Compiler.SharpCode.name_eq` |
| [SharpArithmetic](../Theoretical/Inverse/EffectiveSharp/SharpArithmetic.lean#L11) | Via II 31.1 · `Compiler.SharpCode.named_iff` `Compiler.SharpCode.directed_iff` `Compiler.SharpCode.stamps_eq` `Compiler.SharpCode.ordered_iff` `Compiler.SharpCode.output_adj` |
| [InputAgreement](../Theoretical/Inverse/EffectiveSwitch/InputAgreement.lean#L15) | Via II 31.1 · `CodeGraph.retag_cut`<br>II 31.1 · `CodeGraph.Input.limiting_compiled` |
| [UnitAgreement](../Theoretical/Inverse/EffectiveSwitch/UnitAgreement.lean#L9) | Via II 31.1 · `CodeGraph.literal_eq` `CodeGraph.symbol_eq` `CodeGraph.suffix_eq`<br>II 31.1 · `CodeGraph.fixedRows_eq` |
| [ColumnBudget](../Theoretical/Inverse/Estimates/ColumnBudget.lean#L17) | II 17.1 · `Gauge.block_contraction` `Gauge.column_cost` |
| [GaugeAlgebra](../Theoretical/Inverse/Estimates/GaugeAlgebra.lean#L13) | Via II 16.1 · `Gauge.weight_add`<br>II 16.1 · `Gauge.Estimate.add`<br>Via II 16.1 · `Gauge.Estimate.resize`<br>II 16.1 · `Gauge.Estimate.enlarge` `Gauge.Estimate.smaller`<br>Via II 16.1 · `Gauge.scalar_rank`<br>II 16.1 · `Gauge.Estimate.scale` |
| [GaugeNorm](../Theoretical/Inverse/Estimates/GaugeNorm.lean#L15) | Via II 16.1 · `Gauge.hs_norm` `Gauge.hs_sum` `Gauge.hs_adjoint` `Gauge.hs_scalar` `Gauge.hs_add_bound` |
| [GaugePolar](../Theoretical/Inverse/Estimates/GaugePolar.lean#L18) | Via II 17.1 · `Gauge.unitary_bound`<br>Via P136 · `Gauge.inverse_bound`<br>Via II 16.1 · `Gauge.polar_factors`<br>II 16.1 · `Gauge.polar` |
| [GaugeProduct](../Theoretical/Inverse/Estimates/GaugeProduct.lean#L14) | Via II 16.1 · `Gauge.column_norm` `Gauge.hs_mul`<br>II 16.1 · `Gauge.Estimate.mul_left` `Gauge.Estimate.adjoint` `Gauge.Estimate.mul_right` |
| [GaugeRank](../Theoretical/Inverse/Estimates/GaugeRank.lean#L16) | Via II 16.1 · `Gauge.rank_gap`<br>II 16.1 · `Gauge.projection` |
| [GaugeSum](../Theoretical/Inverse/Estimates/GaugeSum.lean#L18) | Via II 17.1 · `Gauge.zero`<br>Via II 16.1 · `Gauge.Estimate.weaken`<br>Via II 17.1 · `Gauge.Estimate.neg` `Gauge.Estimate.rev` `Gauge.Estimate.change_product` `Gauge.uniform_sum` |
| [ClockPermutation](../Theoretical/Inverse/ExactClock/ClockPermutation.lean#L17) | Via P357 · `Clock.Curve.seven_matrices` |
| [ComplexCoin](../Theoretical/Inverse/ExactClock/ComplexCoin.lean#L14) | Via P357 · `Clock.Curve.parity_unitary` `Clock.Curve.parity_sum` `Clock.Curve.parity_difference` `Clock.Curve.parity_exchange` |
| [ComplexCompare](../Theoretical/Inverse/ExactClock/ComplexCompare.lean#L16) | P357 · `Clock.Curve.complex_comparison`<br>Via II 26.4 · `Clock.Curve.values_bound` |
| [DiagonalControls](../Theoretical/Inverse/ExactClock/DiagonalControls.lean#L18) | Via P357 · `Clock.Curve.lines_sub` `Clock.Curve.phases_defect` `Clock.Curve.lines_power` `Clock.Curve.read_phases` `Clock.Curve.follow_phases` |
| [ScalarPhase](../Theoretical/Inverse/ExactClock/ScalarPhase.lean#L15) | Via P357 · `Clock.Curve.phase_unit` `Clock.Curve.phase_defect` `Clock.Curve.radius_mem` `Clock.Curve.radius_p` `Clock.Curve.radius_q` `Clock.Curve.scalar_unitary` `Clock.Curve.phases_unitary` |
| [SiteShuffle](../Theoretical/Inverse/ExactClock/SiteShuffle.lean#L15) | Via P357 · `Clock.Curve.site_shuffle` |
| [LowerIncrement](../Theoretical/Inverse/ExactOrders/LowerIncrement.lean#L13) | II 26.1 · `Clock.Curve.fast_increment` `Clock.Curve.fast_increasing` |
| [ClosedParts](../Theoretical/Inverse/FactorComparison/ClosedParts.lean#L13) | Via P312 · `Tracial.FiniteFactor.same_limit` `Tracial.LimitTwo.projection`<br>Via II 20.2 · `Tracial.LimitTwo.partial_map` `Tracial.FiniteFactor.nonzero_range` |
| [IdealKernel](../Theoretical/Inverse/FactorComparison/IdealKernel.lean#L16) | Via II 20.2 · `Tracial.FiniteFactor.kernel_max` `Tracial.FiniteFactor.kernel_invariant` `Tracial.central_of_invariant` |
| [IncreasingParts](../Theoretical/Inverse/FactorComparison/IncreasingParts.lean#L15) | Via P312 · `Tracial.FiniteFactor.choose_part` `Tracial.FiniteFactor.growing_parts` `Tracial.FiniteFactor.limit_extension` `Tracial.FiniteFactor.maximal_part` |
| [IsometryExtensions](../Theoretical/Inverse/FactorComparison/IsometryExtensions.lean#L13) | Via P312 · `Tracial.projection_partial`<br>Via II 20.2 · `Tracial.PartialMap.adjoint` `Tracial.PartialMap.range_proj` `Tracial.PartialMap.source_proj` `Tracial.PartialMap.on_source` `Tracial.PartialMap.zero`<br>Via P312 · `Tracial.AgreesOnPart.self`<br>P312 · `Tracial.AgreesOnPart.zero`<br>Via P312 · `Tracial.AgreesOnPart.adjoint` `Tracial.AgreesOnPart.on_source` `Tracial.AgreesOnPart.compose_source` `Tracial.AgreesOnPart.trans`<br>Via II 20.2 · `Tracial.AgreesOnPart.add` |
| [IsometryTrace](../Theoretical/Inverse/FactorComparison/IsometryTrace.lean#L14) | Via II 20.2 · `Tracial.FiniteFactor.vanish` `Tracial.FiniteFactor.gram_kernel` `Tracial.FiniteFactor.partial_of_source`<br>Via P312 · `Tracial.FiniteFactor.partial_ball` `Tracial.FiniteFactor.partial_upper` `Tracial.AgreesOnPart.increase` `Tracial.AgreesOnPart.mono` `Tracial.AgreesOnPart.eq` |
| [NonzeroCorner](../Theoretical/Inverse/FactorComparison/NonzeroCorner.lean#L13) | Via II 20.2 · `Tracial.FiniteFactor.corner_nonzero` `Tracial.FiniteFactor.corner_part` |
| [NonzeroCut](../Theoretical/Inverse/FactorComparison/NonzeroCut.lean#L14) | Via II 20.2 · `Tracial.FiniteFactor.absolute` `Tracial.FiniteFactor.nonzero_cut` `Tracial.FiniteFactor.partial_piece` |
| [OrthogonalPieces](../Theoretical/Inverse/FactorComparison/OrthogonalPieces.lean#L13) | Via P321 · `Tracial.projection_join`<br>Via II 20.2 · `Tracial.PartialMap.join` `Tracial.PartialMap.left_orthogonal` `Tracial.PartialMap.right_orthogonal` |
| [ProjectionComparison](../Theoretical/Inverse/FactorComparison/ProjectionComparison.lean#L14) | Via II 20.2 · `Tracial.FiniteFactor.maximal_corner` `Tracial.FiniteFactor.comparison_dichotomy`<br>II 20.2 · `Tracial.FiniteFactor.compare_projections` |
| [ProjectionRemainders](../Theoretical/Inverse/FactorComparison/ProjectionRemainders.lean#L13) | Via II 20.2 · `Tracial.smaller_projection` `Tracial.residual_projection` `Tracial.residual_range` `Tracial.PartialMap.add_corner` |
| [FactorModel](../Theoretical/Inverse/FactorDimension/FactorModel.lean#L18) | II 21.1 · `Free.factor_model`<br>Via II 21.1 · `Free.factor_axis` |
| [FactorTrace](../Theoretical/Inverse/FactorDimension/FactorTrace.lean#L16) | Via II 21.1 · `Free.tr_pos` `Free.idem_trace` `Free.proj_le` |
| [InverseSlice](../Theoretical/Inverse/FactorDimension/InverseSlice.lean#L16) | Via II 21.1 · `Free.slice_le` `Free.CutAt.le` `Free.CutAt.same_trace` |
| [UnitBlock](../Theoretical/Inverse/FactorDimension/UnitBlock.lean#L18) | Via II 21.1 · `Free.single_injective` `Free.as_block` `Free.single_zero` `Free.single_adj` `Free.single_mul` `Free.single_proj` `Free.single_trace` |
| [UnitSupport](../Theoretical/Inverse/FactorDimension/UnitSupport.lean#L18) | Via II 21.1 · `Free.single_compare` `Free.single_cuts` |
| [ActionOrder](../Theoretical/Inverse/FactorNorm/ActionOrder.lean#L16) | Via II 20.3 · `Tracial.FiniteFactor.cone_trace` `Tracial.FiniteFactor.cone_cancel` `Tracial.FiniteFactor.actionStarOrdered` |
| [LeftActionBounds](../Theoretical/Inverse/FactorNorm/LeftActionBounds.lean#L14) | Via II 20.3 · `Tracial.FiniteFactor.leftNorm_le` `Tracial.FiniteFactor.leftNorm_ratios` `Tracial.FiniteFactor.length_one` `Tracial.FiniteFactor.length_le_leftNorm` `Tracial.FiniteFactor.leftNorm_nonneg` `Tracial.FiniteFactor.leftNorm_bound` `Tracial.FiniteFactor.leftNorm_ball` |
| [LeftActionLaws](../Theoretical/Inverse/FactorNorm/LeftActionLaws.lean#L13) | Via II 20.3 · `Tracial.FiniteFactor.leftNorm_zero` `Tracial.FiniteFactor.leftNorm_scale` `Tracial.FiniteFactor.leftNorm_neg` `Tracial.FiniteFactor.leftNorm_add`<br>Library · `Tracial.FiniteFactor.leftNorm_sub`<br>Via II 20.3 · `Tracial.FiniteFactor.leftNorm_mul` `Tracial.FiniteFactor.leftNorm_cstar` |
| [LeftRegularAlgebra](../Theoretical/Inverse/FactorNorm/LeftRegularAlgebra.lean#L14) | Via II 20.3 · `Tracial.FiniteFactor.operator_complete` `Tracial.FiniteFactor.norm_leftAlgebra` |
| [OperatorLimits](../Theoretical/Inverse/FactorNorm/OperatorLimits.lean#L14) | Via II 20.3 · `Tracial.FiniteFactor.bounded_limit` `Tracial.FiniteFactor.operator_limit` |
| [DiagonalCut](../Theoretical/Inverse/FiberSum/DiagonalCut.lean#L15) | Via II 22.1 · `Minimum.round_multiplier` |
| [FiberGram](../Theoretical/Inverse/FiberSum/FiberGram.lean#L15) | Via II 22.1 · `Minimum.sum_round` |
| [FiberSquares](../Theoretical/Inverse/FiberSum/FiberSquares.lean#L14) | Via II 22.1 · `Minimum.grid_norm` `Minimum.sum_error` |
| [HermitianCut](../Theoretical/Inverse/FiberSum/HermitianCut.lean#L16) | Via II 22.1 · `Minimum.hermitian_cut` |
| [SumRead](../Theoretical/Inverse/FiberSum/SumRead.lean#L16) | Via II 22.1 · `Minimum.rounded_product` `Minimum.sum_products` |
| [SwapRead](../Theoretical/Inverse/FiberSum/SwapRead.lean#L14) | Via P334 · `Minimum.swapped` `Minimum.swap_score` |
| [AssignRanks](../Theoretical/Inverse/FieldBalance/AssignRanks.lean#L14) | P149 · `Compiler.allocate_field_ranks` |
| [FieldBalance](../Theoretical/Inverse/FieldBalance/FieldBalance.lean#L18) | Via I 24.2 · `Compiler.balanced_field` |
| [FieldCoordinates](../Theoretical/Inverse/FieldBalance/FieldCoordinates.lean#L17) | Via I 24.2 · `Compiler.field_coordinates` |
| [FieldPartition](../Theoretical/Inverse/FieldBalance/FieldPartition.lean#L14) | P149 · `Compiler.fill_field_axes` `Compiler.trim_field_axes` |
| [LiftRemainder](../Theoretical/Inverse/FieldBalance/LiftRemainder.lean#L18) | Via I 24.2 · `Compiler.frame_bundle` |
| [LiftRepair](../Theoretical/Inverse/FieldBalance/LiftRepair.lean#L21) | Via I 24.2 · `Compiler.nested_repair` `Compiler.lifted_completion` `Compiler.strict_repair` |
| [StrictRepair](../Theoretical/Inverse/FieldBalance/StrictRepair.lean#L17) | Via I 24.2 · `Compiler.close_field_clique` |
| [Subrank](../Theoretical/Inverse/FieldBalance/Subrank.lean#L15) | P149 · `Compiler.take_field_rank` |
| [FieldRepeat](../Theoretical/Inverse/FieldCounts/FieldRepeat.lean#L21) | Via P297 · `Compiler.numerator_repeat`<br>Via P300 · `Compiler.field_numerator` `Compiler.field_score` |
| [FieldRows](../Theoretical/Inverse/FieldCounts/FieldRows.lean#L19) | Via P151 · `Compiler.scaled_total` `Compiler.scaled_mark`<br>Via I 24.2 · `Compiler.scaled_missing`<br>Via P151 · `Compiler.scaled_global_loss` |
| [ScaleCost](../Theoretical/Inverse/FieldCounts/ScaleCost.lean#L16) | Via P148 · `Compiler.scaled_payment`<br>Via I 24.2 · `Compiler.scaled_price` |
| [CanonicalBases](../Theoretical/Inverse/FieldFrames/CanonicalBases.lean#L19) | Via P300 · `Compiler.field_length` `Compiler.field_normalized` `Compiler.private_normalized` |
| [FieldAxes](../Theoretical/Inverse/FieldFrames/FieldAxes.lean#L17) | Via P297 · `Compiler.standard_entries`<br>Via P300 · `Compiler.spaces_entries` `Compiler.bases_entries`<br>P297 · `Compiler.private_field` |
| [FieldScript](../Theoretical/Inverse/FieldFrames/FieldScript.lean#L17) | Via P300 · `Compiler.bare_entries` `Compiler.product_entries` `Compiler.Row.trail_entries` `Compiler.Row.sign_entries` `Compiler.load_entries` `Compiler.script_entries` `Compiler.stack_entries` |
| [ResidualPlane](../Theoretical/Inverse/FieldFrames/ResidualPlane.lean#L15) | Via P300 · `Compiler.strict_part` `Compiler.planes_rank` |
| [FieldAverage](../Theoretical/Inverse/FieldList/FieldAverage.lean#L16) | Via I 21.1 · `Short.atom_entries`<br>Via II 18.3 · `Short.half_entries` `Short.tree_entries`<br>Via P297 · `Short.repeat_scalar_mul`<br>P297 · `Short.tree_repeat` `Short.field_midpoint` |
| [FieldLift](../Theoretical/Inverse/FieldList/FieldLift.lean#L15) | P297 · `Short.join_repeat` `Short.defects_repeat`<br>Via II 18.3 · `Short.equation_lift` |
| [FieldWord](../Theoretical/Inverse/FieldList/FieldWord.lean#L14) | Via II 18.3 · `Short.word_entries` `Short.chain_field` `Short.chains_field` |
| [ListLift](../Theoretical/Inverse/FieldList/ListLift.lean#L15) | Via II 18.3 · `Short.list_lift` `Short.lifted_price` |
| [TreeLift](../Theoretical/Inverse/FieldList/TreeLift.lean#L13) | Via II 18.3 · `Short.lift_tree` |
| [FieldRotation](../Theoretical/Inverse/FieldRead/FieldRotation.lean#L22) | Via I 24.2 · `Compiler.Decoded.reference_entries` `Compiler.Decoded.rotation_entries` `Compiler.fixed_field` |
| [StrictPolar](../Theoretical/Inverse/FieldRead/StrictPolar.lean#L19) | Via I 24.2 · `Compiler.polar_zero` `Compiler.middle_entries` `Compiler.read_field_ports` |
| [StrictPorts](../Theoretical/Inverse/FieldRead/StrictPorts.lean#L19) | Via I 24.2 · `Compiler.FieldBundle.middle_field` `Compiler.FieldBundle.reader` |
| [AtomicPath](../Theoretical/Inverse/FiniteControl/AtomicPath.lean#L17) | Via II 28.2 · `Counter.through_single` `Counter.keep_file` `Counter.branch` |
| [ClosedProgram](../Theoretical/Inverse/FiniteControl/ClosedProgram.lean#L16) | Via II 28.2 · `Counter.header` `Counter.footer` `Counter.closed_path` |
| [ConnectBlocks](../Theoretical/Inverse/FiniteControl/ConnectBlocks.lean#L16) | Via II 28.2 · `Counter.Journey.append` `Counter.Journey.lift` `Counter.Walk.lift` `Counter.Walk.append` |
| [LoopPath](../Theoretical/Inverse/FiniteControl/LoopPath.lean#L16) | Via II 28.2 · `Counter.through_exit` `Counter.through_next` |
| [MachineJourney](../Theoretical/Inverse/FiniteControl/MachineJourney.lean#L18) | Via II 28.2 · `Counter.Journey.simulate` `Counter.frame` |
| [OneInstruction](../Theoretical/Inverse/FiniteControl/OneInstruction.lean#L16) | Via II 28.2 · `Counter.single_step` `Counter.next_state` `Counter.here_label` |
| [SequencePath](../Theoretical/Inverse/FiniteControl/SequencePath.lean#L16) | Via II 28.2 · `Counter.Through.embed` `Counter.Through.serial` |
| [StructuredProgram](../Theoretical/Inverse/FiniteControl/StructuredProgram.lean#L14) | Via II 28.2 · `Counter.Exec.through` |
| [WindowFacts](../Theoretical/Inverse/FiniteControl/WindowFacts.lean#L16) | Via II 28.2 · `Counter.slice_start` `Counter.slice_end` `Counter.slice_get` |
| [DiagonalSampling](../Theoretical/Inverse/FiniteTrace/DiagonalSampling.lean#L14) | Via II 20.1 · `Tracial.diagonal_sampling` |
| [FilterRoom](../Theoretical/Inverse/FiniteTrace/FilterRoom.lean#L14) | Via II 20.1 · `Tracial.row_sampling` `Tracial.row_close` |
| [AmplifiedTables](../Theoretical/Inverse/Forms/AmplifiedTables.lean#L21) | Via P490 · `Payment.amplify_proj` `Compiler.amplified_clique`<br>P385 · `Compiler.amplified_entries`<br>Via III 15.1 · `Compiler.basis_at_rank` |
| [CommonGram](../Theoretical/Inverse/Forms/CommonGram.lean#L14) | Via I 24.1 · `Factor.repeat_rank`<br>III 13.1 · `Factor.common_amplification` |
| [FactorScalar](../Theoretical/Inverse/Forms/FactorScalar.lean#L15) | Via III 14.1 · `Factor.copies_pos`<br>Via P296 · `Factor.complex_scalar`<br>P291 · `Factor.gaussian_scalar` `Factor.rational_scalar`<br>Via P296 · `Factor.length_block` |
| [FormBasis](../Theoretical/Inverse/Forms/FormBasis.lean#L13) | I 24.1 · `Factor.full_form`<br>Via I 24.1 · `Factor.pullback_unit` `Factor.pullback_error` `Factor.push_unitary` |
| [GramFactor](../Theoretical/Inverse/Forms/GramFactor.lean#L15) | Via III 13.1 · `Factor.one_term`<br>III 13.1 · `Factor.gram_factor` |
| [GramFrame](../Theoretical/Inverse/Forms/GramFrame.lean#L13) | Via I 24.1 · `Factor.full_rows`<br>Via III 11.1 · `Factor.coisometry`<br>III 13.1 · `Factor.amplified_basis` |
| [RepeatMap](../Theoretical/Inverse/Forms/RepeatMap.lean#L14) | Via P472 · `Factor.repeat_entry` `Factor.repeat_mul` `Factor.repeat_star` `Factor.repeat_one` `Factor.repeat_field` `Factor.repeat_eq`<br>Via III 13.1 · `Factor.stack_rows` |
| [ColumnForm](../Theoretical/Inverse/FreeFrame/ColumnForm.lean#L16) | Via P333 · `Column.eval_first` `Column.eval_rest` `Column.eval_zero` `Column.eval_succ` `Column.parts` |
| [ColumnRange](../Theoretical/Inverse/FreeFrame/ColumnRange.lean#L18) | Via P333 · `Column.full_stack` `Column.block_norm` |
| [ColumnSplit](../Theoretical/Inverse/FreeFrame/ColumnSplit.lean#L15) | P333 · `Column.split` `Column.assemble` |
| [Flatten](../Theoretical/Inverse/FreeFrame/Flatten.lean#L13) | Via P333 · `Column.flat_inverse` `Column.blocks_inverse` `Column.flat_right` `Column.flat_gram` `Column.inclusion_gram` `Column.right_gram` |
| [OrbitOrder](../Theoretical/Inverse/FreeFrame/OrbitOrder.lean#L15) | Via P329 · `Orbit.mem_space` `Orbit.base_mem` `Orbit.index_count` `Orbit.space_finite`<br>P329 · `Orbit.space_bound` |
| [PartialUnitary](../Theoretical/Inverse/FreeFrame/PartialUnitary.lean#L17) | P329 · `Orbit.extend_unitary` `Orbit.extend_all` |
| [WordTransfer](../Theoretical/Inverse/FreeFrame/WordTransfer.lean#L18) | Via II 21.3 · `Orbit.transfer_poly`<br>P329 · `Orbit.compressed_words`<br>Via II 21.3 · `Orbit.carry_words` |
| [AcceptingRows](../Theoretical/Inverse/GamesInput/AcceptingRows.lean#L18) | Via II 31.3 · `Controller.zero_entry` `Controller.accepts` `Controller.change_field` |
| [MarkedSlots](../Theoretical/Inverse/GamesInput/MarkedSlots.lean#L19) | Via II 31.3 · `Controller.marked_sums` `Controller.marked_clashes` `Controller.marked_cost` |
| [ProbeScalar](../Theoretical/Inverse/GamesInput/ProbeScalar.lean#L20) | Via II 31.3 · `Controller.list_value` `Controller.tau_dyad` `Controller.checked_value` `Controller.marked_cert` |
| [SumCostRate](../Theoretical/Inverse/GamesInput/SumCostRate.lean#L14) | P375 · `Controller.game_charge` |
| [GaussianCoefficient](../Theoretical/Inverse/GaussianResidues/GaussianCoefficient.lean#L15) | II 24.2 · `Phase.gaussian_coefficient` |
| [GaussianEdge](../Theoretical/Inverse/GaussianResidues/GaussianEdge.lean#L15) | II 24.2 · `Phase.gaussian_top` `Phase.gaussian_poly_monic` `Phase.gaussian_poly_zero` |
| [GaussianExpansion](../Theoretical/Inverse/GaussianResidues/GaussianExpansion.lean#L15) | II 24.2 · `Phase.period_coefficient` |
| [GaussianPeriod](../Theoretical/Inverse/GaussianResidues/GaussianPeriod.lean#L15) | II 24.2 · `Phase.gaussian_block` `Phase.gaussian_blocks` |
| [GaussianStep](../Theoretical/Inverse/GaussianResidues/GaussianStep.lean#L17) | II 24.2 · `Phase.reduced_successor` `Phase.gaussian_step` |
| [EdgeAvoid](../Theoretical/Inverse/Girth/EdgeAvoid.lean#L13) | Via P232 · `Cubic.walk_cut` `Cubic.girth_all_returns` |
| [EscapeWalk](../Theoretical/Inverse/Girth/EscapeWalk.lean#L13) | Via P231 · `Cubic.first_cross` `Cubic.mono_walk` |
| [ReachCard](../Theoretical/Inverse/Girth/ReachCard.lean#L15) | Via II 8.1 · `Cubic.mem_near`<br>Via P231 · `Cubic.near_subset` `Cubic.near_card`<br>P231 · `Cubic.far_point` |
| [ReturnCycle](../Theoretical/Inverse/Girth/ReturnCycle.lean#L13) | Via P231 · `Cubic.return_bound`<br>Via P232 · `Cubic.girth_by_returns`<br>Via II 8.1 · `Cubic.new_edge_girth` |
| [SideEscape](../Theoretical/Inverse/Girth/SideEscape.lean#L15) | Via P232 · `Cubic.component_walk` `Cubic.component_return` |
| [SumGirth](../Theoretical/Inverse/Girth/SumGirth.lean#L13) | Via P232 · `Cubic.sum_wide` |
| [TrailCut](../Theoretical/Inverse/Girth/TrailCut.lean#L13) | Via P232 · `Cubic.cut_trail` `Cubic.cut_cycle` |
| [VertexCopies](../Theoretical/Inverse/Girth/VertexCopies.lean#L16) | Via P230 · `Cubic.layers_walk`<br>Via P232 · `Cubic.layers_wide` |
| [RatioEigenvalues](../Theoretical/Inverse/GramSupport/RatioEigenvalues.lean#L13) | Via II 18.1 · `Factor.onRange_zero` `Factor.range_factor`<br>II 18.1 · `Factor.onRange_value` |
| [RatioMatrix](../Theoretical/Inverse/GramSupport/RatioMatrix.lean#L14) | II 18.1 · `Factor.ratio_identity` `Factor.onRange_kernel` |
| [CommonRepeat](../Theoretical/Inverse/GraphMinimum/CommonRepeat.lean#L15) | Via II 22.1 · `Minimum.common_order` |
| [CountSame](../Theoretical/Inverse/GraphMinimum/CountSame.lean#L14) | P334 · `Minimum.rent_equal`<br>Via P334 · `Minimum.reflected_feasible` |
| [FlipProduct](../Theoretical/Inverse/GraphMinimum/FlipProduct.lean#L15) | Via P334 · `Minimum.half_transport` `Minimum.count_transport` |
| [MapEdges](../Theoretical/Inverse/GraphMinimum/MapEdges.lean#L15) | Via P334 · `Minimum.two_edges_eval` |
| [PairedCost](../Theoretical/Inverse/GraphMinimum/PairedCost.lean#L14) | P334 · `Minimum.paired_cost` |
| [PairedTerms](../Theoretical/Inverse/GraphMinimum/PairedTerms.lean#L14) | Via P334 · `Minimum.deficit_eval` `Minimum.multiplier_eval` |
| [ReflectedPair](../Theoretical/Inverse/GraphMinimum/ReflectedPair.lean#L15) | Via P335 · `Minimum.reflected_conjugate`<br>Via II 22.1 · `Minimum.zero_edges`<br>II 22.1 · `Minimum.rent_cases` `Minimum.rent_bound` |
| [BaseWeight](../Theoretical/Inverse/GraphScore/BaseWeight.lean#L16) | Via II 15.2 · `Compiler.cut_base` |
| [BillCount](../Theoretical/Inverse/GraphScore/BillCount.lean#L18) | P270 · `Compiler.reference_count` `Compiler.triangle_count`<br>Via II 15.2 · `Compiler.trial_count` `Compiler.core_count`<br>P273 · `Compiler.bill_count`<br>II 15.2 · `Compiler.bill_bound`<br>Via II 15.2 · `Compiler.amount_bound` `Compiler.light_size` |
| [NoLoops](../Theoretical/Inverse/GraphScore/NoLoops.lean#L16) | Via I 12.2 · `Compiler.Tests.no_loop`<br>Via II 15.2 · `Compiler.finish_no_loop` `Compiler.light_no_loop`<br>Via II 31.1 · `Compiler.sharp_no_loop` |
| [OccurrenceRanks](../Theoretical/Inverse/GraphScore/OccurrenceRanks.lean#L16) | Via II 15.2 · `Compiler.local_count`<br>Via P275 · `Compiler.occurrence_rank`<br>Via II 15.2 · `Compiler.occurrence_local`<br>Via II 17.3 · `Compiler.occurrence_full` |
| [Reduced](../Theoretical/Inverse/GraphScore/Reduced.lean#L16) | Via II 15.2 · `Compiler.cut_w` `Compiler.cut_t` `Compiler.cut_other` `Compiler.cut_fresh` `Compiler.cut_cases` |
| [SharpRanks](../Theoretical/Inverse/GraphScore/SharpRanks.lean#L20) | Via II 15.2 · `Compiler.sharp_size`<br>Via II 17.3 · `Compiler.sharp_rank`<br>II 17.3 · `Compiler.sharp_count` |
| [SimpleEdges](../Theoretical/Inverse/GraphScore/SimpleEdges.lean#L15) | Via III 19.1 · `Compiler.undirected_fits`<br>Via I 21.1 · `Compiler.undirected_optimum`<br>II 15.2 · `Compiler.light_simple`<br>Via II 17.4 · `Compiler.sharp_simple` |
| [SimpleReader](../Theoretical/Inverse/GraphScore/SimpleReader.lean#L18) | Via III 15.1 · `Compiler.prompt_ne` `Compiler.block_injective` `Compiler.reader_no_loop`<br>Via I 12.2 · `Compiler.rail_injective` `Compiler.Layout.classify` `Compiler.Layout.injective` `Compiler.Layout.no_loop` |
| [SpareWeight](../Theoretical/Inverse/GraphScore/SpareWeight.lean#L18) | Via II 15.2 · `Compiler.cut_unused` `Compiler.cut_block` `Compiler.cut_frame` |
| [EdgeRows](../Theoretical/Inverse/GraphWords/EdgeRows.lean#L18) | Via II 32.1 · `Counter.edge_list` `Counter.graph_membership` |
| [GraphPrinter](../Theoretical/Inverse/GraphWords/GraphPrinter.lean#L18) | II 32.1 · `Counter.graph_printer` |
| [GraphSpelling](../Theoretical/Inverse/GraphWords/GraphSpelling.lean#L17) | Via II 32.1 · `Counter.encode_graph` `Counter.graph_spelling` |
| [OneGraphReady](../Theoretical/Inverse/GraphWords/OneGraphReady.lean#L19) | Via II 32.1 · `Controller.OneSeries.numbered` `Controller.relabel_cubic` |
| [FrameCount](../Theoretical/Inverse/Grassmann/FrameCount.lean#L17) | Via II 24.2 · `Phase.frame_fiber`<br>P346 · `Phase.frames_count`<br>Via II 24.2 · `Phase.columns_count` |
| [GrassBounds](../Theoretical/Inverse/Grassmann/GrassBounds.lean#L13) | Via II 24.1 · `Phase.size_gt_one`<br>Via II 23.1 · `Phase.planes_positive`<br>Via II 24.1 · `Phase.planes_bound`<br>II 24.1 · `Phase.planes_upper`<br>P338 · `Phase.line_order` `Phase.lines_to_period`<br>Via II 23.1 · `Phase.period_copies` |
| [GrassCount](../Theoretical/Inverse/Grassmann/GrassCount.lean#L20) | Via II 24.1 · `Phase.count_planes` `Phase.grass_count`<br>Via II 24.2 · `Phase.field_factors`<br>Via P338 · `Phase.short_factors`<br>II 24.1 · `Phase.space_size` |
| [GrassFactors](../Theoretical/Inverse/Grassmann/GrassFactors.lean#L15) | Via II 24.2 · `Phase.columns_split` `Phase.reduced_pos`<br>Via II 24.1 · `Phase.reduced_upper`<br>Via II 24.2 · `Phase.cancel_columns`<br>Via II 24.1 · `Phase.read_gaussian` |
| [ApproximateSign](../Theoretical/Inverse/ImaginaryTrace/ApproximateSign.lean#L15) | Via I 21.1 · `Moment.rank_minus` `Moment.rank_difference`<br>Via II 20.5 · `Moment.sign_range` `Moment.sign_commutator` |
| [ChangeOfSign](../Theoretical/Inverse/ImaginaryTrace/ChangeOfSign.lean#L14) | Via II 20.5 · `Moment.conjugate_mul_matrix` `Moment.conjugate_table` `Moment.conjugate_eval` `Moment.orient_table` |
| [CropTable](../Theoretical/Inverse/ImaginaryTrace/CropTable.lean#L13) | Via II 20.5 · `Moment.cropped_table` |
| [CropUnitary](../Theoretical/Inverse/ImaginaryTrace/CropUnitary.lean#L14) | Via II 20.5 · `Moment.cropped_unitary` `Moment.phase_unitary` |
| [LossLimit](../Theoretical/Inverse/ImaginaryTrace/LossLimit.lean#L16) | Via II 20.5 · `Moment.orientation_loss_limit` `Moment.orientation_limit` |
| [ReadWitnesses](../Theoretical/Inverse/ImaginaryTrace/ReadWitnesses.lean#L13) | Via II 20.5 · `Moment.read_witnesses` |
| [ReadWords](../Theoretical/Inverse/ImaginaryTrace/ReadWords.lean#L14) | Via II 20.5 · `Moment.frame_star` `Moment.read_unit` `Moment.read_words` |
| [RelativeCost](../Theoretical/Inverse/ImaginaryTrace/RelativeCost.lean#L13) | Via II 20.5 · `Moment.relative_corner` `Moment.orient_cost`<br>II 20.5 · `Moment.exact_center`<br>Via II 20.5 · `Moment.occurrence_control` |
| [ReverseWords](../Theoretical/Inverse/ImaginaryTrace/ReverseWords.lean#L13) | Via II 20.5 · `Moment.polar_adjoint` `Moment.sum_intertwine` `Moment.product_intertwine` `Moment.word_intertwine` `Moment.rank_of_intertwining` |
| [ScalarParts](../Theoretical/Inverse/ImaginaryTrace/ScalarParts.lean#L16) | Via II 20.5 · `Moment.ring_component` `Moment.component_number` `Moment.factored_components` `Moment.factor_i` |
| [SignAtHalf](../Theoretical/Inverse/ImaginaryTrace/SignAtHalf.lean#L14) | Via II 20.5 · `Moment.large_sign` `Moment.sign_isometry` |
| [BoundedGraph](../Theoretical/Inverse/IndexedGraph/BoundedGraph.lean#L11) | Via II 32.1 · `Counter.stop_test` `Counter.first_stop` |
| [DecodeGraph](../Theoretical/Inverse/IndexedGraph/DecodeGraph.lean#L10) | II 32.1 · `Counter.graph_code`<br>Via II 32.1 · `Counter.graphAt_run` `Counter.graphAt_value` |
| [GraphUniform](../Theoretical/Inverse/IndexedGraph/GraphUniform.lean#L11) | II 32.1 · `Counter.graph_interpreter` |
| [IndexRestoration](../Theoretical/Inverse/IndexedGraph/IndexRestoration.lean#L10) | Via II 32.1 · `Counter.restore_index` `Counter.delay_index` |
| [InterpreterTime](../Theoretical/Inverse/IndexedGraph/InterpreterTime.lean#L10) | II 32.1 · `Counter.graph_execution` |
| [TranslatePrinter](../Theoretical/Inverse/IndexedGraph/TranslatePrinter.lean#L12) | Via II 32.1 · `Counter.graph_template` |
| [AlgebraicIntervals](../Theoretical/Inverse/InputCoverage/AlgebraicIntervals.lean#L13) | II 9.1 · `Isolator.interior_of_algebraic`<br>II 4.2 · `Isolator.algebraic_iff_defines` |
| [HeightRange](../Theoretical/Inverse/IntegerLevels/HeightRange.lean#L17) | Via P357 · `Clock.Curve.height_bounds` `Clock.Curve.height_exact` `Clock.Curve.height_large`<br>Via II 26.4 · `Clock.Curve.height_power` `Clock.Curve.parent_position` `Clock.Curve.parent_height` |
| [HeightStall](../Theoretical/Inverse/IntegerLevels/HeightStall.lean#L16) | P357 · `Clock.Curve.stall_depth`<br>Via II 26.4 · `Clock.Curve.fraction_mem` `Clock.Curve.position_mem` |
| [PhaseFraction](../Theoretical/Inverse/IntegerLevels/PhaseFraction.lean#L15) | P357 · `Clock.Curve.parent_rounding` `Clock.Curve.stall_rounding` |
| [PhaseParent](../Theoretical/Inverse/IntegerLevels/PhaseParent.lean#L14) | Via II 26.4 · `Clock.Curve.round_parent` |
| [WindowInterpolation](../Theoretical/Inverse/IntegerLevels/WindowInterpolation.lean#L15) | Via II 26.4 · `Clock.Curve.window_positive` `Clock.Curve.round_positive` `Clock.Curve.allowance_one` `Clock.Curve.round_rate` `Clock.Curve.point_mem`<br>II 26.4 · `Clock.Curve.parent_error`<br>Via P357 · `Clock.Curve.input_mem` `Clock.Curve.high_one`<br>Via II 26.4 · `Clock.Curve.low_error` |
| [RampBound](../Theoretical/Inverse/Interpolation/RampBound.lean#L13) | Via II 26.4 · `Clock.Curve.ramp_range`<br>Via P357 · `Clock.Curve.ramp_zero`<br>Via II 26.4 · `Clock.Curve.ramp_one` `Clock.Curve.ramp_slope` |
| [RampTransition](../Theoretical/Inverse/Interpolation/RampTransition.lean#L14) | Via II 26.4 · `Clock.Curve.ramp_weight` `Clock.Curve.shift_rate` |
| [ShiftEstimate](../Theoretical/Inverse/Interpolation/ShiftEstimate.lean#L14) | Via II 26.4 · `Clock.Curve.interpolate_mem`<br>II 26.4 · `Clock.Curve.interpolate_step`<br>Via II 26.4 · `Clock.Curve.ramp_error` |
| [ComposeWindow](../Theoretical/Inverse/Joining/ComposeWindow.lean#L17) | P233 · `Cubic.compose_window`<br>Via II 8.1 · `Cubic.window_value` |
| [HubConnect](../Theoretical/Inverse/Joining/HubConnect.lean#L19) | Via II 8.1 · `Cubic.fan_connected`<br>Via P230 · `Cubic.fan_assignment` `Cubic.fan_restrict` |
| [HubTransfer](../Theoretical/Inverse/Joining/HubTransfer.lean#L19) | P230 · `Cubic.fan_transfer` |
| [JoinedConnected](../Theoretical/Inverse/Joining/JoinedConnected.lean#L15) | P232 · `Cubic.join_connected` |
| [JoinedDegree](../Theoretical/Inverse/Joining/JoinedDegree.lean#L15) | P232 · `Cubic.joined_degree` |
| [JoinedScore](../Theoretical/Inverse/Joining/JoinedScore.lean#L20) | Via P232 · `Cubic.joined_rank` `Cubic.ports_rank` `Cubic.ports_bound` |
| [JoinedTable](../Theoretical/Inverse/Joining/JoinedTable.lean#L21) | Via P232 · `Cubic.at_base` `Cubic.at_socket` `Cubic.fill_ports` |
| [JoinedTransfer](../Theoretical/Inverse/Joining/JoinedTransfer.lean#L19) | P232 · `Cubic.ports_transfer` |
| [JoinedWide](../Theoretical/Inverse/Joining/JoinedWide.lean#L16) | Via P232 · `Cubic.port_exit`<br>P232 · `Cubic.join_wide` |
| [SocketDegree](../Theoretical/Inverse/Joining/SocketDegree.lean#L15) | Via P232 · `Cubic.socket_degree` |
| [CostScale](../Theoretical/Inverse/JointCosts/CostScale.lean#L17) | Via II 26.5 · `Joint.exponent_eq` `Joint.power_test` `Joint.scaled_power` `Joint.one_log`<br>Via II 24.3 · `Joint.height_test` |
| [DyadicCosts](../Theoretical/Inverse/JointCosts/DyadicCosts.lean#L16) | Via II 10.2 · `Joint.choose_loss`<br>Via II 9.1 · `Joint.loss_later`<br>Via II 10.2 · `Joint.lower_target`<br>Via II 9.1 · `Joint.strict_approx` |
| [ProgramWindows](../Theoretical/Inverse/JointCosts/ProgramWindows.lean#L17) | Via II 31.1 · `Joint.compiled_cap` `Joint.compiled_upper`<br>Via II 10.2 · `Joint.compiled_lower` |
| [SmallWindows](../Theoretical/Inverse/JointCosts/SmallWindows.lean#L15) | Via III 18.4 · `Joint.small` `Joint.positive`<br>Via P362 · `Joint.scale_window`<br>Via II 26.5 · `Joint.divide_window`<br>Via II 9.1 · `Joint.loss_pos`<br>Via P235 · `Joint.loss_twice`<br>Via II 9.1 · `Joint.loss_eq` `Joint.dyadic` |
| [TailGrowth](../Theoretical/Inverse/JointCosts/TailGrowth.lean#L16) | Via II 24.3 · `Joint.log_cube` `Joint.phase_cost` |
| [AttachedRoutes](../Theoretical/Inverse/JointSlack/AttachedRoutes.lean#L15) | Via II 9.1 · `Joint.connected_star` |
| [IrrationalResidue](../Theoretical/Inverse/JointSlack/IrrationalResidue.lean#L15) | II 10.1 · `Joint.no_common_denominator` |
| [LogSandwich](../Theoretical/Inverse/JointSlack/LogSandwich.lean#L14) | Via II 9.1 · `Joint.log_inverse_tends` `Joint.nested_limit` |
| [NestedLogs](../Theoretical/Inverse/JointSlack/NestedLogs.lean#L14) | Via II 9.1 · `Joint.inverse_log_power`<br>II 9.1 · `Joint.nested_bounds` |
| [ScoreGrid](../Theoretical/Inverse/JointSlack/ScoreGrid.lean#L15) | Via II 10.1 · `Joint.denominator_lock` `Joint.denominator_reaches` |
| [SmallSlacks](../Theoretical/Inverse/JointSlack/SmallSlacks.lean#L13) | Via II 10.2 · `Joint.power_below_order` `Joint.tiny_below_inverse` |
| [EmitKernel](../Theoretical/Inverse/KernelDecision/EmitKernel.lean#L16) | Via P330 · `KernelDecision.emit_row` `KernelDecision.emit_path` `KernelDecision.emit_equation` `KernelDecision.emit_operators` `KernelDecision.emit_test` |
| [EmitLetters](../Theoretical/Inverse/KernelDecision/EmitLetters.lean#L19) | Via P330 · `KernelDecision.lookup_tail` `KernelDecision.lookup_run` `KernelDecision.get_run` `KernelDecision.bound_run` `KernelDecision.conditional` `KernelDecision.gate_run` `KernelDecision.wire_run` |
| [InvariantKernel](../Theoretical/Inverse/KernelDecision/InvariantKernel.lean#L17) | II 21.3 · `KernelDecision.span_kills` `KernelDecision.reducing_kernel` `KernelDecision.image_span` `KernelDecision.two_sided_kernel` |
| [KernelVectors](../Theoretical/Inverse/KernelDecision/KernelVectors.lean#L16) | Via II 21.3 · `KernelDecision.evaluate_system` `KernelDecision.vector_test` `KernelDecision.word_length` `KernelDecision.degree_bound` |
| [LetterCoding](../Theoretical/Inverse/KernelDecision/LetterCoding.lean#L15) | Via II 21.3 · `KernelDecision.lookup_onto` `KernelDecision.lookup_finite` `KernelDecision.spell_word` |
| [MatrixActions](../Theoretical/Inverse/KernelDecision/MatrixActions.lean#L16) | Via II 21.3 · `KernelDecision.compose_vec` `KernelDecision.identity_vec` `KernelDecision.realize_unitary` `KernelDecision.realize_operator` `KernelDecision.action_word` |
| [MatrixTest](../Theoretical/Inverse/KernelDecision/MatrixTest.lean#L15) | II 21.3 · `KernelDecision.unit_test` `KernelDecision.matrix_test` |
| [PathEquations](../Theoretical/Inverse/KernelDecision/PathEquations.lean#L15) | Via II 21.3 · `KernelDecision.check_path` `KernelDecision.scalar_value` `KernelDecision.row_value` `KernelDecision.check_row` |
| [PathInputs](../Theoretical/Inverse/KernelDecision/PathInputs.lean#L16) | Via II 21.3 · `KernelDecision.mat_zero` `KernelDecision.mat_one` `KernelDecision.step_matrix` `KernelDecision.read_witness` `KernelDecision.read_variables` `KernelDecision.read_wire` `KernelDecision.entries_independent` `KernelDecision.choose_nonzero` |
| [SystemCoding](../Theoretical/Inverse/KernelDecision/SystemCoding.lean#L15) | Via II 21.3 · `KernelDecision.spell_term` `KernelDecision.encode_system` |
| [DatedTail](../Theoretical/Inverse/KnownAmount/DatedTail.lean#L11) | II 32.1 · `Controller.OneSeries.after_date` |
| [JoinLabel](../Theoretical/Inverse/KnownAmount/JoinLabel.lean#L11) | II 28.1 · `CodeGraph.branch_value` |
| [SingleDirection](../Theoretical/Inverse/KnownAmount/SingleDirection.lean#L13) | II 28.2 · `Controller.expanded_once` `Controller.expanded_disjoint` |
| [AmplifyUnit](../Theoretical/Inverse/LayerPrice/AmplifyUnit.lean#L18) | Via P393 · `Controller.repeat_small` `Controller.InBox.mul`<br>Via II 32.1 · `Controller.InBox.adj` `Controller.InBox.of_unit`<br>Via P393 · `Controller.InBox.proj`<br>Via II 32.1 · `Controller.InBox.one`<br>Via II 31.3 · `Controller.InBox.zero`<br>Via P369 · `Controller.InBox.rep` |
| [CarryShift](../Theoretical/Inverse/LayerPrice/CarryShift.lean#L17) | P379 · `Controller.carry_shift` |
| [CarryStep](../Theoretical/Inverse/LayerPrice/CarryStep.lean#L16) | Via P379 · `Controller.fraction_bounds`<br>Via P369 · `Controller.drop_bit`<br>Via P379 · `Controller.fraction_next` `Controller.carry_step` |
| [CarryValue](../Theoretical/Inverse/LayerPrice/CarryValue.lean#L15) | Via P369 · `Controller.pay_copies` |
| [ChargeScalar](../Theoretical/Inverse/LayerPrice/ChargeScalar.lean#L16) | Via P369 · `Controller.complement` `Controller.layer_form` `Controller.layer_price` |
| [ChargeTrace](../Theoretical/Inverse/LayerPrice/ChargeTrace.lean#L15) | P379 · `Controller.Receipt.cost` `Controller.Receipt.bill_zero`<br>Via P369 · `Controller.pay_zero` |
| [SlotWeights](../Theoretical/Inverse/LayerPrice/SlotWeights.lean#L16) | Via P379 · `Controller.weights_slot` `Controller.mark_slot`<br>Via P369 · `Controller.weights_norm` `Controller.weights_field` |
| [WeightedField](../Theoretical/Inverse/LayerPrice/WeightedField.lean#L16) | Via P369 · `Controller.mark_box` `Controller.weights_commute` `Controller.weights_adj` `Controller.drop_proj` |
| [BasicErrors](../Theoretical/Inverse/LocalEstimates/BasicErrors.lean#L15) | Via P270 · `Gauge.Allowance.mono` `Gauge.small.weaken` `Gauge.small_zero`<br>Via P278 · `Gauge.small.add`<br>Via P139 · `Gauge.small.scale`<br>Via P146 · `Gauge.small.neg` |
| [Comparisons](../Theoretical/Inverse/LocalEstimates/Comparisons.lean#L18) | Via P140 · `Gauge.Permits.lower` `Gauge.Near.lower_rank`<br>Via P142 · `Gauge.small.proj`<br>Via I 28.1 · `Gauge.Near.rank_bound`<br>Via P142 · `Gauge.Near.nested` |
| [ErrorProducts](../Theoretical/Inverse/LocalEstimates/ErrorProducts.lean#L14) | Via P144 · `Gauge.small.adj`<br>Via P283 · `Gauge.small.left`<br>Via P130 · `Gauge.small.right`<br>Via P144 · `Gauge.Near.adj`<br>Via P283 · `Gauge.Near.left`<br>Via P130 · `Gauge.Near.right`<br>Via P138 · `Gauge.Near.mul` |
| [ErrorSums](../Theoretical/Inverse/LocalEstimates/ErrorSums.lean#L14) | Via P270 · `Gauge.Near.refl` `Gauge.Near.weak`<br>Via P146 · `Gauge.Near.rev`<br>Via P145 · `Gauge.Near.trans`<br>Via P137 · `Gauge.Near.add`<br>Via P139 · `Gauge.Near.scale`<br>Via P138 · `Gauge.Near.neg`<br>Via P147 · `Gauge.Near.sub`<br>Via P137 · `Gauge.Near.sum`<br>Via P285 · `Gauge.Near.at_zero`<br>Via P147 · `Gauge.small.near` |
| [LocalPolar](../Theoretical/Inverse/LocalEstimates/LocalPolar.lean#L16) | Via P143 · `Gauge.local_polar`<br>Via P144 · `Gauge.scalar_cost`<br>Via P139 · `Gauge.half_norm`<br>Via P138 · `Gauge.contraction` |
| [SquareErrors](../Theoretical/Inverse/LocalEstimates/SquareErrors.lean#L16) | Via P285 · `Gauge.local_covers` `Gauge.Covers.reduce`<br>Via P278 · `Gauge.Covers.rank` `Gauge.Covers.energy` `Gauge.square_energy` `Gauge.Covers.op`<br>Via P147 · `Gauge.Covers.edge`<br>Via P278 · `Gauge.Covers.insert` |
| [MatchDegree](../Theoretical/Inverse/Matching/MatchDegree.lean#L16) | Via II 8.1 · `Cubic.Matching.unique` `Cubic.Matching.degree_three` `Cubic.unchanged_degree` `Cubic.Matching.degree_le` `Cubic.port_degree` |
| [MatchEdge](../Theoretical/Inverse/Matching/MatchEdge.lean#L15) | Via P231 · `Cubic.pair_eq`<br>Via II 8.1 · `Cubic.match_adj`<br>Via P231 · `Cubic.pair_edge`<br>Via II 8.1 · `Cubic.ring_le`<br>Via P231 · `Cubic.pair_mono` `Cubic.pair_insert` |
| [MatchInsert](../Theoretical/Inverse/Matching/MatchInsert.lean#L17) | Via II 8.1 · `Cubic.empty_matching` `Cubic.Matching.erase`<br>Via P231 · `Cubic.remove_edge`<br>Via II 8.1 · `Cubic.insert_injective` `Cubic.Matching.insert` |
| [MatchPerfect](../Theoretical/Inverse/Matching/MatchPerfect.lean#L16) | Via II 8.1 · `Cubic.missing_side` `Cubic.Matching.grow` `Cubic.large_matching` `Cubic.covered_side` |
| [MatchPort](../Theoretical/Inverse/Matching/MatchPort.lean#L15) | Via II 8.1 · `Cubic.matched_degree` `Cubic.chain_le` `Cubic.covered_ring` `Cubic.fill_degree` |
| [MatchSwitch](../Theoretical/Inverse/Matching/MatchSwitch.lean#L15) | Via II 8.1 · `Cubic.unused_after_erase` `Cubic.Matching.larger` `Cubic.Matching.exchange` |
| [NewDistance](../Theoretical/Inverse/Matching/NewDistance.lean#L16) | Via II 8.1 · `Cubic.far_neighbor`<br>Via P231 · `Cubic.far_first`<br>P231 · `Cubic.erase_distance` `Cubic.switch_distance` |
| [MatchCarry](../Theoretical/Inverse/Matchings/MatchCarry.lean#L16) | P217 · `Program.balance_identity` `Program.five_sites` |
| [MatchInput](../Theoretical/Inverse/Matchings/MatchInput.lean#L17) | Via II 4.2 · `Program.polynomial_rat` `Program.scalar_sign`<br>II 4.2 · `Program.rational_sites` |
| [MatchLift](../Theoretical/Inverse/Matchings/MatchLift.lean#L15) | Via II 4.2 · `Program.reflected_sites` `Program.ranks_of_sites` |
| [MatchPair](../Theoretical/Inverse/Matchings/MatchPair.lean#L14) | Via P217 · `Program.paired_sites` `Program.diagonal_sites` `Program.staggered_sites` |
| [MatchRemainder](../Theoretical/Inverse/Matchings/MatchRemainder.lean#L15) | Via P217 · `Program.bit_step`<br>P217 · `Program.carry_idempotent`<br>Via P217 · `Program.remainder_cycle` |
| [MatchScalar](../Theoretical/Inverse/Matchings/MatchScalar.lean#L14) | Via II 4.2 · `Program.sites_repeat` `Program.rational_defect` |
| [MatchSites](../Theoretical/Inverse/Matchings/MatchSites.lean#L15) | Via II 6.4 · `Program.sites_entry`<br>Via P227 · `Program.sites_coeff` `Program.sites_adjoint`<br>Via II 4.2 · `Program.sites_scalar`<br>Via P227 · `Program.sites_unitary`<br>Via II 4.2 · `Program.sites_projection`<br>P215 · `Program.reflected_defect` |
| [CoordinateModel](../Theoretical/Inverse/MatrixDiagrams/CoordinateModel.lean#L14) | Via II 20.3 · `RankRing.coordinate_model` |
| [DiagramRead](../Theoretical/Inverse/MatrixDiagrams/DiagramRead.lean#L14) | Via II 20.3 · `RankRing.equation_read` `RankRing.diagram_read` |
| [DirectedRank](../Theoretical/Inverse/MatrixDiagrams/DirectedRank.lean#L15) | Via II 20.3 · `RankRing.reduce_unitary` `RankRing.full_diagram` |
| [FiniteSupport](../Theoretical/Inverse/MatrixDiagrams/FiniteSupport.lean#L13) | Via II 20.3 · `RankRing.local_eval` `RankRing.name_retraction` |
| [GeneratedMap](../Theoretical/Inverse/MatrixDiagrams/GeneratedMap.lean#L15) | II 20.3 · `RankRing.generated_map` |
| [LawsRead](../Theoretical/Inverse/MatrixDiagrams/LawsRead.lean#L13) | Via II 20.3 · `RankRing.coordinate_law` |
| [MeanSymbols](../Theoretical/Inverse/MatrixDiagrams/MeanSymbols.lean#L15) | Via II 20.3 · `RankRing.scaled_midpoint` `RankRing.names_eval` |
| [ShrinkVars](../Theoretical/Inverse/MatrixDiagrams/ShrinkVars.lean#L14) | Via II 20.3 · `RankRing.restrict_hs` |
| [SmallPart](../Theoretical/Inverse/MatrixDiagrams/SmallPart.lean#L13) | Via II 20.3 · `RankRing.rank_sample` `RankRing.finite_part` |
| [TailTower](../Theoretical/Inverse/MatrixDiagrams/TailTower.lean#L13) | Via II 20.3 · `RankRing.tail_control` |
| [TraceVariables](../Theoretical/Inverse/MatrixDiagrams/TraceVariables.lean#L14) | Via II 20.3 · `RankRing.trace_variables` |
| [TransferNames](../Theoretical/Inverse/MatrixDiagrams/TransferNames.lean#L13) | Via II 20.3 · `RankRing.extend_rank` `RankRing.transfer_names` |
| [MatrixComparison](../Theoretical/Inverse/MatrixDimension/MatrixComparison.lean#L19) | Via II 28.1 · `Free.matrix_comparison` |
| [MatrixModel](../Theoretical/Inverse/MatrixDimension/MatrixModel.lean#L17) | Via II 28.1 · `Free.matrix_model`<br>Via II 21.1 · `Free.matrix_axis` |
| [MatrixRange](../Theoretical/Inverse/MatrixDimension/MatrixRange.lean#L19) | Via II 28.2 · `Free.matrix_proj`<br>Via II 28.1 · `Free.matrix_support`<br>Via II 21.2 · `Free.matrix_tr`<br>Via II 28.1 · `Free.matrix_faithful` |
| [AddFrame](../Theoretical/Inverse/MatrixSlots/AddFrame.lean#L14) | Via II 20.5 · `RankRing.enlargement_cost` |
| [AugmentRank](../Theoretical/Inverse/MatrixSlots/AugmentRank.lean#L14) | Via II 20.5 · `RankRing.enlarge` |
| [CellBounds](../Theoretical/Inverse/MatrixSlots/CellBounds.lean#L17) | Via II 20.5 · `RankRing.slot_contraction` |
| [CompareSlots](../Theoretical/Inverse/MatrixSlots/CompareSlots.lean#L13) | II 20.5 · `RankRing.slot_witness` |
| [CornerNorm](../Theoretical/Inverse/MatrixSlots/CornerNorm.lean#L14) | Via II 20.5 · `RankRing.slot_units` |
| [FixedEntry](../Theoretical/Inverse/MatrixSlots/FixedEntry.lean#L14) | Via II 20.5 · `RankRing.sign_reflect` `RankRing.self_reflect` |
| [PackRules](../Theoretical/Inverse/MatrixSlots/PackRules.lean#L14) | Via II 20.5 · `RankRing.pack_zone` `RankRing.pack_repeat` |
| [PackedGrid](../Theoretical/Inverse/MatrixSlots/PackedGrid.lean#L14) | Via II 20.5 · `RankRing.pack_def` `RankRing.pack_rank` `RankRing.pack_mul` `RankRing.pack_star` `RankRing.pack_proj` |
| [SafeRanks](../Theoretical/Inverse/MatrixSlots/SafeRanks.lean#L13) | Via II 20.5 · `RankRing.slot_floor` `RankRing.slot_quota` |
| [SlotBasis](../Theoretical/Inverse/MatrixSlots/SlotBasis.lean#L15) | Via II 20.5 · `RankRing.transport_equally` `RankRing.transport_into` |
| [SlotWitness](../Theoretical/Inverse/MatrixSlots/SlotWitness.lean#L14) | Via II 20.5 · `RankRing.install_slots` |
| [RectangularImages](../Theoretical/Inverse/MixedApproximation/RectangularImages.lean#L17) | II 20.3 · `RankRing.rectangular_rank_limit` `RankRing.unequal_scalars_full_rank` |
| [WordImages](../Theoretical/Inverse/MixedApproximation/WordImages.lean#L16) | Via II 20.3 · `RankRing.word_unitary` `RankRing.word_lift` `RankRing.algebraic_word_lift` |
| [AverageOrbit](../Theoretical/Inverse/MixedMoments/AverageOrbit.lean#L17) | Via II 20.5 · `Moment.power_conj` `Moment.power_conj_norm` `Moment.orbit_hermitian` `Moment.orbit_norm` `Moment.orbit_center` `Moment.uniform_orbit` |
| [BalancedWalk](../Theoretical/Inverse/MixedMoments/BalancedWalk.lean#L17) | Via II 20.5 · `Moment.choose_next` `Moment.walk` `Moment.bounded_cycle` |
| [MixedWriter](../Theoretical/Inverse/MixedMoments/MixedWriter.lean#L18) | Via II 20.5 · `Moment.pos_norm` `Moment.finite_writer` `Moment.uniform_length` |
| [MomentExpansion](../Theoretical/Inverse/MixedMoments/MomentExpansion.lean#L15) | Via II 20.5 · `Moment.shift_sum` `Moment.eval_sum` `Moment.eval_test` |
| [RankHalf](../Theoretical/Inverse/MixedMoments/RankHalf.lean#L15) | Via II 20.5 · `Moment.block_subadd`<br>II 20.5 · `Moment.sign_corner` |
| [RealUnitary](../Theoretical/Inverse/MixedMoments/RealUnitary.lean#L16) | Via II 20.5 · `Moment.real_unitary` |
| [SignCorner](../Theoretical/Inverse/MixedMoments/SignCorner.lean#L14) | Via II 20.5 · `Moment.star_scalar` `Moment.sign_projection` |
| [SpectralRotation](../Theoretical/Inverse/MixedMoments/SpectralRotation.lean#L17) | Via II 20.5 · `Moment.diagonal_norm` `Moment.rotate` `Moment.centered_rotation` |
| [ChainMean](../Theoretical/Inverse/MomentAverage/ChainMean.lean#L16) | Via P321 · `Tracial.FiniteFactor.chain_mean` |
| [FactorExpression](../Theoretical/Inverse/MomentAverage/FactorExpression.lean#L16) | Via II 20.5 · `Moment.ring_rename` `Moment.ring_sum`<br>II 20.5 · `Moment.ring_test` |
| [FactorMean](../Theoretical/Inverse/MomentAverage/FactorMean.lean#L15) | II 20.5 · `Tracial.FiniteFactor.mean_witness` |
| [FullOrbit](../Theoretical/Inverse/MomentAverage/FullOrbit.lean#L15) | Via P321 · `Tracial.TraceGrid.all_pieces` `Tracial.TraceGrid.level_sum` |
| [GridChain](../Theoretical/Inverse/MomentAverage/GridChain.lean#L16) | Via P321 · `Tracial.FiniteFactor.grid_chain` |
| [LinearRamps](../Theoretical/Inverse/MomentAverage/LinearRamps.lean#L17) | Via P321 · `Tracial.ramp_continuous` `Tracial.step_ramp` `Tracial.rampCut_pos` `Tracial.rampCut_first` `Tracial.rampCut_last` |
| [MeanBracket](../Theoretical/Inverse/MomentAverage/MeanBracket.lean#L17) | Via P321 · `Tracial.TraceGrid.mean_level` `Tracial.TraceGrid.trap` |
| [MeanOrder](../Theoretical/Inverse/MomentAverage/MeanOrder.lean#L18) | Via P321 · `Tracial.orbit_real` `Tracial.orbit_mono` `Tracial.orbit_unit` `Tracial.orbit_scale` `Tracial.orbit_add` `Tracial.orbit_sum` |
| [RampStep](../Theoretical/Inverse/MomentAverage/RampStep.lean#L15) | Via P321 · `Tracial.rampCut_step` |
| [RefineChain](../Theoretical/Inverse/MomentAverage/RefineChain.lean#L15) | Via P321 · `Tracial.FiniteFactor.trace_order` `Tracial.FiniteFactor.extend_chain` `Tracial.FiniteFactor.refine_chain` |
| [ShiftUnitary](../Theoretical/Inverse/MomentAverage/ShiftUnitary.lean#L15) | P321 · `Tracial.TraceGrid.shift_unitary` |
| [SlotComparison](../Theoretical/Inverse/MomentAverage/SlotComparison.lean#L17) | Via P321 · `Tracial.FiniteFactor.trace_proj_eq` `Tracial.FiniteFactor.projection_below`<br>P321 · `Tracial.FiniteFactor.projection_between`<br>Via P321 · `Tracial.FiniteFactor.equal_slots` |
| [SlotPieces](../Theoretical/Inverse/MomentAverage/SlotPieces.lean#L15) | Via P321 · `Tracial.TraceGrid.proj` `Tracial.TraceGrid.mass` `Tracial.TraceGrid.kills` `Tracial.TraceGrid.ortho` `Tracial.TraceGrid.total` |
| [SpectralBands](../Theoretical/Inverse/MomentAverage/SpectralBands.lean#L16) | Via P321 · `Tracial.FiniteFactor.kernel_order` `Tracial.FiniteFactor.ramp_order` |
| [SpectralMean](../Theoretical/Inverse/MomentAverage/SpectralMean.lean#L18) | P321 · `Tracial.FiniteFactor.orbit_bracket`<br>Via II 20.5 · `Tracial.FiniteFactor.orbit_trace` |
| [StepProjection](../Theoretical/Inverse/MomentAverage/StepProjection.lean#L15) | Via P321 · `Tracial.FiniteFactor.step_projection` |
| [TraceMeanBound](../Theoretical/Inverse/MomentAverage/TraceMeanBound.lean#L17) | Via II 20.5 · `Tracial.FiniteFactor.real_one` `Tracial.FiniteFactor.bracket_error` `Tracial.FiniteFactor.mean_error` |
| [UnitaryPart](../Theoretical/Inverse/MomentAverage/UnitaryPart.lean#L15) | Via II 20.5 · `Tracial.unitary_realizer` |
| [DifferenceLimit](../Theoretical/Inverse/Moving/DifferenceLimit.lean#L15) | Via II 26.1 · `Clock.Curve.pair_line` `Clock.Curve.pair_estimate` `Clock.Curve.limit_projection` |
| [DriftGap](../Theoretical/Inverse/Moving/DriftGap.lean#L14) | Via II 26.1 · `Clock.Curve.drift_positive` `Clock.Curve.gap_strict` `Clock.Curve.steep_base` `Clock.Curve.steep_pos` `Clock.Curve.gap_slope` `Clock.Curve.quotient_bounds` |
| [DriftPositive](../Theoretical/Inverse/Moving/DriftPositive.lean#L13) | Via II 26.3 · `Clock.Curve.below_pencil` `Clock.Curve.zero_compression` `Clock.Curve.large_read` |
| [IndexBarrier](../Theoretical/Inverse/Moving/IndexBarrier.lean#L13) | II 26.1 · `Clock.Curve.index_barrier`<br>Via II 26.3 · `Clock.Curve.same_eigenvalue` |
| [IndexContinuity](../Theoretical/Inverse/Moving/IndexContinuity.lean#L14) | Via II 26.1 · `Clock.Curve.value_gap` `Clock.Curve.line_hermitian` `Clock.Curve.line_continuous` `Clock.Curve.value_continuous` |
| [ProjectionMinimum](../Theoretical/Inverse/Moving/ProjectionMinimum.lean#L14) | Via II 12.1 · `Clock.Curve.projection_at`<br>Via II 26.1 · `Clock.Curve.projection_limit` `Clock.Curve.unit_subsequence` |
| [ScalarRoot](../Theoretical/Inverse/Moving/ScalarRoot.lean#L14) | Via II 26.3 · `Clock.Curve.root_below`<br>Via II 26.1 · `Clock.Curve.quotient_eq` `Clock.Curve.bend_eq` |
| [SecantBound](../Theoretical/Inverse/Moving/SecantBound.lean#L14) | Via II 26.1 · `Clock.Curve.weighted_bend`<br>Via P354 · `Clock.Curve.steep_room`<br>P354 · `Clock.Curve.steep_comparison` |
| [TangentError](../Theoretical/Inverse/Moving/TangentError.lean#L13) | Via P354 · `Clock.Curve.power_ratio_lower`<br>P354 · `Clock.Curve.power_error` `Clock.Curve.tangent_error` |
| [WeightedSecant](../Theoretical/Inverse/Moving/WeightedSecant.lean#L14) | Via II 26.1 · `Clock.Curve.excess_nonneg` `Clock.Curve.absorb_error` |
| [MovingCompression](../Theoretical/Inverse/MovingForms/MovingCompression.lean#L14) | Via II 26.1 · `Clock.Curve.remainder_bound` `Clock.Curve.drop_linear` `Clock.Curve.compression_norm` |
| [MovingConstant](../Theoretical/Inverse/MovingForms/MovingConstant.lean#L13) | II 26.1 · `Clock.Curve.compression_bound` |
| [MovingEnergy](../Theoretical/Inverse/MovingForms/MovingEnergy.lean#L14) | Via II 26.1 · `Clock.Curve.norm_square_order` `Clock.Curve.energy_bound` `Clock.Curve.residual_sign` `Clock.Curve.residual_energy` |
| [MovingFactors](../Theoretical/Inverse/MovingForms/MovingFactors.lean#L14) | Via II 26.1 · `Clock.Curve.fractional_power` `Clock.Curve.power_frame` `Clock.Curve.form_le_const`<br>Library · `Clock.Curve.form_positive`<br>Via II 26.1 · `Clock.Curve.form_norm` |
| [MovingForm](../Theoretical/Inverse/MovingForms/MovingForm.lean#L13) | Via II 26.1 · `Clock.Curve.gap_form` `Clock.Curve.spectral_factors` `Clock.Curve.moving_factors` |
| [MovingLower](../Theoretical/Inverse/MovingForms/MovingLower.lean#L15) | Via II 26.3 · `Clock.Curve.local_barrier` `Clock.Curve.lower_moving` |
| [MovingResidual](../Theoretical/Inverse/MovingForms/MovingResidual.lean#L15) | Via II 26.1 · `Clock.Curve.matrix_bound` `Clock.Curve.spin_bound`<br>Via II 26.3 · `Clock.Curve.pencil_line`<br>Via II 26.1 · `Clock.Curve.residual_projection` `Clock.Curve.spin_identity` `Clock.Curve.spin_from_error` |
| [MovingUpper](../Theoretical/Inverse/MovingForms/MovingUpper.lean#L16) | Via II 26.3 · `Clock.Curve.affine_order` `Clock.Curve.arc_ceiling` `Clock.Curve.affine_line` `Clock.Curve.upper_moving` |
| [ClockEval](../Theoretical/Inverse/Neutral/ClockEval.lean#L17) | Via P357 · `Clock.step_cast` `Clock.read_current` `Clock.read_following` `Clock.read_coin`<br>Via II 6.4 · `Clock.positive_defect` |
| [ClockForm](../Theoretical/Inverse/Neutral/ClockForm.lean#L16) | Via P227 · `Clock.quad_product` `Clock.quad_star`<br>Via P357 · `Clock.quad_sub`<br>Via II 26.4 · `Clock.quad_pair`<br>Via P227 · `Clock.quad_one`<br>P227 · `Clock.pair_unitary` |
| [ClockLower](../Theoretical/Inverse/Neutral/ClockLower.lean#L17) | Via II 6.4 · `Clock.count_vanish` `Clock.no_charge`<br>P227 · `Clock.residual_bound` |
| [ClockNorm](../Theoretical/Inverse/Neutral/ClockNorm.lean#L13) | P227 · `Clock.exchange_unitary`<br>Via P227 · `Clock.diag_anti` `Clock.quad_norm` |
| [ClockResidual](../Theoretical/Inverse/Neutral/ClockResidual.lean#L14) | Via P357 · `Clock.rotate_quad` `Clock.total_comparison`<br>Via II 26.4 · `Clock.comparison_value` `Clock.quad_inj` |
| [ClockUnitary](../Theoretical/Inverse/Neutral/ClockUnitary.lean#L14) | Via II 26.4 · `Clock.sum_diff` `Clock.turn_unitary` `Clock.rotate_unitary` |
| [NormalizedError](../Theoretical/Inverse/NormalizedReading/NormalizedError.lean#L15) | P276 · `Gauge.split_estimate` `Gauge.strict_estimate` `Gauge.mean_estimate`<br>II 16.1 · `Gauge.normalized_error`<br>Via II 16.1 · `Gauge.coefficient_estimate` |
| [WeightComparison](../Theoretical/Inverse/NormalizedReading/WeightComparison.lean#L13) | P276 · `Gauge.linear_weight` `Gauge.square_weight` |
| [LocalSquares](../Theoretical/Inverse/NumberField/LocalSquares.lean#L16) | II 18.1 · `Factor.SiegelFourSquares.including_zero` `Factor.local_squares`<br>Via II 18.1 · `Factor.correct_value` |
| [PolynomialGram](../Theoretical/Inverse/NumberField/PolynomialGram.lean#L14) | Via II 18.1 · `Factor.spectral_annihilator`<br>II 18.1 · `Factor.four_gram_squares` |
| [PositiveNumber](../Theoretical/Inverse/NumberField/PositiveNumber.lean#L18) | Via II 18.1 · `Factor.generator_root`<br>II 18.1 · `Factor.ratio_all`<br>Via II 18.1 · `Factor.spectral_field_values` |
| [RationalChar](../Theoretical/Inverse/NumberField/RationalChar.lean#L15) | Via II 18.1 · `Factor.gaussian_inclusion`<br>Via P293 · `Factor.char_coeff` `Factor.real_char_coeff`<br>P293 · `Factor.rational_charpoly` |
| [RationalRoot](../Theoretical/Inverse/NumberField/RationalRoot.lean#L15) | Via P293 · `Factor.char_root_iff` |
| [RationalSpectrum](../Theoretical/Inverse/NumberField/RationalSpectrum.lean#L14) | Via P293 · `Factor.gram_eigenvalue`<br>P293 · `Factor.gram_spectrum` |
| [RealEval](../Theoretical/Inverse/NumberField/RealEval.lean#L13) | Via II 18.1 · `Factor.entries_eval` `Factor.hermitian_eval` `Factor.diagonal_eval` |
| [SpectralSquares](../Theoretical/Inverse/NumberField/SpectralSquares.lean#L13) | Via II 18.1 · `Factor.price_congr`<br>II 18.1 · `Factor.simultaneous_squares` |
| [OrderedReserve](../Theoretical/Inverse/NumberedMinimum/OrderedReserve.lean#L13) | II 22.1 · `CodeGraph.ordered_write` |
| [PairingWords](../Theoretical/Inverse/NumberedMinimum/PairingWords.lean#L14) | II 22.1 · `CodeGraph.pairedRows_eq`<br>Via II 28.1 · `CodeGraph.relabel_value`<br>Via II 22.1 · `CodeGraph.addPoints_value` |
| [CostEval](../Theoretical/Inverse/Obstruction/CostEval.lean#L14) | Via P320 · `RankRing.gate_numerator` |
| [EdgeLoss](../Theoretical/Inverse/Obstruction/EdgeLoss.lean#L13) | P320 · `RankRing.compressed_cost` |
| [FinitePins](../Theoretical/Inverse/Obstruction/FinitePins.lean#L13) | Via II 20.3 · `RankRing.finite_quota` |
| [FloorQuota](../Theoretical/Inverse/Obstruction/FloorQuota.lean#L14) | Via II 20.3 · `RankRing.quota_share` |
| [GateEvalAt](../Theoretical/Inverse/Obstruction/GateEvalAt.lean#L14) | Via II 20.5 · `RankRing.zone_test` `RankRing.range_test` |
| [ListCharge](../Theoretical/Inverse/Obstruction/ListCharge.lean#L13) | P320 · `RankRing.total_coverage` |
| [PriceLead](../Theoretical/Inverse/Obstruction/PriceLead.lean#L14) | Via II 20.5 · `RankRing.coverage_ratio` |
| [RankCoverage](../Theoretical/Inverse/Obstruction/RankCoverage.lean#L15) | P320 · `RankRing.rounded_slots` |
| [RepeatProfile](../Theoretical/Inverse/Obstruction/RepeatProfile.lean#L14) | Via II 20.3 · `RankRing.arbitrarily_often` `RankRing.repeated_quota` |
| [RingEval](../Theoretical/Inverse/Obstruction/RingEval.lean#L13) | Via II 20.5 · `RankRing.difference_eval` `RankRing.midpoint_eval` |
| [SignEval](../Theoretical/Inverse/Obstruction/SignEval.lean#L13) | Via II 20.5 · `RankRing.sign_test` `RankRing.edge_test` |
| [SlotEval](../Theoretical/Inverse/Obstruction/SlotEval.lean#L14) | Via II 20.5 · `RankRing.sign_value` `RankRing.mean_value` `RankRing.slot_value` `RankRing.zone_value` |
| [SumEval](../Theoretical/Inverse/Obstruction/SumEval.lean#L13) | Via II 20.5 · `RankRing.addList_eval` `RankRing.addFamily_eval` |
| [ExactHeight](../Theoretical/Inverse/OrderWindow/ExactHeight.lean#L15) | Via P234 · `Joint.log_two_pos` `Joint.weight_at_power`<br>Via II 11.2 · `Joint.height_limit`<br>Via II 10.2 · `Joint.window_limit`<br>Via II 26.5 · `Joint.positive_interval`<br>Via II 10.2 · `Joint.widen` |
| [HalfOrder](../Theoretical/Inverse/OrderWindow/HalfOrder.lean#L15) | Via II 26.5 · `Joint.after_doubling` `Joint.window_halved` |
| [ProfileOrder](../Theoretical/Inverse/OrderWindow/ProfileOrder.lean#L16) | Via II 26.5 · `Joint.height_le_one` `Joint.depth_le_one` `Joint.window_le_one` `Joint.window_even` `Joint.profile_multiple` `Joint.profile_interval` `Joint.profile_small` |
| [TimePower](../Theoretical/Inverse/OrderWindow/TimePower.lean#L16) | Via P234 · `Joint.scaled_test`<br>Via II 11.2 · `Joint.time_exponent`<br>Via P234 · `Joint.height_iff`<br>Via II 11.2 · `Joint.depth_iff`<br>Via II 9.1 · `Joint.absorb_one` `Joint.grows` |
| [BlockCounts](../Theoretical/Inverse/Orders/BlockCounts.lean#L20) | Via II 19.3 · `Program.pair_rank`<br>Via P370 · `Program.witness_high` `Program.high_bound`<br>Via II 19.3 · `Program.pair_count`<br>Via P370 · `Program.repeated_count` |
| [BlockPrograms](../Theoretical/Inverse/Orders/BlockPrograms.lean#L15) | Via P357 · `Program.pair_one`<br>Via II 24.3 · `Program.Feasible.pair`<br>Via II 19.3 · `Program.pair_eval`<br>II 19.3 · `Program.pad_trace` `Program.pad_charge`<br>Via P306 · `Program.numerator_bound` |
| [Cover](../Theoretical/Inverse/Orders/Cover.lean#L17) | Via II 16.1 · `rank_add_bound`<br>Via I 21.1 · `rank_sum_bound`<br>P219 · `switch_loss`<br>Via II 5.1 · `switch_compensation`<br>P214 · `commutator_power` `cover_identity` `cover_rank` `word_rank`<br>Via II 5.3 · `inverse_letter_rank`<br>P214 · `polynomial_rank`<br>P220 · `switch_readout` |
| [EveryOrder](../Theoretical/Inverse/Orders/EveryOrder.lean#L15) | Via II 19.3 · `Program.copy_to`<br>II 19.3 · `Program.slow_copy`<br>P306 · `Program.pad_rate` |
| [Rate](../Theoretical/Inverse/Orders/Rate.lean#L11) | Via P225 · `Clock.capped_step` `Clock.crossing`<br>P225 · `Clock.crossing_power`<br>Via II 6.3 · `Clock.no_strict_crossing`<br>Via II 6.2 · `Clock.power_step`<br>Via II 6.4 · `Clock.power_progress` |
| [RationalMix](../Theoretical/Inverse/Orders/RationalMix.lean#L15) | Via II 23.2 · `Plateau.rational_fraction` `Plateau.mixture_dimension` `Plateau.mixture_ratio`<br>Via II 19.3 · `Plateau.amplify_trace` `Plateau.pair_trace`<br>Via II 23.2 · `Plateau.mixture_proj` `Plateau.mixture_score` `Plateau.mixture_overlap` |
| [Scalar](../Theoretical/Inverse/Orders/Scalar.lean#L17) | Via P291 · `rational_four_squares` `quaternion_block`<br>II 4.1 · `rational_scalar_block`<br>Via P217 · `rational_path_blocks` |
| [SlowIndex](../Theoretical/Inverse/Orders/SlowIndex.lean#L13) | Via P469 · `Program.slow_index` `Program.slow_repetition` |
| [ThresholdSequence](../Theoretical/Inverse/Orders/ThresholdSequence.lean#L18) | Via II 19.3 · `Program.near_price`<br>II 19.3 · `Program.limiting_sequence` |
| [FinalSigns](../Theoretical/Inverse/Paths/FinalSigns.lean#L20) | Via P272 · `Compiler.Row.sign_link`<br>Via P131 · `Compiler.Row.signs_unitary` `Compiler.Row.trail_unitary`<br>Via I 21.1 · `Compiler.Row.path_nonempty` `Compiler.Row.ends_nonempty`<br>P131 · `Compiler.Row.trail_iso` `Compiler.Row.sign_iso` |
| [LetterSigns](../Theoretical/Inverse/Paths/LetterSigns.lean#L20) | Via I 21.1 · `Compiler.sign_atom`<br>Via P284 · `Compiler.parity_mul`<br>Via P131 · `Compiler.sign_product`<br>Via I 21.1 · `Compiler.bare_unitary`<br>Via P131 · `Compiler.product_unitary`<br>Via I 21.1 · `Compiler.signed_unitary` |
| [PathSteps](../Theoretical/Inverse/Paths/PathSteps.lean#L18) | Via II 15.2 · `Compiler.Row.step_card`<br>P131 · `Compiler.Row.axis_injective`<br>Via P272 · `Compiler.Row.large` `Compiler.Row.nonzero` `Compiler.Row.rooted_injective`<br>Via P131 · `Compiler.Row.out_injective`<br>P272 · `Compiler.Row.parent`<br>Via P145 · `Compiler.Row.parent_position`<br>Via P131 · `Compiler.Row.count_path` `Compiler.Row.count_ends`<br>Via I 21.1 · `Compiler.Row.mem_path` `Compiler.Row.mem_ends` |
| [Products](../Theoretical/Inverse/Paths/Products.lean#L18) | Via P131 · `Compiler.Row.ends_product` `Compiler.Row.row_product`<br>P131 · `Compiler.Row.unscaled`<br>Via P131 · `Compiler.Row.inner`<br>Via P132 · `Compiler.Row.scale_bound` |
| [Trajectory](../Theoretical/Inverse/Paths/Trajectory.lean#L17) | Via P131 · `Compiler.on_site`<br>Via P284 · `Compiler.off_site`<br>Via P131 · `Compiler.Row.trail_at`<br>Via P284 · `Compiler.Row.trail_zero`<br>P131 · `Compiler.Row.trail_end`<br>Via P131 · `Compiler.Row.trail_off` `Compiler.Row.trail_prev`<br>P131 · `Compiler.Row.trail_step` `Compiler.Row.signs_at`<br>Via P284 · `Compiler.Row.signs_off` |
| [Bisect](../Theoretical/Inverse/PauliPairs/Bisect.lean#L14) | Via P253 · `Pauli.corner_square` `Pauli.cut_proj` `Pauli.trace_cancel` `Pauli.double_rank` `Pauli.cut_commute` |
| [Counting](../Theoretical/Inverse/PauliPairs/Counting.lean#L17) | P351 · `Pauli.commute_other` `Pauli.opposite`<br>P253 · `Pauli.divides_rank` `Pauli.divides_order` |
| [PairOrder](../Theoretical/Inverse/PauliPairs/PairOrder.lean#L16) | Via P351 · `Pauli.approximate_divisibility`<br>P351 · `Pauli.squared_divisibility` |
| [SpinRelations](../Theoretical/Inverse/PauliPairs/SpinRelations.lean#L16) | Via II 12.1 · `Pauli.generators_exact` `Pauli.pair_dimension` `Pauli.square_dimension` |
| [SpinSigns](../Theoretical/Inverse/PauliPairs/SpinSigns.lean#L17) | Via II 12.1 · `Pauli.diag_sign` `Pauli.move_sign` `Pauli.generators_sign` `Pauli.generators_entries` `Pauli.move_move` `Pauli.diag_diag` `Pauli.move_diag` |
| [SpinWords](../Theoretical/Inverse/PauliPairs/SpinWords.lean#L15) | Via II 25.1 · `Pauli.partner_symmetric` `Pauli.partner_self`<br>Via II 12.1 · `Pauli.toggle_twice` `Pauli.toggle_commute` `Pauli.bit_change` `Pauli.change_twice` `Pauli.change_iff` `Pauli.change_commute` `Pauli.move_apply` `Pauli.move_right` |
| [AtOne](../Theoretical/Inverse/Payment/AtOne.lean#L15) | Via P367 · `Payment.Closed.at_one` |
| [ChargeShift](../Theoretical/Inverse/Payment/ChargeShift.lean#L16) | Via II 28.2 · `Payment.shifts_nonneg` `Payment.clashes_nonneg` `Payment.Game.local_nonneg`<br>Via II 31.3 · `Payment.probe_cells` |
| [GamePrice](../Theoretical/Inverse/Payment/GamePrice.lean#L15) | Via II 32.2 · `Payment.closed_all`<br>Via II 28.2 · `Payment.Game.rejected` |
| [QuestionLoss](../Theoretical/Inverse/Payment/QuestionLoss.lean#L16) | Via II 28.2 · `Payment.Game.answer_total` `Payment.Game.total_rank` `Payment.Game.hole_charge` `Payment.Game.disjoint` `Payment.Game.clash_sum` |
| [RightProduct](../Theoretical/Inverse/Payment/RightProduct.lean#L16) | Via P367 · `Payment.support_product` `Payment.Closed.cut` |
| [ShiftCap](../Theoretical/Inverse/Payment/ShiftCap.lean#L16) | P367 · `Payment.shift_cap` |
| [ShiftPair](../Theoretical/Inverse/Payment/ShiftPair.lean#L15) | Via P367 · `Payment.carry_disjoint` `Payment.carry_family` |
| [ShiftRange](../Theoretical/Inverse/Payment/ShiftRange.lean#L16) | Via P367 · `Payment.power_left` `Payment.carry_left` `Payment.carry_rank` |
| [TrimAnswer](../Theoretical/Inverse/Payment/TrimAnswer.lean#L16) | Via P367 · `Payment.Closed.trim_one` |
| [TrimFamily](../Theoretical/Inverse/Payment/TrimFamily.lean#L15) | Via P367 · `Payment.Closed.trim` |
| [WeightedCut](../Theoretical/Inverse/Payment/WeightedCut.lean#L15) | Via P367 · `Payment.Closed.all_cuts` |
| [ExactCorrection](../Theoretical/Inverse/PaymentChecks/ExactCorrection.lean#L13) | Via II 28.1 · `Controller.support_rank_identity`<br>II 28.1 · `Controller.correction_identity` |
| [PrefixBounds](../Theoretical/Inverse/PaymentChecks/PrefixBounds.lean#L14) | P388 · `Discount.Weights.cut_upper`<br>Via P388 · `Discount.Weights.cut_common`<br>P388 · `Discount.Weights.cut_power` |
| [PrefixMultiple](../Theoretical/Inverse/PaymentChecks/PrefixMultiple.lean#L17) | Via II 31.3 · `Discount.Weights.term_divides`<br>P388 · `Discount.shorter_prefix` |
| [FirstWitness](../Theoretical/Inverse/PhaseBudget/FirstWitness.lean#L15) | Via II 23.1 · `Phase.window_cap` `Phase.least_order_spec` `Phase.witness_above_min` |
| [InverseWindow](../Theoretical/Inverse/PhaseBudget/InverseWindow.lean#L14) | Via II 23.1 · `Phase.inverse_window` `Phase.inverse_coefficient` |
| [LeastOrderRate](../Theoretical/Inverse/PhaseBudget/LeastOrderRate.lean#L15) | Via II 23.1 · `Phase.physical_log`<br>II 23.1 · `Phase.minimum_rate` |
| [OrderEscape](../Theoretical/Inverse/PhaseBudget/OrderEscape.lean#L15) | Via II 23.1 · `Phase.small_windows`<br>II 23.1 · `Phase.least_order_escape` |
| [PhaseWindowScale](../Theoretical/Inverse/PhaseBudget/PhaseWindowScale.lean#L14) | Via II 23.1 · `Phase.budget_log_tends` `Phase.double_log` `Phase.radius_tends` `Phase.budget_tends` `Phase.cubic_root` `Phase.radius_identity` |
| [RateScaling](../Theoretical/Inverse/PhaseBudget/RateScaling.lean#L14) | Via II 23.2 · `Phase.rate_at_least`<br>Via II 23.1 · `Phase.rate_half` `Phase.half_tends` |
| [WindowLimits](../Theoretical/Inverse/PhaseBudget/WindowLimits.lean#L14) | Via II 23.1 · `Phase.rate_quotient`<br>II 23.1 · `Phase.rate_equivalent` |
| [WindowRatio](../Theoretical/Inverse/PhaseBudget/WindowRatio.lean#L14) | Via II 23.1 · `Phase.log_of_radius` `Phase.normalized_rate` |
| [BulkLog](../Theoretical/Inverse/PhaseRates/BulkLog.lean#L14) | Via II 24.3 · `Phase.factor_pos` `Phase.log_comparison` `Phase.bulk_rate` |
| [PeriodLog](../Theoretical/Inverse/PhaseRates/PeriodLog.lean#L16) | Via II 24.3 · `Phase.budget_positive`<br>Via II 23.1 · `Phase.phase_upper`<br>Via II 24.3 · `Phase.within_budget` `Phase.period_weight` `Phase.budget_log` |
| [PrimeLog](../Theoretical/Inverse/PhaseRates/PrimeLog.lean#L13) | Via II 24.3 · `Phase.prime_log_eq` `Phase.small_log` `Phase.theta_room`<br>Via II 23.1 · `Phase.counting_bound` |
| [PrimeLoss](../Theoretical/Inverse/PhaseRates/PrimeLoss.lean#L13) | Via II 24.3 · `Phase.pool_spec` `Phase.pool_coprime` `Phase.lost_count` `Phase.log_remaining` |
| [PrimeScale](../Theoretical/Inverse/PhaseRates/PrimeScale.lean#L14) | Via II 24.3 · `Phase.time_tends` `Phase.cutoff_tends` `Phase.cutoff_bounds` `Phase.remaining_positive` `Phase.scaled_error` |
| [ShortBound](../Theoretical/Inverse/PhaseRates/ShortBound.lean#L13) | Via II 23.1 · `Phase.order_log` `Phase.period_product_le`<br>II 24.3 · `Phase.budget_square_rate` |
| [FinitePeriods](../Theoretical/Inverse/Phases/FinitePeriods.lean#L13) | Via II 23.1 · `Phase.period_unit` `Phase.period_totient`<br>Via II 24.2 · `Phase.period_pos`<br>Via II 24.3 · `Phase.period_le`<br>Via P338 · `Phase.period_congruence`<br>P338 · `Phase.period_element`<br>Via II 24.2 · `Phase.short_field` |
| [FrameMaps](../Theoretical/Inverse/Phases/FrameMaps.lean#L15) | Via P346 · `Phase.embed_injective` `Phase.transport_apply` `Phase.transport_mul`<br>Via II 24.1 · `Phase.transport_one`<br>Via P346 · `Phase.transport_scalar` |
| [GrassAction](../Theoretical/Inverse/Phases/GrassAction.lean#L17) | Via II 24.1 · `Phase.monomial_tables` `Phase.represented_action`<br>II 24.1 · `Phase.period_representation` |
| [MonomialAct](../Theoretical/Inverse/Phases/MonomialAct.lean#L16) | P346 · `Phase.planes_scalar`<br>Via II 24.1 · `Phase.planes_one`<br>P346 · `Phase.planes_mul` `Phase.planes_unitary` |
| [MonomialMatrix](../Theoretical/Inverse/Phases/MonomialMatrix.lean#L17) | Via II 24.1 · `Phase.monomial` |
| [PeriodClock](../Theoretical/Inverse/Phases/PeriodClock.lean#L16) | Via II 24.1 · `Phase.clock_size` `Phase.position_count`<br>Via P337 · `Phase.tone_pair` `Phase.shift_product` `Phase.shift_pair` `Phase.clock_forward` `Phase.clock_reverse` |
| [PeriodWord](../Theoretical/Inverse/Phases/PeriodWord.lean#L16) | Via P337 · `Phase.central_value`<br>Via II 24.1 · `Phase.central_action`<br>P337 · `Phase.period_word`<br>Via II 24.1 · `Phase.maps_word` `Phase.map_tables`<br>P338 · `Phase.period_tables`<br>Via II 24.1 · `Phase.linear_period` |
| [PlaneAction](../Theoretical/Inverse/Phases/PlaneAction.lean#L15) | Via P346 · `Phase.moved_one` `Phase.moved_mul` `Phase.moved_inj` `Phase.moved_fixed` |
| [RootsCharacter](../Theoretical/Inverse/Phases/RootsCharacter.lean#L13) | Via II 24.1 · `Phase.complex_unit` `Phase.faithful_character` `Phase.character_at` |
| [RetainedBlocks](../Theoretical/Inverse/PlateauOrders/RetainedBlocks.lean#L13) | II 23.2 · `Plateau.block_count`<br>Via II 23.2 · `Plateau.block_log` |
| [RoundedSlope](../Theoretical/Inverse/PlateauOrders/RoundedSlope.lean#L15) | II 23.2 · `Plateau.rounded_slope` |
| [WindowOrientation](../Theoretical/Inverse/PlateauOrders/WindowOrientation.lean#L16) | II 23.2 · `Plateau.overlap_hs`<br>II 19.1 · `Plateau.orientation_count`<br>Via II 19.1 · `Plateau.orientation_scores`<br>II 23.2 · `Plateau.orientation_spectrum`<br>II 19.1 · `Plateau.orientation_optimum` |
| [PortTable](../Theoretical/Inverse/Port/PortTable.lean#L22) | Via II 8.1 · `Cubic.odd_nonadjacent` `Cubic.port_assignment` `Cubic.port_cap` |
| [RingDegree](../Theoretical/Inverse/Port/RingDegree.lean#L13) | Via P230 · `Cubic.mark_surjective`<br>Via II 8.1 · `Cubic.ring_edge`<br>Via P230 · `Cubic.ring_two` `Cubic.ring_degree` |
| [TubeGirth](../Theoretical/Inverse/Port/TubeGirth.lean#L16) | Via P230 · `Cubic.crossing_chain` `Cubic.chain_wide`<br>Via II 8.1 · `Cubic.ring_wide` |
| [TubeIndex](../Theoretical/Inverse/Port/TubeIndex.lean#L13) | Via II 8.1 · `Cubic.mark_injective`<br>Via P230 · `Cubic.mark_le`<br>Via II 8.1 · `Cubic.left_injective`<br>Via P231 · `Cubic.right_injective`<br>Via II 8.1 · `Cubic.distinct_sides` `Cubic.site_cases`<br>Via P230 · `Cubic.odd_edges` `Cubic.walk_change`<br>Via II 8.1 · `Cubic.chain_connected` |
| [Cumulative](../Theoretical/Inverse/Potential/Cumulative.lean#L13) | Via II 26.2 · `Clock.Curve.lead_zero` `Clock.Curve.lead_next` `Clock.Curve.lead_total`<br>II 26.2 · `Clock.Curve.lead_bounds` |
| [LeadFraction](../Theoretical/Inverse/Potential/LeadFraction.lean#L13) | Via II 26.2 · `Clock.Curve.chord_input`<br>Via II 26.4 · `Clock.Curve.chord` |
| [OrbitSeries](../Theoretical/Inverse/Potential/OrbitSeries.lean#L15) | II 26.2 · `Clock.Curve.orbit_series` |
| [OrbitSums](../Theoretical/Inverse/Potential/OrbitSums.lean#L15) | II 26.2 · `Clock.Curve.first_orbit_sum` `Clock.Curve.second_orbit_sum` |
| [PotentialOrder](../Theoretical/Inverse/Potential/PotentialOrder.lean#L14) | Via II 26.2 · `Clock.Curve.tip`<br>Via P355 · `Clock.Curve.potential_line`<br>P355 · `Clock.Curve.potential_interval`<br>Via II 26.2 · `Clock.Curve.inverse_square_step` |
| [PotentialSlope](../Theoretical/Inverse/Potential/PotentialSlope.lean#L14) | Via II 26.2 · `Clock.Curve.potential_increase`<br>II 26.2 · `Clock.Curve.potential_drop` |
| [StepCharge](../Theoretical/Inverse/Potential/StepCharge.lean#L15) | Via P355 · `Clock.Curve.second_payment`<br>Via II 26.2 · `Clock.Curve.charge_nonneg`<br>P355 · `Clock.Curve.charge_bound`<br>Via II 26.2 · `Clock.Curve.charged_error` |
| [ClockSpeed](../Theoretical/Inverse/PowerLaw/ClockSpeed.lean#L13) | Via P355 · `Clock.Curve.pace_pos` `Clock.Curve.amplitude_speed` `Clock.Curve.floor_pos` `Clock.Curve.roof_pos` `Clock.Curve.amplitude_start` `Clock.Curve.amplitude_linear` |
| [LevelRates](../Theoretical/Inverse/PowerLaw/LevelRates.lean#L13) | Via II 26.5 · `Clock.Curve.depth_positive`<br>Via II 26.4 · `Clock.Curve.change_positive` `Clock.Curve.shift_positive`<br>Via II 26.5 · `Clock.Curve.depth_eq`<br>Via II 26.4 · `Clock.Curve.power_shift` `Clock.Curve.active_rates` |
| [LogFactor](../Theoretical/Inverse/PowerLaw/LogFactor.lean#L13) | Via II 26.5 · `Clock.Curve.height_positive`<br>Via II 26.4 · `Clock.Curve.log_split` `Clock.Curve.unscale` |
| [SlopeInverse](../Theoretical/Inverse/PowerLaw/SlopeInverse.lean#L14) | Via P355 · `Clock.Curve.m_positive`<br>Via II 26.5 · `Clock.Curve.m_gt`<br>Via P355 · `Clock.Curve.order_successor` `Clock.Curve.increment` `Clock.Curve.increment_factor` |
| [StepLinear](../Theoretical/Inverse/PowerLaw/StepLinear.lean#L14) | Via P355 · `Clock.Curve.m_product` `Clock.Curve.amplitude_inverse`<br>P355 · `Clock.Curve.site_rates`<br>Via II 26.4 · `Clock.Curve.ceiling_pos`<br>Via II 26.5 · `Clock.Curve.floorCoeff_pos`<br>Via II 26.4 · `Clock.Curve.cost_pos` `Clock.Curve.step_rates` `Clock.Curve.factor_rate` `Clock.Curve.variation_rate` |
| [Annihilator](../Theoretical/Inverse/PredualMetric/Annihilator.lean#L16) | P314 · `Tracial.annihilator_dense`<br>Via P314 · `Tracial.strong_dual_ext` |
| [BallEquality](../Theoretical/Inverse/PredualMetric/BallEquality.lean#L17) | II 20.3 · `Tracial.TracePairing.ball_iff` |
| [DenseOperators](../Theoretical/Inverse/PredualMetric/DenseOperators.lean#L14) | Via II 20.3 · `Tracial.TracePairing.dense_operators` |
| [DenseTraces](../Theoretical/Inverse/PredualMetric/DenseTraces.lean#L17) | Via II 20.3 · `Tracial.TracePairing.dense_traces` |
| [NormControls](../Theoretical/Inverse/PredualMetric/NormControls.lean#L18) | Via II 20.3 · `Tracial.TracePairing.ball`<br>Via P314 · `Tracial.TracePairing.upper` |
| [PairingRange](../Theoretical/Inverse/PredualMetric/PairingRange.lean#L14) | P314 · `Tracial.TracePairing.dense`<br>Via P314 · `Tracial.TracePairing.norming` `Tracial.TracePairing.dual_bound` |
| [PositiveExcess](../Theoretical/Inverse/PredualMetric/PositiveExcess.lean#L18) | Via II 20.3 · `Tracial.excess_squared` `Tracial.TracePairing.contracts_positive` |
| [PredualBounds](../Theoretical/Inverse/PredualMetric/PredualBounds.lean#L17) | P314 · `Tracial.TracePairing.bounds` |
| [TraceCoordinates](../Theoretical/Inverse/PredualMetric/TraceCoordinates.lean#L14) | P314 · `Tracial.trace_coordinates` |
| [TraceState](../Theoretical/Inverse/PredualMetric/TraceState.lean#L14) | Via P314 · `Tracial.TracePairing.variance` `Tracial.TracePairing.norm_trace` `Tracial.TracePairing.lower` |
| [AbsoluteCut](../Theoretical/Inverse/PredualNorm/AbsoluteCut.lean#L18) | Via P314 · `Tracial.absolute_product_norm` `Tracial.polar_cut` |
| [PolarEstimate](../Theoretical/Inverse/PredualNorm/PolarEstimate.lean#L17) | P314 · `Tracial.polar_approximation` |
| [PositiveTraceNorm](../Theoretical/Inverse/PredualNorm/PositiveTraceNorm.lean#L15) | Via II 20.3 · `Tracial.TracePairing.paired_real` `Tracial.TracePairing.positive_upper` `Tracial.TracePairing.positive_norm` |
| [TraceNormComparison](../Theoretical/Inverse/PredualNorm/TraceNormComparison.lean#L14) | Via II 20.3 · `Tracial.TracePairing.left_contraction` `Tracial.TracePairing.compare` |
| [UnitalBound](../Theoretical/Inverse/PredualNorm/UnitalBound.lean#L17) | Via II 20.3 · `Tracial.TracePairing.trace_bound` `Tracial.TracePairing.represent_bound` |
| [AllOmissions](../Theoretical/Inverse/PrimeBounds/AllOmissions.lean#L15) | II 24.3 · `Phase.common_product` |
| [BudgetMonotone](../Theoretical/Inverse/PrimeBounds/BudgetMonotone.lean#L16) | II 24.3 · `Phase.budget_mono` `Phase.square_log_bound` |
| [HigherPowers](../Theoretical/Inverse/PrimeBounds/HigherPowers.lean#L15) | II 23.1 · `Phase.higher_powers` `Phase.sharp_theta` |
| [OmitCharacteristic](../Theoretical/Inverse/PrimeBounds/OmitCharacteristic.lean#L16) | II 23.1 · `Phase.erase_characteristic` `Phase.prime_period_bound` |
| [PrimeThreshold](../Theoretical/Inverse/PrimeBounds/PrimeThreshold.lean#L15) | II 23.1 · `Phase.theta_half` `Phase.theta_double` `Phase.count_four` |
| [SingleBudget](../Theoretical/Inverse/PrimeBounds/SingleBudget.lean#L15) | II 23.1 · `Phase.single_budget` |
| [TwoOmissions](../Theoretical/Inverse/PrimeBounds/TwoOmissions.lean#L16) | II 24.3 · `Phase.omit_log` `Phase.omitted_pool` `Phase.drop_two` |
| [CalculateComp](../Theoretical/Inverse/PrimitiveCompiler/CalculateComp.lean#L17) | Via II 32.1 · `Counter.implements_comp` |
| [CalculateIndex](../Theoretical/Inverse/PrimitiveCompiler/CalculateIndex.lean#L18) | Via II 32.1 · `Counter.Loaded.keep` `Counter.Below.weaken` `Counter.Loaded.head` `Counter.Loaded.tail` `Counter.implements_zero` `Counter.implements_get` `Counter.implements_succ` |
| [LiftArguments](../Theoretical/Inverse/PrimitiveCompiler/LiftArguments.lean#L17) | Via II 32.1 · `Counter.calculate_list` |
| [OrdinaryComputable](../Theoretical/Inverse/PrimitiveCompiler/OrdinaryComputable.lean#L19) | Via II 32.1 · `Counter.sim_prim` `Counter.test_prim` `Counter.result_prim` `Counter.full_code` `Counter.first_time` |
| [PrimitiveBranch](../Theoretical/Inverse/PrimitiveCompiler/PrimitiveBranch.lean#L17) | Via II 32.1 · `Counter.iter_step` `Counter.recursion_nat` |
| [PrimitiveLoop](../Theoretical/Inverse/PrimitiveCompiler/PrimitiveLoop.lean#L18) | Via II 32.1 · `Counter.iter_loop` `Counter.implements_prec` |
| [PrimitiveRecursion](../Theoretical/Inverse/PrimitiveCompiler/PrimitiveRecursion.lean#L18) | Via II 32.1 · `Counter.of_primitive` `Counter.of_primrec` |
| [ReachSearch](../Theoretical/Inverse/PrimitiveCompiler/ReachSearch.lean#L20) | Via II 32.1 · `Counter.below_extend` `Counter.load_extend` `Counter.search_time` |
| [UnaryBinary](../Theoretical/Inverse/PrimitiveCompiler/UnaryBinary.lean#L17) | Via II 32.1 · `Counter.unary` `Counter.binary` |
| [UseEvaluator](../Theoretical/Inverse/PrimitiveCompiler/UseEvaluator.lean#L18) | Via II 32.1 · `Counter.of_computable` |
| [VectorPorts](../Theoretical/Inverse/PrimitiveCompiler/VectorPorts.lean#L17) | Via II 32.1 · `Counter.below_rec` `Counter.load_rec` `Counter.send_back` |
| [AppendTrace](../Theoretical/Inverse/PrintLanguage/AppendTrace.lean#L14) | Via II 31.3 · `Counter.scan_append` `Counter.report_append` `Counter.scan_letters` `Counter.report_letters` `Counter.erase_pauses` |
| [CommonWords](../Theoretical/Inverse/PrintLanguage/CommonWords.lean#L17) | Via II 31.3 · `Counter.compute_pairs` |
| [DigitString](../Theoretical/Inverse/PrintLanguage/DigitString.lean#L15) | Via II 31.3 · `Counter.scan_digits` `Counter.report_digits` |
| [DigitWords](../Theoretical/Inverse/PrintLanguage/DigitWords.lean#L17) | Via II 31.3 · `Counter.spell_append` `Counter.spell_range` |
| [EdgeWords](../Theoretical/Inverse/PrintLanguage/EdgeWords.lean#L17) | Via II 31.3 · `Counter.edge_words` |
| [PairedBits](../Theoretical/Inverse/PrintLanguage/PairedBits.lean#L17) | Via II 31.3 · `Counter.compute_two` `Counter.compute_three` `Counter.test_three` |
| [PhraseTrace](../Theoretical/Inverse/PrintLanguage/PhraseTrace.lean#L15) | Via II 31.3 · `Counter.report_all` `Counter.encodes_all` |
| [PostCount](../Theoretical/Inverse/PrintLanguage/PostCount.lean#L14) | Via II 31.3 · `Counter.count_posts` `Counter.count_requests` `Counter.report_requests` |
| [PushLabels](../Theoretical/Inverse/PrintLanguage/PushLabels.lean#L14) | Via II 31.3 · `Counter.scan_label` `Counter.report_label` `Counter.scan_labels` `Counter.report_labels` |
| [QuestionPhrase](../Theoretical/Inverse/PrintLanguage/QuestionPhrase.lean#L14) | Via II 31.3 · `Counter.sample_data` `Counter.sample_silent` |
| [ReadRequests](../Theoretical/Inverse/PrintLanguage/ReadRequests.lean#L17) | Via II 31.3 · `Counter.mem_offer` `Counter.read_requests` |
| [ReadSpelling](../Theoretical/Inverse/PrintLanguage/ReadSpelling.lean#L18) | Via II 31.3 · `Counter.Typed.spelling` |
| [RecursiveRanges](../Theoretical/Inverse/PrintLanguage/RecursiveRanges.lean#L16) | Via II 31.3 · `Counter.compute_range` `Counter.compute_repeat` |
| [RecursiveStrings](../Theoretical/Inverse/PrintLanguage/RecursiveStrings.lean#L17) | Via II 31.3 · `Counter.compute_digits` `Counter.compute_compose` |
| [RequestPhrase](../Theoretical/Inverse/PrintLanguage/RequestPhrase.lean#L14) | Via II 31.3 · `Counter.report_phrase` `Counter.count_phrase` |
| [RowComputable](../Theoretical/Inverse/PrintLanguage/RowComputable.lean#L18) | Via II 32.1 · `Counter.graph_computable` |
| [SilentDigits](../Theoretical/Inverse/PrintLanguage/SilentDigits.lean#L14) | Via II 31.3 · `Counter.silent` `Counter.move_x` `Counter.move_y` `Counter.move_z` `Counter.move_h` |
| [SquareWords](../Theoretical/Inverse/PrintLanguage/SquareWords.lean#L16) | Via II 31.3 · `Counter.compute_shifts` `Counter.compute_squares` `Counter.compute_edge` |
| [TestBlocks](../Theoretical/Inverse/PrintLanguage/TestBlocks.lean#L14) | Via II 31.3 · `Counter.mem_shifts` `Counter.mem_squares` `Counter.mem_pairs` |
| [TraceTape](../Theoretical/Inverse/PrintLanguage/TraceTape.lean#L18) | Via II 31.3 · `Counter.read_succ` `Counter.scan_tape` `Counter.report_succ` |
| [ClockBounds](../Theoretical/Inverse/PrintedWords/ClockBounds.lean#L17) | II 28.2 · `Counter.date_eq`<br>Via II 28.2 · `Counter.dates_inc`<br>II 28.2 · `Counter.date_width` `Counter.date_bounds` `Counter.date_separation` |
| [ClockRows](../Theoretical/Inverse/PrintedWords/ClockRows.lean#L17) | Via II 28.2 · `Counter.Stream.first` `Counter.Stream.last` `Counter.Stream.printed` |
| [EffectiveDates](../Theoretical/Inverse/PrintedWords/EffectiveDates.lean#L18) | Via II 32.1 · `Counter.dates_computable`<br>II 32.1 · `Counter.Typed.computable` |
| [FindMarker](../Theoretical/Inverse/PrintedWords/FindMarker.lean#L21) | Via II 32.1 · `Counter.find_marker` |
| [LayerRuns](../Theoretical/Inverse/PrintedWords/LayerRuns.lean#L17) | Via II 28.2 · `Counter.Stream.at_start` `Counter.Stream.tape` |
| [MarkSlices](../Theoretical/Inverse/PrintedWords/MarkSlices.lean#L17) | Via II 28.2 · `Counter.split_frame` `Counter.frame_start` `Counter.frame_middle` `Counter.frame_word` |
| [OrdinaryDate](../Theoretical/Inverse/PrintedWords/OrdinaryDate.lean#L17) | Via II 32.1 · `Counter.end_computable` |
| [StepRecursive](../Theoretical/Inverse/PrintedWords/StepRecursive.lean#L17) | Via II 32.1 · `Counter.active_rec` `Counter.register_rec` `Counter.step_rec` `Counter.state_rec` |
| [WordSchedule](../Theoretical/Inverse/PrintedWords/WordSchedule.lean#L17) | II 28.2 · `Counter.Stream.typed`<br>II 32.1 · `Counter.word_printer` |
| [ActEffect](../Theoretical/Inverse/Printer/ActEffect.lean#L17) | Via II 31.3 · `Controller.add_post` `Controller.load_change` `Controller.load_move` |
| [ExecCode](../Theoretical/Inverse/Printer/ExecCode.lean#L18) | Via II 31.3 · `Controller.walk_output` `Controller.computed_output`<br>Via P393 · `Controller.earned_output`<br>Via II 31.3 · `Controller.earned_choice` |
| [InitialCursor](../Theoretical/Inverse/Printer/InitialCursor.lean#L20) | Via II 31.3 · `Controller.load_initial` `Controller.mass_succ`<br>Via P393 · `Controller.add_to_avg` |
| [KeptCount](../Theoretical/Inverse/Printer/KeptCount.lean#L20) | Via P393 · `Controller.load_box` `Controller.Spelling.realizes` |
| [PrintRange](../Theoretical/Inverse/Printer/PrintRange.lean#L17) | Via P393 · `Controller.count_mono` `Controller.Spelling.count`<br>Via II 31.3 · `Controller.Spelling.testing`<br>Via P393 · `Controller.Spelling.inspect_or_skip` `Controller.Spelling.graph_output` |
| [ProbeState](../Theoretical/Inverse/Printer/ProbeState.lean#L17) | Via P393 · `Controller.fixed_defects` `Controller.in_core` `Controller.in_look` `Controller.in_answers` |
| [ReadTest](../Theoretical/Inverse/Printer/ReadTest.lean#L17) | Via II 31.3 · `Controller.load_check` `Controller.Printed.dated` |
| [SensorEval](../Theoretical/Inverse/Printer/SensorEval.lean#L19) | Via II 31.3 · `Controller.lens_sensor`<br>Via P393 · `Controller.InBox.pow`<br>Via II 32.1 · `Controller.InBox.mid` `Controller.InBox.lens`<br>Via P393 · `Controller.InBox.dyadic` |
| [SensorScalar](../Theoretical/Inverse/Printer/SensorScalar.lean#L15) | Via II 32.1 · `Controller.lens_fixed`<br>Via II 31.3 · `Controller.remove_mass` `Controller.request_question` |
| [BoundSpeed](../Theoretical/Inverse/Processor/BoundSpeed.lean#L17) | Via P374 · `Controller.pace_le` `Controller.pace_bounds`<br>Via II 31.3 · `Controller.speed_le` |
| [EmitRead](../Theoretical/Inverse/Processor/EmitRead.lean#L18) | Via P369 · `Controller.eval_formula` `Controller.eval_core` `Controller.eval_init` `Controller.eval_move`<br>Via P375 · `Controller.eval_test` `Controller.eval_reward` |
| [LastCharge](../Theoretical/Inverse/Processor/LastCharge.lean#L19) | Via P374 · `Controller.Costs.idle`<br>P375 · `Controller.Costs.payment` |
| [RationalPolar](../Theoretical/Inverse/Processor/RationalPolar.lean#L20) | II 31.3 · `Controller.repair_matrix`<br>II 28.1 · `Controller.repair_subring` |
| [RegisterRanks](../Theoretical/Inverse/Processor/RegisterRanks.lean#L16) | Via II 28.1 · `Controller.support_product`<br>Via P369 · `Controller.right_correct` `Controller.restore_core` |
| [Speed](../Theoretical/Inverse/Processor/Speed.lean#L16) | Via P369 · `Controller.look_ahead` `Controller.pay_expense` `Controller.compare_formula` |
| [StartBus](../Theoretical/Inverse/Processor/StartBus.lean#L18) | P369 · `Controller.Costs.initial` |
| [StepBus](../Theoretical/Inverse/Processor/StepBus.lean#L18) | P369 · `Controller.Costs.follow_segment`<br>Via P375 · `Controller.Costs.single_test` `Controller.Costs.earn` |
| [WitnessPolar](../Theoretical/Inverse/Processor/WitnessPolar.lean#L16) | II 32.1 · `Controller.repairs_top` |
| [JoinWord](../Theoretical/Inverse/ProcessorPath/JoinWord.lean#L20) | Via P369 · `Controller.Dated.path` |
| [PathBox](../Theoretical/Inverse/ProcessorPath/PathBox.lean#L18) | Via P369 · `Controller.Realizes.bus_boxes` `Controller.Realizes.paid` `Controller.exhibit_eq` |
| [PathStep](../Theoretical/Inverse/ProcessorPath/PathStep.lean#L16) | Via P369 · `Controller.Segment.advance` `Controller.Realizes.local_step` |
| [StartValues](../Theoretical/Inverse/ProcessorPath/StartValues.lean#L17) | Via P369 · `Controller.walk_core` `Controller.evidence_data` `Controller.Segment.pays` `Controller.Segment.unpaid` `Controller.Segment.seeded` |
| [LargeHeight](../Theoretical/Inverse/ProfileExamples/LargeHeight.lean#L14) | Via II 26.5 · `Joint.sparse_height` `Joint.sparse_profile` |
| [OddOrders](../Theoretical/Inverse/ProfileExamples/OddOrders.lean#L14) | Via II 26.5 · `Joint.odd_profile` `Joint.odd_unbounded` |
| [OrderFactors](../Theoretical/Inverse/ProfileExamples/OrderFactors.lean#L14) | Via II 26.5 · `Joint.sparse_valuation` `Joint.cubic_log_floor` |
| [PowerDepth](../Theoretical/Inverse/ProfileExamples/PowerDepth.lean#L14) | Via II 26.5 · `Joint.power_height` `Joint.power_profile` |
| [ArcBounds](../Theoretical/Inverse/Profiles/ArcBounds.lean#L16) | Via P352 · `Clock.Curve.arc_zero` `Clock.Curve.arc_one` `Clock.Curve.arc_continuous` `Clock.Curve.power_grow`<br>Via II 26.4 · `Clock.Curve.arc_grow`<br>Via P352 · `Clock.Curve.arc_strict` `Clock.Curve.site_spec`<br>Via II 26.4 · `Clock.Curve.site_mono` |
| [ArcConcavity](../Theoretical/Inverse/Profiles/ArcConcavity.lean#L14) | Via P352 · `Clock.Curve.arc_deriv` `Clock.Curve.speed_deriv` `Clock.Curve.speed_anti`<br>P352 · `Clock.Curve.arc_concave` |
| [ArcTangent](../Theoretical/Inverse/Profiles/ArcTangent.lean#L13) | Via II 26.3 · `Clock.Curve.concave_tangent` `Clock.Curve.arc_tangent` `Clock.Curve.speed_gt` |
| [ChordSlope](../Theoretical/Inverse/Profiles/ChordSlope.lean#L13) | Via II 26.1 · `Clock.Curve.power_secant` `Clock.Curve.inverted_slope` |
| [CostGrowth](../Theoretical/Inverse/Profiles/CostGrowth.lean#L13) | Via II 26.1 · `Clock.Curve.cap_spec` `Clock.Curve.cap_mono` `Clock.Curve.cap_eq` `Clock.Curve.cap_read` `Clock.Curve.cap_diff` |
| [CurveBounds](../Theoretical/Inverse/Profiles/CurveBounds.lean#L14) | Via II 26.1 · `Clock.Curve.b_pos`<br>Via P352 · `Clock.Curve.gamma_gt`<br>Via II 26.1 · `Clock.Curve.gamma_pos`<br>Via P355 · `Clock.Curve.delta_pos`<br>Via P352 · `Clock.Curve.delta_lt`<br>Via P355 · `Clock.Curve.gamma_delta`<br>Via II 26.1 · `Clock.Curve.b_small` `Clock.Curve.a_large` `Clock.Curve.a_pos` `Clock.Curve.c_pos` `Clock.Curve.b_gamma` `Clock.Curve.c_gamma` `Clock.Curve.slope_pos`<br>Via P352 · `Clock.Curve.curvature` |
| [FastStep](../Theoretical/Inverse/Profiles/FastStep.lean#L14) | Via II 26.1 · `Clock.Curve.fast_diff` `Clock.Curve.fast_mono`<br>Via II 26.2 · `Clock.Curve.fast_zero` `Clock.Curve.fast_interval` |
| [GainSlope](../Theoretical/Inverse/Profiles/GainSlope.lean#L13) | Via II 26.1 · `Clock.Curve.gain_diff` `Clock.Curve.excess_diff`<br>Via II 26.3 · `Clock.Curve.excess_mono` |
| [LineSlope](../Theoretical/Inverse/Profiles/LineSlope.lean#L13) | Via P352 · `Clock.Curve.ratio_one` `Clock.Curve.pow_lt`<br>P352 · `Clock.Curve.ratio_bounds`<br>Via II 26.2 · `Clock.Curve.ratio_pos`<br>Via P352 · `Clock.Curve.ratio_inverse`<br>P352 · `Clock.Curve.ratio_mono` |
| [ProfileValue](../Theoretical/Inverse/Profiles/ProfileValue.lean#L13) | Via II 26.3 · `Clock.Curve.arc_interval` `Clock.Curve.inverse_arc` `Clock.Curve.site_zero`<br>Via P355 · `Clock.Curve.site_one`<br>Via II 26.3 · `Clock.Curve.site_positive`<br>Via II 26.2 · `Clock.Curve.arc_bounds` `Clock.Curve.site_bounds` |
| [RatioBound](../Theoretical/Inverse/Profiles/RatioBound.lean#L13) | Via II 26.2 · `Clock.Curve.ratio_weighted` |
| [RatioExponent](../Theoretical/Inverse/Profiles/RatioExponent.lean#L15) | II 26.1 · `Clock.Curve.ratio_growth` |
| [SlowStep](../Theoretical/Inverse/Profiles/SlowStep.lean#L14) | Via II 26.3 · `Clock.Curve.slow_zero`<br>Via II 26.4 · `Clock.Curve.slow_diff`<br>Via II 26.3 · `Clock.Curve.slow_mono`<br>Via II 26.4 · `Clock.Curve.slow_interval`<br>P352 · `Clock.Curve.slow_concave` |
| [FixedProgram](../Theoretical/Inverse/Programs/FixedProgram.lean#L16) | II 14.1 · `Program.fixed_plateau` `Program.fixed_limit` |
| [HSModel](../Theoretical/Inverse/Programs/HSModel.lean#L15) | II 14.1 · `Program.HSModel.norm_limit`<br>Via II 14.1 · `Program.HSModel.zero_price` `Program.HSModel.limiting_eq` `Program.small_assignment`<br>II 14.1 · `Program.limiting_iff_model` |
| [ProgramEval](../Theoretical/Inverse/Programs/ProgramEval.lean#L15) | Via P227 · `Program.feasible_identity`<br>Via P261 · `Program.Feasible.norm`<br>P261 · `Program.eval_bound`<br>Via II 18.3 · `Program.eval_continuous`<br>Via II 14.1 · `Program.feasible_limit` `Program.compact_tuple` |
| [ProgramPrice](../Theoretical/Inverse/Programs/ProgramPrice.lean#L15) | P213 · `Program.price_attained`<br>Via II 22.1 · `Program.price_le`<br>Via II 6.4 · `Program.price_nonneg`<br>P213 · `Program.price_antitone`<br>Via II 6.4 · `Program.best_le`<br>Via II 22.3 · `Program.le_best`<br>Via II 6.4 · `Program.best_nonneg` `Program.best_antitone` `Program.best_le_limiting` `Program.limiting_le`<br>II 14.1 · `Program.varying_limit` |
| [SquareMinimum](../Theoretical/Inverse/Programs/SquareMinimum.lean#L14) | Via II 15.2 · `Program.square_continuous` `Program.complex_compact`<br>II 15.2 · `Program.square_minimum` |
| [TraceThreshold](../Theoretical/Inverse/Programs/TraceThreshold.lean#L14) | Via III 12.3 · `Program.hs_nonneg`<br>Via P261 · `Program.value_le_sq`<br>P261 · `Program.hs_threshold` `Program.eval_hs_upper` `Program.eval_hs_lower` |
| [WindowRank](../Theoretical/Inverse/Programs/WindowRank.lean#L14) | Via II 14.1 · `Program.moving_threshold` `Program.moving_numerator` |
| [TerminalRange](../Theoretical/Inverse/ProjectionRanges/TerminalRange.lean#L13) | Via II 21.2 · `Common.left_scale` `Common.embedded_rank`<br>II 21.2 · `Common.terminal_range` `Common.project_from_terminal_range` `Common.terminal_from_project_range`<br>Via II 21.2 · `Common.terminal_from_project` |
| [ClockError](../Theoretical/Inverse/Pullback/ClockError.lean#L19) | II 28.1 · `Controller.Law.deficit`<br>P377 · `Controller.Law.clock_step` |
| [ClockPropagation](../Theoretical/Inverse/Pullback/ClockPropagation.lean#L18) | II 28.1 · `Controller.Law.scan_comm` `Controller.Law.scan_size` |
| [EnergyBound](../Theoretical/Inverse/Pullback/EnergyBound.lean#L17) | Via P379 · `Controller.Metric.trace_cap`<br>Via P377 · `Controller.Metric.trace_error` |
| [EnergyCompare](../Theoretical/Inverse/Pullback/EnergyCompare.lean#L18) | Via P377 · `Controller.Metric.middle` `Controller.Metric.column` `Controller.Metric.row` |
| [EnergyCore](../Theoretical/Inverse/Pullback/EnergyCore.lean#L16) | Library · `Controller.energy_one`<br>Via II 28.1 · `Controller.energy_proj`<br>Via P377 · `Controller.energy_star`<br>Via II 28.1 · `Controller.energy_zero`<br>Via P377 · `Controller.Metric.energy_scale`<br>Via P379 · `Controller.Metric.plus` `Controller.Metric.adjoint` |
| [EnergyNorm](../Theoretical/Inverse/Pullback/EnergyNorm.lean#L15) | Via P377 · `Controller.Bound.one` `Controller.Bound.mul`<br>Via P369 · `Controller.Bound.iso`<br>Via II 28.1 · `Controller.Bound.mono`<br>Via P377 · `Controller.Bound.scale`<br>Via P379 · `Controller.Bound.add` `Controller.Bound.neg` |
| [EnergyRange](../Theoretical/Inverse/Pullback/EnergyRange.lean#L15) | Via II 28.1 · `Controller.energy_cut` `Controller.energy_split`<br>Via P377 · `Controller.Metric.compare`<br>Via II 28.1 · `Controller.Metric.missing` |
| [PullConstant](../Theoretical/Inverse/Pullback/PullConstant.lean#L16) | Via P377 · `Controller.growth_one`<br>Via P373 · `Controller.growth_step` `Controller.growth_two`<br>P373 · `Controller.Law.read_one` `Controller.Law.read_mul` |
| [PullEnergy](../Theoretical/Inverse/Pullback/PullEnergy.lean#L18) | Via P377 · `Controller.Metric.column_cost`<br>P377 · `Controller.Law.head_energy` `Controller.Law.tail_energy` |
| [PullLetter](../Theoretical/Inverse/Pullback/PullLetter.lean#L16) | P373 · `Controller.intertwine` `Controller.Law.head_step` `Controller.Law.tail_step` |
| [PullMany](../Theoretical/Inverse/Pullback/PullMany.lean#L18) | Via P380 · `Controller.scan_zero`<br>Via P377 · `Controller.scan_step`<br>Via P373 · `Controller.read_step`<br>Via P377 · `Controller.scan_adj`<br>Via P373 · `Controller.read_adj` `Controller.read_add` `Controller.read_scale`<br>Via II 28.1 · `Controller.read_nil` `Controller.read_neg` `Controller.read_sub`<br>Via P373 · `Controller.read_close` |
| [PullProduct](../Theoretical/Inverse/Pullback/PullProduct.lean#L15) | Via II 28.1 · `Controller.pull_mul`<br>II 28.1 · `Controller.Law.head_mul` `Controller.Law.tail_mul` |
| [PullScalar](../Theoretical/Inverse/Pullback/PullScalar.lean#L20) | Via P369 · `Controller.perturb`<br>Via P373 · `Controller.Law.expression_commute` |
| [PullScale](../Theoretical/Inverse/Pullback/PullScale.lean#L17) | Via P377 · `Controller.Law.shift_head` `Controller.Law.shift_tail` `Controller.Law.discounted` `Controller.Law.discounted_adjoint` |
| [PullTrace](../Theoretical/Inverse/Pullback/PullTrace.lean#L17) | P377 · `Controller.Law.row_energy` `Controller.Law.energy_step` |
| [PullTree](../Theoretical/Inverse/Pullback/PullTree.lean#L19) | P373 · `Controller.Law.read_tree`<br>II 28.1 · `Controller.Law.read_test` |
| [PullWord](../Theoretical/Inverse/Pullback/PullWord.lean#L18) | Via P373 · `Controller.pull_add`<br>Via P377 · `Controller.pull_adj`<br>Via II 28.1 · `Controller.pull_zero`<br>Via P373 · `Controller.pull_scale` `Controller.pull_close`<br>Via P377 · `Controller.Acts.bound` |
| [TimeCommute](../Theoretical/Inverse/Pullback/TimeCommute.lean#L17) | II 28.1 · `Controller.Law.tail_commute`<br>Via P373 · `Controller.Law.pull_commute` |
| [TimeInverse](../Theoretical/Inverse/Pullback/TimeInverse.lean#L18) | Via II 28.1 · `Controller.Law.no_fixed` `Controller.Law.remove` `Controller.Law.cancel` |
| [TimeMix](../Theoretical/Inverse/Pullback/TimeMix.lean#L17) | P373 · `Controller.Law.start_left`<br>Via II 28.1 · `Controller.Law.advance_left`<br>II 28.1 · `Controller.Law.left_mix` `Controller.Law.right_mix` |
| [RectangularExtent](../Theoretical/Inverse/RankExtent/RectangularExtent.lean#L15) | P310 · `RankRing.rectangular_cap` `RankRing.full_row` |
| [ScalarImage](../Theoretical/Inverse/RankExtent/ScalarImage.lean#L13) | Via II 20.3 · `RankRing.scalars_preserve_star` |
| [BlockArithmetic](../Theoretical/Inverse/RankIdeal/BlockArithmetic.lean#L17) | Via II 20.2 · `RankRing.panel_image` `RankRing.panel_mul` `RankRing.panel_star`<br>Via II 20.5 · `RankRing.panel_one`<br>Via P313 · `RankRing.panel_copies` |
| [BlockInvariant](../Theoretical/Inverse/RankIdeal/BlockInvariant.lean#L16) | Via II 20.2 · `RankRing.count_order`<br>II 20.2 · `RankRing.count_invariant` |
| [BlockLimit](../Theoretical/Inverse/RankIdeal/BlockLimit.lean#L16) | Via II 20.2 · `RankRing.count_range` `RankRing.count_limit` `RankRing.count_diff` `RankRing.count_small` |
| [LiftMatrix](../Theoretical/Inverse/RankIdeal/LiftMatrix.lean#L18) | Via II 20.2 · `RankRing.lift_matrix`<br>Via II 20.3 · `RankRing.rk_image` `RankRing.rk_limit`<br>Via II 20.2 · `RankRing.reduce_matrix_star` |
| [Pointwise](../Theoretical/Inverse/RankIdeal/Pointwise.lean#L16) | Via III 12.3 · `RankRing.Tower.null_zero`<br>P310 · `RankRing.Tower.null.add` `RankRing.Tower.null.adjoint` `RankRing.Tower.null.left` `RankRing.Tower.null.right` |
| [RankIdeal](../Theoretical/Inverse/RankIdeal/RankIdeal.lean#L29) | Via II 20.5 · `RankRing.reduce_eq` `RankRing.reduce_zero` `RankRing.reduce_out` `RankRing.reduce_onto` |
| [RankLaws](../Theoretical/Inverse/RankIdeal/RankLaws.lean#L16) | Via P310 · `RankRing.rk_mul_left` `RankRing.rk_mul_right` |
| [RankRepetition](../Theoretical/Inverse/RankIdeal/RankRepetition.lean#L16) | Via P313 · `RankRing.rk_copies`<br>Via II 20.5 · `RankRing.rk_one`<br>Via II 20.2 · `RankRing.rk_zero` |
| [RankStar](../Theoretical/Inverse/RankIdeal/RankStar.lean#L16) | Via II 20.5 · `RankRing.reduce_star` |
| [StarBlocks](../Theoretical/Inverse/RankIdeal/StarBlocks.lean#L16) | II 20.2 · `RankRing.rk_gram` `RankRing.rk_range` |
| [AlgebraicFix](../Theoretical/Inverse/RankScalars/AlgebraicFix.lean#L14) | Via II 20.3 · `RankRing.algebraic_parts`<br>II 20.3 · `RankRing.algebraic_fixed` |
| [GramCancel](../Theoretical/Inverse/RankScalars/GramCancel.lean#L15) | Via P317 · `RankRing.stacked_rank` `RankRing.gram_cancel` `RankRing.gram_eq_zero` `RankRing.gram_kernel` `RankRing.scalar_kernel` |
| [ProductRoots](../Theoretical/Inverse/RankScalars/ProductRoots.lean#L15) | Via P317 · `RankRing.reduced_square` `RankRing.annihilated_by_roots`<br>P317 · `RankRing.real_algebraic_fixed` |
| [ScalarEigenvalue](../Theoretical/Inverse/RankScalars/ScalarEigenvalue.lean#L14) | Via P317 · `RankRing.nonreal_kernel` `RankRing.scalar_eigenvalue` |
| [ScalarOrder](../Theoretical/Inverse/RankScalars/ScalarOrder.lean#L14) | Via P317 · `RankRing.real_star` `RankRing.real_square` `RankRing.separated_kernel` `RankRing.distinct_kernel` |
| [CellDepth](../Theoretical/Inverse/RateClock/CellDepth.lean#L15) | Via II 27.1 · `Rates.radix_large` `Rates.cell_parent` `Rates.cell_inside` |
| [ChainError](../Theoretical/Inverse/RateClock/ChainError.lean#L14) | P360 · `Rates.chain_error`<br>Via P360 · `Rates.chain_descent` |
| [LadderBound](../Theoretical/Inverse/RateClock/LadderBound.lean#L14) | Via P360 · `Rates.row_feasible` `Rates.read_pos`<br>P360 · `Rates.stage_bound` |
| [LadderEval](../Theoretical/Inverse/RateClock/LadderEval.lean#L16) | Via P361 · `Rates.read_term`<br>Via P360 · `Rates.entry_eval`<br>Via P361 · `Rates.close_eval`<br>Via P360 · `Rates.stage_eval` |
| [PaddedListLaw](../Theoretical/Inverse/RateClock/PaddedListLaw.lean#L15) | Via P360 · `Rates.outer_step` `Rates.outer_window` |
| [PathExtract](../Theoretical/Inverse/RateClock/PathExtract.lean#L14) | Via II 27.1 · `Rates.Descent.steps` |
| [PathPrice](../Theoretical/Inverse/RateClock/PathPrice.lean#L15) | Via II 27.1 · `Rates.price_steps` |
| [RowsRead](../Theoretical/Inverse/RateClock/RowsRead.lean#L16) | P360 · `Rates.ladder_descent` |
| [ScalarForm](../Theoretical/Inverse/RateClock/ScalarForm.lean#L15) | Via P360 · `Rates.form_compare` |
| [RootAsymptotic](../Theoretical/Inverse/RateExample/RootAsymptotic.lean#L15) | Via II 27.1 · `Rates.root_log_preference` |
| [RootTolerance](../Theoretical/Inverse/RateExample/RootTolerance.lean#L15) | Via II 27.1 · `Rates.root_small` `Rates.root_power_preference` |
| [DepthPower](../Theoretical/Inverse/RateLaw/DepthPower.lean#L15) | Via II 27.1 · `Rates.fraction` `Rates.depth_power` `Rates.gauge_large` |
| [Distortion](../Theoretical/Inverse/RateLaw/Distortion.lean#L14) | Via P362 · `Rates.gauge_scale` `Rates.size_scale` `Rates.size_divide` |
| [FastBarrier](../Theoretical/Inverse/RateLaw/FastBarrier.lean#L15) | P360 · `Rates.Steps.fast` |
| [FastSignal](../Theoretical/Inverse/RateLaw/FastSignal.lean#L14) | P361 · `Rates.fast_signal`<br>Via II 27.1 · `Rates.signal_enough` |
| [FirstSignal](../Theoretical/Inverse/RateLaw/FirstSignal.lean#L16) | Via II 27.1 · `Rates.degree_pos` `Rates.ratio_range`<br>P361 · `Rates.first_signal` |
| [LinearBarrier](../Theoretical/Inverse/RateLaw/LinearBarrier.lean#L14) | P360 · `Rates.Steps.linear` |
| [LowerGauge](../Theoretical/Inverse/RateLaw/LowerGauge.lean#L14) | Via II 27.1 · `Rates.gauge_limit` |
| [PickLevel](../Theoretical/Inverse/RateLaw/PickLevel.lean#L14) | Via II 27.1 · `Rates.pick_level`<br>Via P362 · `Rates.pick_strict` |
| [PowerBarrier](../Theoretical/Inverse/RateLaw/PowerBarrier.lean#L14) | Via P360 · `Rates.barrier_zero` `Rates.barrier_positive` `Rates.barrier_anti` `Rates.barrier_step` |
| [TerminalBarriers](../Theoretical/Inverse/RateLaw/TerminalBarriers.lean#L15) | Via II 27.1 · `Rates.path_error`<br>Via P362 · `Rates.positive_price` |
| [CloseStages](../Theoretical/Inverse/RateWriter/CloseStages.lean#L16) | Via P361 · `Rates.close_bounds` |
| [EmitStages](../Theoretical/Inverse/RateWriter/EmitStages.lean#L15) | Via P361 · `Rates.emit_rows` |
| [ExactShuffle](../Theoretical/Inverse/RateWriter/ExactShuffle.lean#L16) | Via P361 · `Rates.realize_row` |
| [LadderWriter](../Theoretical/Inverse/RateWriter/LadderWriter.lean#L16) | P361 · `Rates.ladder_assignment` |
| [LayerValues](../Theoretical/Inverse/RateWriter/LayerValues.lean#L15) | Via P361 · `Rates.layer_low` `Rates.layer_high` `Rates.layer_parent` |
| [ParentValue](../Theoretical/Inverse/RateWriter/ParentValue.lean#L14) | Via P361 · `Rates.level_parent` |
| [RootSignal](../Theoretical/Inverse/RateWriter/RootSignal.lean#L14) | P361 · `Rates.signal_zero` `Rates.signal_next`<br>Via II 27.1 · `Rates.signal_range`<br>P361 · `Rates.signal_positive` |
| [ShiftOutput](../Theoretical/Inverse/RateWriter/ShiftOutput.lean#L15) | Via P361 · `Rates.stage_zero` |
| [SiteCode](../Theoretical/Inverse/RateWriter/SiteCode.lean#L14) | Via II 27.1 · `Rates.level_bounds`<br>P360 · `Rates.level_high` |
| [ApproxPart](../Theoretical/Inverse/RationalAnswers/ApproxPart.lean#L17) | Via II 31.2 · `Payment.family_limit` |
| [FillPart](../Theoretical/Inverse/RationalAnswers/FillPart.lean#L16) | Via II 31.2 · `Payment.complete_limit` |
| [JoinAnswers](../Theoretical/Inverse/RationalAnswers/JoinAnswers.lean#L17) | Via II 31.2 · `Payment.measurement_limit` |
| [PerturbColumns](../Theoretical/Inverse/RationalAnswers/PerturbColumns.lean#L16) | Via II 31.2 · `Payment.safe_star` `Payment.safe_gram` `Payment.avoid_proj` `Payment.avoid_left` `Payment.avoid_field` |
| [RationalJoint](../Theoretical/Inverse/RationalAnswers/RationalJoint.lean#L16) | Via II 31.2 · `Payment.eventually_unit` `Payment.avoid_limit` |
| [ReportPart](../Theoretical/Inverse/RationalAnswers/ReportPart.lean#L16) | Via II 31.2 · `Payment.Resolved.fixed` `Payment.Resolved.total` `Payment.Resolved.orth` `Payment.Resolved.insert` |
| [StartReal](../Theoretical/Inverse/RationalAnswers/StartReal.lean#L17) | Via II 18.3 · `Payment.double_one`<br>Via II 31.2 · `Payment.double_entries` `Payment.Perfect.doubled` `Payment.Measurements.question` |
| [PathBounds](../Theoretical/Inverse/RationalPath/PathBounds.lean#L14) | Via II 6.4 · `Clock.Trajectory.decrease` |
| [ScalarPath](../Theoretical/Inverse/RationalPath/ScalarPath.lean#L15) | Via P224 · `Clock.step_bounds` `Clock.read_bounds` |
| [SelectPath](../Theoretical/Inverse/RationalPath/SelectPath.lean#L13) | P224 · `Clock.trajectory` |
| [UpperRate](../Theoretical/Inverse/RationalPath/UpperRate.lean#L15) | Via II 6.4 · `Clock.ceil_control` `Clock.upper_rate` |
| [UpperSteps](../Theoretical/Inverse/RationalPath/UpperSteps.lean#L16) | Via II 6.4 · `Clock.exponent_bounds` `Clock.error_step` |
| [BlockExpansion](../Theoretical/Inverse/ReaderWriter/BlockExpansion.lean#L21) | Via II 21.1 · `Free.lift_zero` `Free.lift_add` `Free.lift_scale` `Free.lift_sum` `Free.lift_unit` |
| [CopyAdjoint](../Theoretical/Inverse/ReaderWriter/CopyAdjoint.lean#L21) | Via II 21.1 · `Free.lift_star` `Free.lift_port` |
| [CopyProduct](../Theoretical/Inverse/ReaderWriter/CopyProduct.lean#L20) | Via II 21.1 · `Free.Four.unit_prod` `Free.Four.column` `Free.Four.product` |
| [CopyProjection](../Theoretical/Inverse/ReaderWriter/CopyProjection.lean#L22) | Via II 21.1 · `Free.Four.project` `Free.Four.preserve` |
| [StandardUnits](../Theoretical/Inverse/ReaderWriter/StandardUnits.lean#L21) | Via II 21.1 · `Free.unit4_mul` `Free.unit4_zero` `Free.unit4_adj` `Free.axis4_proj` `Free.axis4_rank` `Free.axis4_map` `Free.axis4_row` |
| [TransferPanel](../Theoretical/Inverse/ReaderWriter/TransferPanel.lean#L20) | Via II 21.1 · `Free.make_four` |
| [ReadBoth](../Theoretical/Inverse/Readout/ReadBoth.lean#L27) | Via P283 · `Compiler.finish_control`<br>P283 · `Compiler.Accurate.read_value`<br>Via II 17.2 · `Compiler.Accurate.read_split`<br>P285 · `Compiler.Accurate.read_mean` |
| [RunError](../Theoretical/Inverse/Readout/RunError.lean#L19) | Via P284 · `Compiler.Row.accumulate` `Compiler.Row.run_error` |
| [SignDistance](../Theoretical/Inverse/Readout/SignDistance.lean#L24) | Via P284 · `Compiler.Accurate.sign_at`<br>P284 · `Compiler.Accurate.sign_blocks`<br>P146 · `Compiler.Accurate.sign_distance` |
| [TransportStep](../Theoretical/Inverse/Readout/TransportStep.lean#L25) | P130 · `Compiler.Accurate.copy_step`<br>Via P284 · `Compiler.Row.orient` `Compiler.Accurate.step` |
| [WordDistance](../Theoretical/Inverse/Readout/WordDistance.lean#L25) | P284 · `Compiler.Accurate.word_blocks`<br>P146 · `Compiler.Accurate.word_distance` |
| [BitValues](../Theoretical/Inverse/RealWeights/BitValues.lean#L14) | P257 · `Digit.reads_bits` |
| [FiniteRealSum](../Theoretical/Inverse/RealWeights/FiniteRealSum.lean#L14) | Via P257 · `Digit.extra_places` `Digit.finite_sum` `Digit.segment_measure` |
| [MaskSearch](../Theoretical/Inverse/RealWeights/MaskSearch.lean#L16) | Via P257 · `Digit.mask_sum` `Digit.check_list` `Digit.list_prefix` |
| [PrefixBits](../Theoretical/Inverse/RealWeights/PrefixBits.lean#L13) | Via P257 · `Digit.encode` `Digit.residual_at` |
| [PrefixCuts](../Theoretical/Inverse/RealWeights/PrefixCuts.lean#L15) | Via P257 · `Digit.lower_cut` `Digit.upper_cut`<br>P257 · `Digit.bits_read` |
| [SelectReal](../Theoretical/Inverse/RealWeights/SelectReal.lean#L14) | Via P257 · `Digit.mask` `Digit.chosen_measure` |
| [TermBounds](../Theoretical/Inverse/RealWeights/TermBounds.lean#L13) | Via P257 · `Digit.chosen_bounds` `Digit.summable_chosen`<br>P257 · `Digit.after_bit` `Digit.bit_distance` |
| [ThresholdTest](../Theoretical/Inverse/RealWeights/ThresholdTest.lean#L13) | Via P257 · `Digit.next_iff`<br>P257 · `Digit.check_prefix` |
| [DataDirections](../Theoretical/Inverse/Recovery/DataDirections.lean#L30) | P147 · `Compiler.Accurate.data_column` `Compiler.Accurate.recovered_rank` |
| [HighDirections](../Theoretical/Inverse/Recovery/HighDirections.lean#L16) | Via P147 · `Compiler.high_directions` `Compiler.two_leaks` |
| [PrivateComplement](../Theoretical/Inverse/Recovery/PrivateComplement.lean#L23) | Via P147 · `Compiler.reduced_complement`<br>P147 · `Compiler.private_complement` |
| [ReverseRank](../Theoretical/Inverse/Recovery/ReverseRank.lean#L17) | Via P147 · `Compiler.overlap_rank` `Compiler.separated_count` |
| [ScaleTest](../Theoretical/Inverse/Recovery/ScaleTest.lean#L18) | Via P283 · `Compiler.sqrt_card` `Compiler.Row.undo_scale` `Compiler.Row.scale_cost`<br>Via P147 · `Compiler.Row.scale_read`<br>Via P283 · `Compiler.Row.scale_near` |
| [TotalPrice](../Theoretical/Inverse/Recovery/TotalPrice.lean#L21) | Via P148 · `Compiler.paid_columns` `Compiler.data_price` |
| [Trimming](../Theoretical/Inverse/Recovery/Trimming.lean#L17) | Via P147 · `Compiler.trim_once` `Compiler.trim_both` `Compiler.separated` |
| [CornerSupports](../Theoretical/Inverse/Rectangular/CornerSupports.lean#L14) | Via II 20.2 · `RankRing.corner_supports` `RankRing.corner_cut` |
| [CornerTrace](../Theoretical/Inverse/Rectangular/CornerTrace.lean#L14) | Via II 20.2 · `RankRing.blocks_exist` `RankRing.corner_diagonal` `RankRing.lower_corner` `RankRing.upper_trace` `RankRing.lower_trace` |
| [RectangularComparison](../Theoretical/Inverse/Rectangular/RectangularComparison.lean#L15) | Via II 20.2 · `RankRing.corner_isometry` `RankRing.rectangular_compare`<br>II 20.2 · `RankRing.factorComparison` |
| [RectangularCuts](../Theoretical/Inverse/Rectangular/RectangularCuts.lean#L17) | Via II 20.2 · `RankRing.rectangular_support`<br>II 20.2 · `RankRing.normalSupportCuts` |
| [SquareSupports](../Theoretical/Inverse/Rectangular/SquareSupports.lean#L12) | Via II 20.2 · `Tracial.FiniteFactor.gram_fixes` `Tracial.FiniteFactor.square_supports` |
| [CommonColumnNorm](../Theoretical/Inverse/RectangularCuts/CommonColumnNorm.lean#L17) | P259 · `Program.column_model`<br>Via II 14.1 · `Program.same_gram_count`<br>Via P259 · `Program.same_gram_norm` `Program.right_subspace` |
| [CrossCorrection](../Theoretical/Inverse/RectangularCuts/CrossCorrection.lean#L14) | P259 · `Program.change_rows`<br>Via II 14.1 · `Program.column_bound` `Program.column_cut` |
| [ThresholdRules](../Theoretical/Inverse/RectangularCuts/ThresholdRules.lean#L13) | Via II 14.1 · `Program.column_left` `Program.column_right` `Program.column_scale` |
| [EvaluatePins](../Theoretical/Inverse/RectangularPins/EvaluatePins.lean#L16) | Via II 20.4 · `RankRing.map_pin_rows` `RankRing.test_evaluation` `RankRing.original_values` |
| [FillMatrix](../Theoretical/Inverse/RectangularPins/FillMatrix.lean#L13) | Via II 20.4 · `RankRing.pin_from_map` `RankRing.pin_from_entries` `RankRing.fill_pin` |
| [FourEntries](../Theoretical/Inverse/RectangularPins/FourEntries.lean#L17) | Via II 20.4 · `RankRing.four_are_unitary` `RankRing.four_entries` |
| [LowerProjection](../Theoretical/Inverse/RectangularPins/LowerProjection.lean#L17) | Via II 20.4 · `RankRing.mtrace_complement` `RankRing.mtrace_bound` `RankRing.mtrace_cyclic` |
| [PinCost](../Theoretical/Inverse/RectangularPins/PinCost.lean#L13) | II 20.4 · `RankRing.rectangular_cost` |
| [PinSource](../Theoretical/Inverse/RectangularPins/PinSource.lean#L20) | II 20.4 · `RankRing.pin_source` |
| [PinTolerance](../Theoretical/Inverse/RectangularPins/PinTolerance.lean#L13) | Via II 20.4 · `RankRing.pin_distance` `RankRing.pin_cost_bound` |
| [RectangularRank](../Theoretical/Inverse/RectangularPins/RectangularRank.lean#L17) | Via II 20.4 · `RankRing.rank_change_cost` `RankRing.low_comparison_rank` `RankRing.high_comparison_rank` |
| [RoundSlotCounts](../Theoretical/Inverse/RectangularPins/RoundSlotCounts.lean#L13) | Via II 20.4 · `RankRing.slot_rounding` |
| [SlotIsometry](../Theoretical/Inverse/RectangularPins/SlotIsometry.lean#L17) | Via II 20.4 · `RankRing.comparison_bound` `RankRing.comparison_iff` |
| [SourceTestRows](../Theoretical/Inverse/RectangularPins/SourceTestRows.lean#L18) | Via II 20.4 · `RankRing.pin_rows_zero` `RankRing.pin_realization` |
| [SumRowRanks](../Theoretical/Inverse/RectangularPins/SumRowRanks.lean#L15) | Via II 20.4 · `RankRing.sum_pin_rows` `RankRing.sum_pin_cost` |
| [TraceBoundary](../Theoretical/Inverse/RectangularPins/TraceBoundary.lean#L16) | Via II 20.4 · `RankRing.projection_zone` `RankRing.projection_repeat` `RankRing.mtrace_zone` `RankRing.mtrace_repeat` |
| [WordOperations](../Theoretical/Inverse/RectangularPins/WordOperations.lean#L15) | Via II 20.4 · `RankRing.word_sub` `RankRing.word_adjoint` `RankRing.word_one` `RankRing.word_copies` |
| [WordProducts](../Theoretical/Inverse/RectangularPins/WordProducts.lean#L15) | Via II 20.4 · `RankRing.word_sum` `RankRing.word_product` |
| [CancelRoot](../Theoretical/Inverse/References/CancelRoot.lean#L24) | Via P270 · `Compiler.cancel_root` `Compiler.Decoded.compare` |
| [CopyBlock](../Theoretical/Inverse/References/CopyBlock.lean#L26) | P145 · `Compiler.Accurate.copy_column`<br>P130 · `Compiler.Accurate.copy_map` |
| [CopySigns](../Theoretical/Inverse/References/CopySigns.lean#L24) | Via P145 · `Compiler.active_copy_test`<br>Via P130 · `Compiler.active_copy_map`<br>Via P145 · `Compiler.active_variable` `Compiler.Accurate.primary_edge`<br>Via P130 · `Compiler.Accurate.copy_edge`<br>Via P145 · `Compiler.Accurate.source_edge` `Compiler.Accurate.target_edge` |
| [Crossings](../Theoretical/Inverse/References/Crossings.lean#L25) | Via P284 · `Compiler.Accurate.cross_edge` `Compiler.flip_back` `Compiler.Accurate.cross_at`<br>Via P145 · `Compiler.Accurate.cross_forward` |
| [Stars](../Theoretical/Inverse/References/Stars.lean#L26) | Via P145 · `Compiler.active_ref`<br>Via P129 · `Compiler.active_triangle`<br>P145 · `Compiler.Accurate.triangle_edge` `Compiler.Accurate.triangle_root` |
| [Triangles](../Theoretical/Inverse/References/Triangles.lean#L25) | P129 · `Compiler.Accurate.triangle_column`<br>P270 · `Compiler.Accurate.all_references` |
| [CompleteClique](../Theoretical/Inverse/Repair/CompleteClique.lean#L17) | Via P278 · `Compiler.complement_proj`<br>Via P135 · `Compiler.complement_size`<br>Via P278 · `Compiler.complement_left` `Compiler.complement_right` `Compiler.complete_clique` `Compiler.complete_sum` |
| [GramColumns](../Theoretical/Inverse/Repair/GramColumns.lean#L16) | Via P135 · `Compiler.sum_other`<br>P135 · `Compiler.gram_bound`<br>Via P136 · `Compiler.annihilate` |
| [Leakage](../Theoretical/Inverse/Repair/Leakage.lean#L17) | Via P136 · `Compiler.first_covers` `Compiler.no_leak` `Compiler.gram_preserved` `Compiler.backed_gram` `Compiler.backed_support` |
| [Moves](../Theoretical/Inverse/Repair/Moves.lean#L17) | P136 · `Compiler.lift_distance` `Compiler.plane_distance` `Compiler.corrected_close` |
| [PartialPolar](../Theoretical/Inverse/Repair/PartialPolar.lean#L19) | Via P136 · `Compiler.polar_columns` `Compiler.lift_move` |
| [Recovered](../Theoretical/Inverse/Repair/Recovered.lean#L20) | Via P136 · `Compiler.backed_self` `Compiler.backed_bound` `Compiler.corrected_clique`<br>Via P278 · `Compiler.corrected_rank`<br>P278 · `Compiler.corrected_total` |
| [Synthesis](../Theoretical/Inverse/Repair/Synthesis.lean#L20) | Via P135 · `Compiler.lift_gram` `Compiler.lift_support` `Compiler.lift_contract` `Compiler.synth_lift` `Compiler.gram_lift` |
| [EntryClosure](../Theoretical/Inverse/RewardModel/EntryClosure.lean#L17) | Via II 31.3 · `Payment.support_entries`<br>Via II 28.1 · `Payment.entry_subring` |
| [FirstSlot](../Theoretical/Inverse/RewardModel/FirstSlot.lean#L15) | Via P393 · `Payment.bank_read` `Payment.bank_proj` `Payment.bank_entries` |
| [NoReward](../Theoretical/Inverse/RewardModel/NoReward.lean#L15) | P367 · `Payment.zero_registers`<br>Via II 28.2 · `Payment.no_reward` |
| [OddShifts](../Theoretical/Inverse/RewardModel/OddShifts.lean#L16) | Via II 28.2 · `Payment.slot_rank`<br>Via P393 · `Payment.no_shift` `Payment.read_slot` |
| [PayIsometry](../Theoretical/Inverse/RewardModel/PayIsometry.lean#L15) | Via II 31.3 · `Payment.Game.scaled`<br>Via II 28.2 · `Payment.Game.scaled_cost` |
| [PlaceBlocks](../Theoretical/Inverse/RewardModel/PlaceBlocks.lean#L16) | Via II 31.2 · `Payment.place_unit`<br>Via P393 · `Payment.place_mul` `Payment.place_star` `Payment.place_proj` `Payment.place_entries`<br>Via II 31.2 · `Payment.place_sum` `Payment.place_zero` |
| [ProbeAverage](../Theoretical/Inverse/RewardModel/ProbeAverage.lean#L16) | Via II 31.3 · `Payment.sensor_star`<br>Via P393 · `Payment.sensor_sign` |
| [ReadCell](../Theoretical/Inverse/RewardModel/ReadCell.lean#L15) | Via P393 · `Payment.read_cell` `Payment.canonical` |
| [RepeatTable](../Theoretical/Inverse/RewardModel/RepeatTable.lean#L15) | Via II 31.2 · `Payment.amplify_nil` `Payment.amplify_total`<br>Via II 28.2 · `Payment.Perfect.multiple` |
| [Carry](../Theoretical/Inverse/Rounding/Carry.lean#L13) | Via P378 · `Rounding.fractional_step` `Rounding.push_effect` `Rounding.add_first` `Rounding.add_edge` `Rounding.add_digit` `Rounding.step_sum` |
| [EffectTrace](../Theoretical/Inverse/Rounding/EffectTrace.lean#L16) | Via II 30.1 · `Rounding.effect_spectrum`<br>Via P378 · `Rounding.trace_rank`<br>Via II 30.1 · `Rounding.effect_rotate` `Rounding.rotate_rank`<br>P378 · `Rounding.five_lower` |
| [Push](../Theoretical/Inverse/Rounding/Push.lean#L15) | Via P378 · `Rounding.zero_ne_next` `Rounding.push_zero_left` `Rounding.push_zero_right` `Rounding.push_succ` `Rounding.push_one` `Rounding.push_diag` `Rounding.push_head` `Rounding.push_psd` `Rounding.head_psd` `Rounding.push_rank` `Rounding.scalar_rank` `Rounding.head_rank` `Rounding.scalar_effect` |
| [RoundPair](../Theoretical/Inverse/Rounding/RoundPair.lean#L13) | Via P378 · `Rounding.line_rank` `Rounding.line_psd` `Rounding.two_lines` `Rounding.other_line`<br>P378 · `Rounding.matched_pair` |
| [FrameMap](../Theoretical/Inverse/ScalarOrientation/FrameMap.lean#L13) | Via II 20.5 · `RankRing.FrameChoice.read_one` `RankRing.FrameChoice.read_add` `RankRing.FrameChoice.read_star` `RankRing.FrameChoice.read_project` `RankRing.FrameChoice.read_mul` `RankRing.FrameChoice.read_scalar` |
| [LiftSign](../Theoretical/Inverse/ScalarOrientation/LiftSign.lean#L15) | Via P317 · `RankRing.reduce_eventual` `RankRing.projection_rows` |
| [MatrixConjugation](../Theoretical/Inverse/ScalarOrientation/MatrixConjugation.lean#L14) | Via II 20.5 · `RankRing.conjugate_mul` `RankRing.conjugate_null` `RankRing.conjugation_map` |
| [NormalizedFrame](../Theoretical/Inverse/ScalarOrientation/NormalizedFrame.lean#L15) | Via P317 · `RankRing.larger_frame`<br>Via II 20.5 · `RankRing.FrameChoice.read_null` `RankRing.FrameChoice.read_eq` |
| [OrientedCorner](../Theoretical/Inverse/ScalarOrientation/OrientedCorner.lean#L16) | P317 · `RankRing.choose_orientation`<br>Via II 20.3 · `RankRing.orient_imaginary`<br>II 20.3 · `RankRing.normalized_corner` |
| [SignMap](../Theoretical/Inverse/ScalarOrientation/SignMap.lean#L13) | Via II 20.3 · `RankRing.FrameChoice.compress_map` |
| [PathTrack](../Theoretical/Inverse/Segments/PathTrack.lean#L22) | Via P230 · `Cubic.mass_zero` `Cubic.mass_step` `Cubic.mass_end`<br>Via II 8.1 · `Cubic.width_pos` `Cubic.penalty_pos`<br>Via P230 · `Cubic.width_bound` `Cubic.budget_mono` `Cubic.budget_step` |
| [PrefixMove](../Theoretical/Inverse/Segments/PrefixMove.lean#L20) | P230 · `Cubic.prefix_transport`<br>Via P230 · `Cubic.chain_read` |
| [StepColumn](../Theoretical/Inverse/Segments/StepColumn.lean#L21) | Via P230 · `Cubic.column_rank` `Cubic.diff_rank` `Cubic.missing_columns`<br>P230 · `Cubic.step_column` |
| [StepError](../Theoretical/Inverse/Segments/StepError.lean#L18) | Via P230 · `Cubic.restricted_norm` `Cubic.restricted_change`<br>P230 · `Cubic.step_norm` `Cubic.travel_step` |
| [TubeExtend](../Theoretical/Inverse/Segments/TubeExtend.lean#L18) | Via II 8.1 · `Cubic.fill_rank` `Cubic.fill_fits` |
| [TubeRead](../Theoretical/Inverse/Segments/TubeRead.lean#L18) | Via P230 · `Cubic.pull_site` `Cubic.pull_edge` |
| [AlgebraClosure](../Theoretical/Inverse/Separable/AlgebraClosure.lean#L14) | Via II 20.3 · `Tracial.trace_core` |
| [BallDensity](../Theoretical/Inverse/Separable/BallDensity.lean#L17) | Via II 20.3 · `Tracial.separable_subset` |
| [BallExtension](../Theoretical/Inverse/Separable/BallExtension.lean#L16) | Via II 20.3 · `Tracial.transfer_ball` |
| [CenterTest](../Theoretical/Inverse/Separable/CenterTest.lean#L16) | Via II 20.3 · `Tracial.transfer_center` |
| [ClosedSubset](../Theoretical/Inverse/Separable/ClosedSubset.lean#L17) | Via II 20.3 · `Tracial.nearby_closed` |
| [CompleteSubset](../Theoretical/Inverse/Separable/CompleteSubset.lean#L17) | Via II 20.3 · `Tracial.complete_subset` |
| [CorePoints](../Theoretical/Inverse/Separable/CorePoints.lean#L17) | Via II 20.3 · `Tracial.nearby_self` `Tracial.nearby_add` `Tracial.nearby_star` |
| [CoreStable](../Theoretical/Inverse/Separable/CoreStable.lean#L16) | Via II 20.3 · `Tracial.nearby_mul` `Tracial.closed_algebra` |
| [ProbeSelection](../Theoretical/Inverse/Separable/ProbeSelection.lean#L14) | Via II 20.3 · `Tracial.select_probes` |
| [ScalarRange](../Theoretical/Inverse/Separable/ScalarRange.lean#L17) | Via II 20.3 · `Tracial.scalar_distance` `Tracial.scalar_seed` |
| [SourceInBall](../Theoretical/Inverse/Separable/SourceInBall.lean#L16) | Via II 20.3 · `Tracial.ball_agrees` |
| [Subfactor](../Theoretical/Inverse/Separable/Subfactor.lean#L19) | Via II 20.3 · `Tracial.factor_subset` |
| [SubsequenceDensity](../Theoretical/Inverse/Separable/SubsequenceDensity.lean#L17) | Via II 20.3 · `Tracial.ball_net` |
| [TestLaw](../Theoretical/Inverse/Separable/TestLaw.lean#L16) | Via II 20.3 · `Tracial.test_transfer` |
| [WitnessClosure](../Theoretical/Inverse/Separable/WitnessClosure.lean#L14) | Via II 20.3 · `Tracial.levels_countable` `Tracial.levels_mono` `Tracial.same_level` |
| [ArraySearch](../Theoretical/Inverse/SeriesDegrees/ArraySearch.lean#L18) | Via II 32.3 · `Effective.finite_certificate_search` |
| [ComputeVolume](../Theoretical/Inverse/SeriesDegrees/ComputeVolume.lean#L19) | II 32.3 · `Effective.total_mass` |
| [DiscountWeights](../Theoretical/Inverse/SeriesDegrees/DiscountWeights.lean#L19) | Via II 32.3 · `Effective.coefficient_run` `Effective.cast_coefficient` `Effective.coefficient_pos` `Effective.cast_fixedPart` `Effective.payment_bound` |
| [EnumerateSums](../Theoretical/Inverse/SeriesDegrees/EnumerateSums.lean#L18) | Via II 32.3 · `Effective.list_tsum` |
| [FiniteArrays](../Theoretical/Inverse/SeriesDegrees/FiniteArrays.lean#L18) | Via II 32.3 · `Effective.drop_pair` `Effective.word_exists` `Effective.word_run` `Effective.word_sum_run` |
| [FullReadout](../Theoretical/Inverse/SeriesDegrees/FullReadout.lean#L17) | II 32.3 · `Effective.uniform_graphs` |
| [OmittedIndex](../Theoretical/Inverse/SeriesDegrees/OmittedIndex.lean#L18) | Via II 32.3 · `Effective.omitted_list` |
| [OneSeriesTotal](../Theoretical/Inverse/SeriesDegrees/OneSeriesTotal.lean#L19) | Via II 32.3 · `Effective.strict_range` `Effective.soft_range` |
| [PositiveList](../Theoretical/Inverse/SeriesDegrees/PositiveList.lean#L20) | II 32.1 · `Effective.positiveList_run` `Effective.positiveList_size` `Effective.positiveList_complete`<br>II 32.3 · `Effective.locate_graph` |
| [PrefixCertificates](../Theoretical/Inverse/SeriesDegrees/PrefixCertificates.lean#L18) | Via II 32.3 · `Effective.lower_array` `Effective.prefix_certificates` |
| [ReadDifference](../Theoretical/Inverse/SeriesDegrees/ReadDifference.lean#L18) | Via II 32.3 · `Effective.lower_unused`<br>II 32.3 · `Effective.from_right` |
| [ReadLeft](../Theoretical/Inverse/SeriesDegrees/ReadLeft.lean#L19) | II 32.3 · `Effective.from_left` |
| [ReadOne](../Theoretical/Inverse/SeriesDegrees/ReadOne.lean#L18) | Via II 32.3 · `Effective.upper_from_omission`<br>II 32.3 · `Effective.read_one` |
| [ReadTotal](../Theoretical/Inverse/SeriesDegrees/ReadTotal.lean#L17) | Via II 32.3 · `Effective.Reads.difference`<br>II 32.3 · `Effective.series_total` `Effective.series_unused` |
| [SummableWeights](../Theoretical/Inverse/SeriesDegrees/SummableWeights.lean#L18) | Via II 32.3 · `Effective.weighted_pos` `Effective.summable_payments` `Effective.size_bounds` `Effective.unused_bounds` |
| [WeightedCalculus](../Theoretical/Inverse/SeriesDegrees/WeightedCalculus.lean#L19) | Via II 32.3 · `Effective.weighted_lower`<br>II 32.3 · `Effective.read_weighted` |
| [RatesOfTape](../Theoretical/Inverse/SeriesGraph/RatesOfTape.lean#L17) | Via II 32.1 · `Controller.weight_equation` `Controller.series_eq`<br>II 32.1 · `Controller.weight_tail` |
| [EffectBounds](../Theoretical/Inverse/Shared/EffectBounds.lean#L18) | P215 · `Program.defect_effect`<br>Via II 4.2 · `Program.resolved_bound` `Program.one_sided_trace` |
| [Isolator](../Theoretical/Inverse/Shared/Isolator.lean#L13) | II 4.2 · `Program.isolating_test` |
| [NegativeRank](../Theoretical/Inverse/Shared/NegativeRank.lean#L19) | Via II 4.2 · `Program.negative_rank` `Program.trace_above` |
| [PriceSum](../Theoretical/Inverse/Shared/PriceSum.lean#L15) | Via II 4.2 · `Program.with_units_charge` `Program.with_units_price` `Program.with_units_best` `Program.zero_price` |
| [RootSlope](../Theoretical/Inverse/Shared/RootSlope.lean#L18) | Via P462 · `Program.oriented_polynomial` `Program.signed_neighborhood` |
| [SharedEval](../Theoretical/Inverse/Shared/SharedEval.lean#L18) | Via II 4.2 · `Program.eval_defect` `Program.eval_sum` `Program.eval_family` `Program.resolved_power` `Program.resolved_sum` `Program.eval_plug` `Program.central_value` `Program.site_value` `Program.shared_charge` |
| [SharedLower](../Theoretical/Inverse/Shared/SharedLower.lean#L14) | Via II 4.2 · `Program.shared_le_price` `Program.grid_above` `Program.best_of_rate` |
| [SharedTrace](../Theoretical/Inverse/Shared/SharedTrace.lean#L16) | Via II 4.2 · `Program.trace_sites` `Program.central_spectrum`<br>II 4.2 · `Program.shared_lower` |
| [SharedUpper](../Theoretical/Inverse/Shared/SharedUpper.lean#L14) | Via II 4.2 · `Program.shared_rate` `Program.shared_best` |
| [ShiftCost](../Theoretical/Inverse/Shared/ShiftCost.lean#L13) | Via II 4.2 · `Program.algebraic_shift` |
| [FillerMass](../Theoretical/Inverse/SharedFrame/FillerMass.lean#L22) | Via II 21.1 · `Free.Frame.base`<br>P325 · `Free.Frame.output`<br>Via P324 · `Free.Frame.Valid.corner` `Free.Frame.Valid.inside` `Free.Frame.parts` `Free.Frame.tr_points` |
| [FrameExtend](../Theoretical/Inverse/SharedFrame/FrameExtend.lean#L21) | Via II 21.1 · `Free.Frame.selected` `Free.Frame.repeated` `Free.Frame.complete` `Free.Frame.loss_zero` |
| [FrameLimit](../Theoretical/Inverse/SharedFrame/FrameLimit.lean#L21) | Via P324 · `Free.Frame.Valid.costs`<br>P324 · `Free.Frame.Valid.panels` |
| [FrameRead](../Theoretical/Inverse/SharedFrame/FrameRead.lean#L23) | Via II 21.1 · `Free.common_size` `Free.Balanced.equal`<br>II 21.1 · `Free.Frame.Valid.read` |
| [PanelCost](../Theoretical/Inverse/SharedFrame/PanelCost.lean#L21) | Via P324 · `Free.Frame.Valid.point_le` `Free.Frame.first_cost` `Free.Frame.loss_sum` |
| [RayAverage](../Theoretical/Inverse/SharedFrame/RayAverage.lean#L20) | Via II 21.1 · `Free.Frame.Valid.pair` `Free.Frame.Valid.average` |
| [AxisCharge](../Theoretical/Inverse/SharedReader/AxisCharge.lean#L19) | Via P324 · `Free.Panel.charge`<br>P324 · `Free.Panel.distance` |
| [CrossCorner](../Theoretical/Inverse/SharedReader/CrossCorner.lean#L19) | Via P325 · `Free.Panel.middle_sa` `Free.Panel.middle_sq`<br>Via P324 · `Free.Panel.middle_in` `Free.Panel.change_mass` `Free.Panel.axis_in` `Free.Scale.Close.half` |
| [CrossWord](../Theoretical/Inverse/SharedReader/CrossWord.lean#L19) | P324 · `Free.Panel.comm` `Free.Panel.anti` |
| [EqualPort](../Theoretical/Inverse/SharedReader/EqualPort.lean#L19) | Via II 21.1 · `Free.Panel.repair` |
| [EventGap](../Theoretical/Inverse/SharedReader/EventGap.lean#L19) | Via P325 · `Free.Seen.gap`<br>Via P324 · `Free.Seen.contains` `Free.Seen.trim_event` `Free.Seen.change` |
| [EventRules](../Theoretical/Inverse/SharedReader/EventRules.lean#L20) | Via P324 · `Free.Family.mul`<br>Via P325 · `Free.pick_sum`<br>Via P324 · `Free.Family.event`<br>Via II 21.1 · `Free.Family.mass_proj`<br>Via P325 · `Free.Family.inside`<br>Via P324 · `Free.Family.joint`<br>Via P325 · `Free.Family.joint_rev` |
| [MiddleWord](../Theoretical/Inverse/SharedReader/MiddleWord.lean#L19) | Via P324 · `Free.Panel.BH` `Free.Panel.GD` `Free.Panel.HG` |
| [NineCells](../Theoretical/Inverse/SharedReader/NineCells.lean#L19) | Via P324 · `Free.Panel.linkA` `Free.Panel.linkB` `Free.Panel.linkC` `Free.Panel.linkD` `Free.Panel.linkE` `Free.Panel.linkF` `Free.Panel.linkG` `Free.Panel.linkH` `Free.Panel.linkI` |
| [PortBounds](../Theoretical/Inverse/SharedReader/PortBounds.lean#L20) | Via II 21.1 · `Free.Panel.mono`<br>Via P325 · `Free.Panel.compress`<br>P325 · `Free.Panel.gram` `Free.Panel.complete_map` |
| [SignGap](../Theoretical/Inverse/SharedReader/SignGap.lean#L19) | P324 · `Free.Panel.change`<br>Via P324 · `Free.Panel.switch` |
| [SignedOutputs](../Theoretical/Inverse/SharedReader/SignedOutputs.lean#L19) | Via II 21.1 · `Free.Scale.Close.signed_eq`<br>Via P325 · `Free.signed_right`<br>P325 · `Free.Panel.double_output`<br>Via II 21.1 · `Free.Panel.close_pair` `Free.Panel.offdiag` |
| [SurveySigns](../Theoretical/Inverse/SharedReader/SurveySigns.lean#L20) | Via P324 · `Free.Family.mark_sa` `Free.Family.mark_inside` `Free.Family.square` `Free.Family.pair` `Free.Family.exchange` `Free.Family.cancel_first` `Free.Family.cancel_second` `Free.odd_mark`<br>Via P325 · `Free.twice_pick` |
| [SwapEvents](../Theoretical/Inverse/SharedReader/SwapEvents.lean#L19) | Via P324 · `Free.Panel.flip_first` `Free.Panel.same_second` `Free.Panel.swap` `Free.Panel.swap_back` |
| [Dominance](../Theoretical/Inverse/SharedScore/Dominance.lean#L21) | P140 · `Compiler.missing_le_global`<br>P147 · `Compiler.total_le_global` |
| [GlobalCount](../Theoretical/Inverse/SharedScore/GlobalCount.lean#L22) | I 21.1 · `Compiler.global_size`<br>P133 · `Compiler.global_rank`<br>Via P135 · `Compiler.single_rank`<br>P135 · `Compiler.global_balance`<br>P134 · `Compiler.global_full` |
| [Injections](../Theoretical/Inverse/SharedScore/Injections.lean#L21) | Via P140 · `Compiler.trial_injective` `Compiler.core_injective` `Compiler.hold_injective` `Compiler.mark_injective` |
| [SharedTable](../Theoretical/Inverse/SharedScore/SharedTable.lean#L21) | P133 · `Compiler.global_optimum` |
| [ClearTerms](../Theoretical/Inverse/Shortening/ClearTerms.lean#L15) | Via II 14.2 · `Short.midpoint_same` `Short.signed_value`<br>Via II 22.1 · `Short.terms_value`<br>Via P163 · `Short.denom_pos` `Short.scale_pos`<br>P162 · `Short.cleared_coefficient`<br>II 14.2 · `Short.average_value` |
| [FinishWire](../Theoretical/Inverse/Shortening/FinishWire.lean#L14) | Via I 12.2 · `Short.split_input` `Short.split_feasible`<br>Via II 14.2 · `Short.finish_charge` `Short.finish_size` |
| [ReadMean](../Theoretical/Inverse/Shortening/ReadMean.lean#L15) | Via P163 · `Short.count_cancel` `Short.tree_root_count`<br>P163 · `Short.read_mean`<br>Via II 14.2 · `Short.scale_output` |
| [ShortEquation](../Theoretical/Inverse/Shortening/ShortEquation.lean#L17) | Via I 12.2 · `Short.readPrice_nonneg`<br>Via II 14.2 · `Short.buildPrice_pos`<br>Via I 12.2 · `Short.equation_read`<br>II 14.2 · `Short.equation_build` `Short.equation_size` |
| [ShortList](../Theoretical/Inverse/Shortening/ShortList.lean#L14) | Via II 22.1 · `Short.defects_mono`<br>Via II 7.1 · `Short.allowance_positive` `Short.factor_one`<br>Via I 12.2 · `Short.factor_bound`<br>Via II 14.2 · `Short.rows_nonempty`<br>Via II 22.1 · `Short.short_total`<br>Via I 12.2 · `Short.short_readout`<br>Via II 7.1 · `Short.short_write` `Short.short_input` `Short.short_extension` |
| [ShortPrice](../Theoretical/Inverse/Shortening/ShortPrice.lean#L14) | Via II 14.2 · `Short.transport_limit`<br>Via II 7.1 · `Short.read_price` `Short.build_price`<br>Via II 17.2 · `Short.strict_price`<br>Via II 14.2 · `Short.same_limit`<br>Via II 17.2 · `Short.same_hs` |
| [CorrectOne](../Theoretical/Inverse/SignRepair/CorrectOne.lean#L15) | P351 · `Pauli.correct_one`<br>Via P351 · `Pauli.residual_distance`<br>P351 · `Pauli.corrected_bound` |
| [CorrectSystem](../Theoretical/Inverse/SignRepair/CorrectSystem.lean#L16) | Via P351 · `Pauli.mean_near`<br>P351 · `Pauli.pivot` |
| [MeanBounds](../Theoretical/Inverse/SignRepair/MeanBounds.lean#L14) | Via P351 · `Pauli.half_norm` `Pauli.half_le` `Pauli.mean_le` `Pauli.noise_le`<br>P351 · `Pauli.average_deficit`<br>Via P351 · `Pauli.conjugate_residual` `Pauli.mean_residual` |
| [MeanDefect](../Theoretical/Inverse/SignRepair/MeanDefect.lean#L14) | Via P351 · `Pauli.twist_mul` `Pauli.twist_residual` `Pauli.mean_mul` `Pauli.mean_square` `Pauli.split_residual` |
| [RoundSign](../Theoretical/Inverse/SignRepair/RoundSign.lean#L14) | Via P351 · `Pauli.sgn_square` `Pauli.sgn_error` `Pauli.sgn_phase`<br>P351 · `Pauli.round_sign` |
| [SignBasics](../Theoretical/Inverse/SignRepair/SignBasics.lean#L15) | P351 · `Pauli.phase_false` `Pauli.phase_true`<br>Via P351 · `Pauli.phase_square` `Pauli.phase_norm`<br>Via II 12.1 · `Pauli.phase_star`<br>Via P252 · `Pauli.sign_of_square` `Pauli.sign_unit` `Pauli.sign_norm`<br>Via P351 · `Pauli.signed_reverse` `Pauli.residual_symm` `Pauli.residual_bound`<br>Via P252 · `Pauli.mul_control` |
| [SignInduction](../Theoretical/Inverse/SignRepair/SignInduction.lean#L16) | P351 · `Pauli.repair_subset` |
| [SpectralSign](../Theoretical/Inverse/SignRepair/SpectralSign.lean#L14) | Via P351 · `Pauli.coordinates` `Pauli.conjugate_bound` `Pauli.eigen_bounds` `Pauli.conjugate_injective` `Pauli.conjugate_product` `Pauli.signed_coordinates` |
| [TwinAverage](../Theoretical/Inverse/SignRepair/TwinAverage.lean#L14) | Via P351 · `Pauli.twist_sign` `Pauli.mean_star` `Pauli.mean_fixed` `Pauli.mean_sign` `Pauli.keep_sign` |
| [MatrixSandwich](../Theoretical/Inverse/SimultaneousTests/MatrixSandwich.lean#L17) | II 22.1 · `Simultaneous.matrix_eval` `Simultaneous.matrix_min` `Simultaneous.order_value` |
| [TestIntersections](../Theoretical/Inverse/SimultaneousTests/TestIntersections.lean#L14) | II 22.1 · `Simultaneous.fee_cut` `Simultaneous.trim_tests` `Simultaneous.double_rank` `Simultaneous.fixed_corner` `Simultaneous.sandwich_fee` |
| [TestOptimization](../Theoretical/Inverse/SimultaneousTests/TestOptimization.lean#L16) | II 22.1 · `Simultaneous.lifted_value` `Simultaneous.coupled_cost` `Simultaneous.reflection` `Simultaneous.write_tests` `Simultaneous.read_tests` `Simultaneous.optimum_tests` |
| [ApproximatingSigns](../Theoretical/Inverse/SoftFields/ApproximatingSigns.lean#L15) | Via P299 · `Alignment.rational_symmetry` |
| [DenseOrthogonal](../Theoretical/Inverse/SoftFields/DenseOrthogonal.lean#L13) | Via P299 · `Alignment.approximate_frame`<br>P299 · `Alignment.rational_orthogonal` |
| [DoubledSpectrum](../Theoretical/Inverse/SoftFields/DoubledSpectrum.lean#L13) | Via II 18.3 · `Program.realify_unitary`<br>II 18.3 · `Program.doubled_count` |
| [RealIsometry](../Theoretical/Inverse/SoftFields/RealIsometry.lean#L13) | Via P299 · `Alignment.real_step` |
| [RealificationCount](../Theoretical/Inverse/SoftFields/RealificationCount.lean#L16) | Via II 18.3 · `Program.realify_all_rank` `Program.doubled_eval` `Program.doubled_correction` |
| [SimultaneousCosts](../Theoretical/Inverse/SoftFields/SimultaneousCosts.lean#L15) | II 18.3 · `Program.rational_costs` `Program.price_in_field` |
| [CellWindow](../Theoretical/Inverse/SoftRegisters/CellWindow.lean#L14) | Via II 31.2 · `Payment.error_place` |
| [Certification](../Theoretical/Inverse/SoftRegisters/Certification.lean#L16) | Via II 31.2 · `Payment.checked_slots` |
| [ColumnPack](../Theoretical/Inverse/SoftRegisters/ColumnPack.lean#L15) | Via II 31.2 · `Payment.align_blocks` `Payment.slot_product` `Payment.pair_product` |
| [OrthogonalSlots](../Theoretical/Inverse/SoftRegisters/OrthogonalSlots.lean#L15) | Via II 31.2 · `Payment.combine_slots` |
| [PositionCodes](../Theoretical/Inverse/SoftRegisters/PositionCodes.lean#L14) | Via II 31.2 · `Payment.Game.len_pos` `Payment.Game.label_inj` `Payment.Game.check_inj` `Payment.Game.pad_inj` `Payment.Game.label_check` `Payment.Game.label_pad` `Payment.Game.check_pad` |
| [PrepareCross](../Theoretical/Inverse/SoftRegisters/PrepareCross.lean#L17) | Via II 31.2 · `Payment.Measurements.amplified`<br>II 31.2 · `Payment.certified` |
| [RealBlock](../Theoretical/Inverse/SoftRegisters/RealBlock.lean#L20) | Via II 31.2 · `Payment.gram_gap` `Payment.gram_other` `Payment.gram_entries` |
| [ScaledCross](../Theoretical/Inverse/SoftRegisters/ScaledCross.lean#L17) | Via II 31.2 · `Payment.gram_pair` |
| [SensorBlock](../Theoretical/Inverse/SoftRegisters/SensorBlock.lean#L15) | Via II 31.2 · `Payment.sensor_compress` `Payment.label_read` `Payment.extra_read` |
| [SoftLower](../Theoretical/Inverse/SoftRegisters/SoftLower.lean#L17) | II 31.2 · `Payment.soft_register_bound` |
| [SoftOff](../Theoretical/Inverse/SoftRegisters/SoftOff.lean#L14) | P385 · `Payment.no_soft_reward` |
| [CostSummed](../Theoretical/Inverse/SoftReward/CostSummed.lean#L18) | P384 · `Payment.pair_losses`<br>Via P384 · `Payment.Game.soft_rejected` |
| [ErrorSlices](../Theoretical/Inverse/SoftReward/ErrorSlices.lean#L17) | P384 · `Payment.charge_kernel` `Payment.overlap_charge` |
| [FractionCap](../Theoretical/Inverse/SoftReward/FractionCap.lean#L14) | Via P384 · `Payment.tau_bounds`<br>P384 · `Payment.Game.size_error` |
| [GramLoss](../Theoretical/Inverse/SoftReward/GramLoss.lean#L18) | Via P384 · `Payment.gram_positive` `Payment.gram_cross` `Payment.gram_left` `Payment.overlap_le` |
| [PaidLimit](../Theoretical/Inverse/SoftReward/PaidLimit.lean#L16) | P384 · `Payment.soft_bound` |
| [CodedPattern](../Theoretical/Inverse/Specialize/CodedPattern.lean#L11) | Via II 31.1 · `Discount.listed_at`<br>II 31.1 · `Discount.listed_iff`<br>Via II 31.1 · `Discount.all_tags` `Discount.all_indices` |
| [PairProgram](../Theoretical/Inverse/Specialize/PairProgram.lean#L10) | Via II 32.1 · `Counter.preamble`<br>Via II 31.1 · `Counter.postamble` |
| [ParametricContests](../Theoretical/Inverse/Specialize/ParametricContests.lean#L12) | II 31.1 · `Discount.contest_indices` |
| [RegisterLiteral](../Theoretical/Inverse/Specialize/RegisterLiteral.lean#L8) | Via II 32.1 · `Counter.load_literal` `Counter.replace_first` |
| [RowSpecialization](../Theoretical/Inverse/Specialize/RowSpecialization.lean#L12) | Via II 31.1 · `Counter.specialized_body` |
| [SelectContest](../Theoretical/Inverse/Specialize/SelectContest.lean#L10) | P368 · `Counter.contest_template` |
| [TimedSpecialization](../Theoretical/Inverse/Specialize/TimedSpecialization.lean#L12) | II 31.1 · `Counter.word_template` |
| [OrderedError](../Theoretical/Inverse/Spectra/OrderedError.lean#L13) | Via II 6.3 · `Ordered.form_norm_le` `Ordered.compare_lists` |
| [OrderedForm](../Theoretical/Inverse/Spectra/OrderedForm.lean#L14) | Via II 26.3 · `Ordered.values_mono`<br>Via II 12.1 · `Ordered.represent`<br>Via II 6.1 · `Ordered.form_add` `Ordered.form_sub` `Ordered.form_mul` `Ordered.form_pow` `Ordered.form_smul`<br>Via II 26.3 · `Ordered.form_zero` `Ordered.form_one`<br>Via II 6.1 · `Ordered.form_star` `Ordered.form_trace` `Ordered.form_mono` |
| [OrderedPair](../Theoretical/Inverse/Spectra/OrderedPair.lean#L14) | Via P311 · `Ordered.permute`<br>Via II 6.3 · `Ordered.form_change` `Ordered.pair_identity` `Ordered.pair_unitary` `Ordered.pair_diag` `Ordered.pair_form` |
| [SpectralBand](../Theoretical/Inverse/Spectra/SpectralBand.lean#L13) | Via II 6.1 · `Ordered.band_projection` `Ordered.band_rank` `Ordered.upper_band` `Ordered.lower_band` `Ordered.common_section` `Ordered.sandwich_section` `Ordered.scalar_order`<br>II 6.1 · `Ordered.sorted_le` |
| [SpectralOrder](../Theoretical/Inverse/Spectra/SpectralOrder.lean#L13) | Via II 6.1 · `Ordered.form_real`<br>Via II 26.3 · `Ordered.form_const` `Ordered.values_le` `Ordered.value_window` `Ordered.contraction_power` `Ordered.contraction_sandwich`<br>Library · `Ordered.shift_le` |
| [CutConvergence](../Theoretical/Inverse/SpectralCuts/CutConvergence.lean#L16) | Via II 20.2 · `Tracial.FiniteFactor.cut_increase` `Tracial.FiniteFactor.cut_ball` `Tracial.FiniteFactor.cut_converges` `Tracial.FiniteFactor.cut_absorbs` `Tracial.FiniteFactor.above_limit` |
| [CutErrors](../Theoretical/Inverse/SpectralCuts/CutErrors.lean#L15) | Via P314 · `Tracial.softCut_residual`<br>Via II 20.3 · `Tracial.aboveCut_residual` |
| [CutFunctions](../Theoretical/Inverse/SpectralCuts/CutFunctions.lean#L13) | Via II 20.3 · `Tracial.cutLevel_pos` `Tracial.cutLevel_tendsto`<br>Via II 20.2 · `Tracial.cutLevel_antitone`<br>Via P314 · `Tracial.invAt_continuous` `Tracial.softAt_continuous`<br>Via II 20.3 · `Tracial.aboveAt_continuous`<br>Via P314 · `Tracial.softAt_nonneg` `Tracial.softAt_le_one` `Tracial.softAt_eq_one`<br>Via II 20.2 · `Tracial.softAt_mono`<br>Via P314 · `Tracial.softAt_residual`<br>Via II 20.3 · `Tracial.aboveAt_residual`<br>Via II 20.2 · `Tracial.aboveAt_fixed` |
| [CutIdentities](../Theoretical/Inverse/SpectralCuts/CutIdentities.lean#L16) | Via P314 · `Tracial.cutInverse_right` `Tracial.cutInverse_left` `Tracial.softCut_nonneg` `Tracial.softCut_le`<br>Via II 20.2 · `Tracial.softCut_mono`<br>Via II 20.3 · `Tracial.aboveCut_nonneg`<br>Via II 20.2 · `Tracial.aboveCut_fixed` |
| [GramCuts](../Theoretical/Inverse/SpectralCuts/GramCuts.lean#L14) | II 20.2 · `Tracial.FiniteFactor.gram_cuts` |
| [SupportLimits](../Theoretical/Inverse/SpectralCuts/SupportLimits.lean#L16) | Via II 20.2 · `Tracial.FiniteFactor.support_by_limit`<br>Via P321 · `Tracial.FiniteFactor.positive_support`<br>Via II 20.2 · `Tracial.FiniteFactor.high_cuts` |
| [TraceOrder](../Theoretical/Inverse/SpectralCuts/TraceOrder.lean#L16) | Via P321 · `Tracial.FiniteFactor.trace_nonneg`<br>Via II 20.5 · `Tracial.FiniteFactor.trace_mono`<br>Via II 20.2 · `Tracial.FiniteFactor.trace_upper` `Tracial.FiniteFactor.square_le_trace` |
| [TruncatedInverses](../Theoretical/Inverse/SpectralCuts/TruncatedInverses.lean#L15) | Via II 20.2 · `Tracial.FiniteFactor.cuts_trace` `Tracial.FiniteFactor.positive_cuts` |
| [AdvanceLayer](../Theoretical/Inverse/StackClock/AdvanceLayer.lean#L16) | Via P380 · `Controller.initial_clock` `Controller.advance_clock` `Controller.low_rank` `Controller.scaled_rank` |
| [AggregateCost](../Theoretical/Inverse/StackClock/AggregateCost.lean#L17) | Via P380 · `Controller.cost_terms`<br>P380 · `Controller.Window.total_cost` |
| [BoundaryCost](../Theoretical/Inverse/StackClock/BoundaryCost.lean#L14) | Via P380 · `Controller.count_le_size` `Controller.levels_error` |
| [ColumnNorm](../Theoretical/Inverse/StackClock/ColumnNorm.lean#L17) | Via P380 · `Controller.row_norm`<br>P380 · `Controller.stack_columns`<br>Via P369 · `Controller.InBox.scalar` `Controller.stack_box`<br>Via P380 · `Controller.stack_adj` |
| [DenomPrefix](../Theoretical/Inverse/StackClock/DenomPrefix.lean#L15) | Via P369 · `Controller.clear_prefix` `Controller.Window.clear` |
| [DirectRegisters](../Theoretical/Inverse/StackClock/DirectRegisters.lean#L19) | Via P380 · `Controller.split_layout` `Controller.split_assembled` `Controller.letter_read`<br>Via P369 · `Controller.Window.assembled_box` |
| [FiniteSequence](../Theoretical/Inverse/StackClock/FiniteSequence.lean#L14) | Via P369 · `Controller.first_terms` `Controller.estimate_prefix` |
| [OutPrice](../Theoretical/Inverse/StackClock/OutPrice.lean#L18) | Via P369 · `Controller.Window.paid` `Controller.Window.price` |
| [PackedSequence](../Theoretical/Inverse/StackClock/PackedSequence.lean#L15) | Via P380 · `Controller.size_eq`<br>Via P369 · `Controller.size_pos` `Controller.copies_box`<br>Via P380 · `Controller.copies_small` `Controller.copies_eval` `Controller.copies_count`<br>Via P369 · `Controller.levels_box` |
| [PairFacts](../Theoretical/Inverse/StackClock/PairFacts.lean#L14) | Via P369 · `Controller.pair_minus`<br>Via P380 · `Controller.pair_times` `Controller.pair_star`<br>Via P369 · `Controller.pair_smul` |
| [PileLimit](../Theoretical/Inverse/StackClock/PileLimit.lean#L14) | Via P369 · `Controller.price_height` `Controller.divide_price` |
| [PlateAdjoin](../Theoretical/Inverse/StackClock/PlateAdjoin.lean#L15) | Via P369 · `Controller.qpay` `Controller.pair_missing` `Controller.component_pay` `Controller.stack_pay` |
| [PrefixCount](../Theoretical/Inverse/StackClock/PrefixCount.lean#L15) | Via P369 · `Controller.prefix_step` `Controller.prefix_trace` |
| [PrefixPay](../Theoretical/Inverse/StackClock/PrefixPay.lean#L16) | Via P369 · `Controller.value_repeat` `Controller.Window.amplified` |
| [PriceSequence](../Theoretical/Inverse/StackClock/PriceSequence.lean#L19) | Via P369 · `Controller.copies_trace` `Controller.missing_scalar` `Controller.missing_discount` `Controller.first_deficit` |
| [Quadrant](../Theoretical/Inverse/StackClock/Quadrant.lean#L16) | Via P380 · `Controller.qadd` `Controller.qsmul` `Controller.qzero` `Controller.quad_field`<br>Via P369 · `Controller.InBox.pair` |
| [RegistersNext](../Theoretical/Inverse/StackClock/RegistersNext.lean#L18) | Via P380 · `Controller.Window.paired` `Controller.Window.first_term` `Controller.Window.commutes` |
| [StackColumns](../Theoretical/Inverse/StackClock/StackColumns.lean#L16) | Via P380 · `Controller.top_pull` `Controller.bottom_pull` `Controller.top_cross` `Controller.bottom_cross` |
| [StackCross](../Theoretical/Inverse/StackClock/StackCross.lean#L15) | Via P380 · `Controller.stack_mixed` `Controller.head_levels` `Controller.tail_levels` `Controller.stack_commute` |
| [StackPenalty](../Theoretical/Inverse/StackClock/StackPenalty.lean#L16) | Via P380 · `Controller.count_from_rank` `Controller.built_shift`<br>P380 · `Controller.Window.each_cost` |
| [StackRows](../Theoretical/Inverse/StackClock/StackRows.lean#L16) | Via P380 · `Controller.FrameRules.attach_rows` `Controller.FrameRules.next` `Controller.stack_frame` |
| [StepClock](../Theoretical/Inverse/StackClock/StepClock.lean#L14) | Via P380 · `Controller.failed_clock` |
| [ChooseCoin](../Theoretical/Inverse/Switchboard/ChooseCoin.lean#L16) | P227 · `Clock.Trajectory.seven` |
| [ExceptionalRank](../Theoretical/Inverse/Switchboard/ExceptionalRank.lean#L15) | Via II 6.4 · `Clock.Trajectory.exceptional`<br>II 6.4 · `Clock.Trajectory.assignment`<br>Via II 6.4 · `Clock.Trajectory.cost` |
| [ExchangeAction](../Theoretical/Inverse/Switchboard/ExchangeAction.lean#L16) | Via P227 · `Clock.block_value` `Clock.turn_order` |
| [ExchangeOutput](../Theoretical/Inverse/Switchboard/ExchangeOutput.lean#L15) | Via P357 · `Clock.after_shuffle`<br>P227 · `Clock.Trajectory.output` |
| [ExchangePair](../Theoretical/Inverse/Switchboard/ExchangePair.lean#L14) | Via P227 · `Clock.rotor_skew` `Clock.rotor_orthogonal` `Clock.coin_admissible` `Clock.straight_value` `Clock.crossed_value` `Clock.coin_sum` `Clock.coin_diff` |
| [OrderShuffle](../Theoretical/Inverse/Switchboard/OrderShuffle.lean#L14) | Via P227 · `Clock.shuffle_injective` `Clock.shuffle_permutation`<br>P226 · `Clock.Trajectory.high_value` `Clock.Trajectory.low_error` |
| [PositionDefect](../Theoretical/Inverse/Switchboard/PositionDefect.lean#L14) | Via P227 · `Clock.position_defect` |
| [PositionMap](../Theoretical/Inverse/Switchboard/PositionMap.lean#L14) | Via P227 · `Clock.site_permutation` |
| [ReadPosition](../Theoretical/Inverse/Switchboard/ReadPosition.lean#L13) | Via P227 · `Clock.display_read` `Clock.display_next` `Clock.Trajectory.controls` |
| [ScalarsOnSites](../Theoretical/Inverse/Switchboard/ScalarsOnSites.lean#L14) | Via II 6.4 · `Clock.scalar_diagonal`<br>Via P361 · `Clock.display_mul`<br>Via P227 · `Clock.display_add` `Clock.display_sub`<br>Via P361 · `Clock.display_smul`<br>Via P227 · `Clock.display_one`<br>Via P361 · `Clock.display_pow` |
| [TerminalSite](../Theoretical/Inverse/Switchboard/TerminalSite.lean#L15) | Via II 6.4 · `Clock.display_diagonal` `Clock.first_rank` `Clock.display_norm` |
| [ArithmeticPrice](../Theoretical/Inverse/Switches/ArithmeticPrice.lean#L17) | II 5.1 · `Program.arithmetic_zero`<br>P219 · `Program.arithmetic_charge`<br>II 5.1 · `Program.arithmetic_price` |
| [CircularRoot](../Theoretical/Inverse/Switches/CircularRoot.lean#L19) | Via II 5.1 · `Program.det_of_full`<br>Via P219 · `Program.eval_quartic`<br>P219 · `Program.complex_quartic_zero` |
| [GateBuild](../Theoretical/Inverse/Switches/GateBuild.lean#L16) | II 24.3 · `Program.limited_on`<br>Via II 5.3 · `Program.price_of_residuals` `Program.limiting_of_residuals` |
| [GatePrice](../Theoretical/Inverse/Switches/GatePrice.lean#L16) | Via II 5.3 · `Program.limited_off` `Program.limited_price`<br>Via II 31.1 · `Program.limited_best` |
| [InvariantBlock](../Theoretical/Inverse/Switches/InvariantBlock.lean#L17) | Via II 5.3 · `Program.rank_ker_block` `Program.kernel_frame`<br>II 5.3 · `Program.restrict_unitary` |
| [RestrictProgram](../Theoretical/Inverse/Switches/RestrictProgram.lean#L17) | Via II 5.3 · `Program.cut_charge` `Program.cut_lower` `Program.limited_charge` `Program.limited_read` |
| [SwitchInputs](../Theoretical/Inverse/Switches/SwitchInputs.lean#L17) | Via II 5.1 · `Program.Feasible.switch` `Program.Feasible.switched_off` `Program.Feasible.switched_on` `Program.Feasible.main` `Program.Feasible.aux` `Program.gate_off` `Program.gate_on`<br>Via P219 · `Program.eval_gate` `Program.eval_guarded` `Program.eval_switched`<br>Via II 24.3 · `Program.eval_cross`<br>Via II 5.1 · `Program.limiting_of_strict_zero` |
| [SwitchRank](../Theoretical/Inverse/Switches/SwitchRank.lean#L16) | Via II 5.3 · `Program.intertwine_add` `Program.intertwine_mul` `Program.intertwine_expr` |
| [PhaseProduct](../Theoretical/Inverse/TensorPhases/PhaseProduct.lean#L14) | Via II 24.3 · `Phase.available_mul` `Phase.available_prod` |
| [PhaseSplit](../Theoretical/Inverse/TensorPhases/PhaseSplit.lean#L13) | Via II 24.3 · `Phase.split_phase` |
| [TensorActs](../Theoretical/Inverse/TensorPhases/TensorActs.lean#L16) | Via P338 · `Phase.tensor_rep` |
| [TensorWord](../Theoretical/Inverse/TensorPhases/TensorWord.lean#L16) | Via P338 · `Phase.Realizes.tensor`<br>Via II 24.3 · `Phase.neutral`<br>Via P338 · `Phase.Realizes.repeat` |
| [ControlPacked](../Theoretical/Inverse/TerminalValues/ControlPacked.lean#L21) | Via II 21.2 · `Free.Layout.no_loop`<br>Via P326 · `Free.Layout.packed` |
| [ControlPayment](../Theoretical/Inverse/TerminalValues/ControlPayment.lean#L24) | Via II 21.2 · `Free.Terminals.payment` |
| [CopyCounts](../Theoretical/Inverse/TerminalValues/CopyCounts.lean#L25) | P326 · `Free.Terminals.from_copies` `Free.Terminals.to_copies` |
| [CopyDominates](../Theoretical/Inverse/TerminalValues/CopyDominates.lean#L22) | Via P326 · `Free.Scale.copy` `Free.Scale.select` |
| [CopyIdentity](../Theoretical/Inverse/TerminalValues/CopyIdentity.lean#L23) | Via P326 · `Free.Frame.count` `Free.Layout.count` `Free.Terminals.count` |
| [FrameFree](../Theoretical/Inverse/TerminalValues/FrameFree.lean#L21) | Via II 21.2 · `Free.Frame.key_inj` `Free.diff_prompt` `Free.Frame.no_loop` |
| [FramePacked](../Theoretical/Inverse/TerminalValues/FramePacked.lean#L20) | Via P326 · `Free.Frame.packed` `Free.Tree.check_at` |
| [GraphNames](../Theoretical/Inverse/TerminalValues/GraphNames.lean#L24) | Via II 21.2 · `Free.Terminals.irrefl` `Free.Terminals.unweighted`<br>Via P326 · `Free.Packed.symmetrize` `Free.Terminals.packed` |
| [MatrixValue](../Theoretical/Inverse/TerminalValues/MatrixValue.lean#L25) | Via II 21.2 · `Free.matrix_maximum` |
| [TerminalCut](../Theoretical/Inverse/TerminalValues/TerminalCut.lean#L25) | P326 · `Free.Terminals.trim` `Free.Terminals.price` |
| [ColumnGram](../Theoretical/Inverse/TestGraphs/ColumnGram.lean#L20) | Via P145 · `Compiler.four_values`<br>Via P270 · `Compiler.supports_nonempty`<br>Via P146 · `Compiler.supports_unitary`<br>Via P284 · `Compiler.supports_zero` |
| [Distinguished](../Theoretical/Inverse/TestGraphs/Distinguished.lean#L19) | Via P145 · `Compiler.Row.before_free` `Compiler.Row.next_free` `Compiler.Row.free`<br>Via II 15.2 · `Compiler.Row.variable_bound` `Compiler.Row.use_bound`<br>Via P271 · `Compiler.Row.source_var` |
| [ReferenceSigns](../Theoretical/Inverse/TestGraphs/ReferenceSigns.lean#L20) | Via P520 · `Compiler.tuple_feasible`<br>Via P272 · `Compiler.reference_sign`<br>Via P129 · `Compiler.reference_positive`<br>Via P272 · `Compiler.cross_sign`<br>Via P130 · `Compiler.cross_pos` `Compiler.variable_port`<br>P130 · `Compiler.copy_port` |
| [Zeros](../Theoretical/Inverse/TestGraphs/Zeros.lean#L18) | Via P272 · `Compiler.support_edge` `Compiler.signed_edge` `Compiler.contact_frame` |
| [ExternalLink](../Theoretical/Inverse/Threads/ExternalLink.lean#L16) | Via P230 · `Cubic.place_injective` `Cubic.slot_interval` `Cubic.slot_separation` |
| [ThreadConnection](../Theoretical/Inverse/Threads/ThreadConnection.lean#L14) | Via II 8.1 · `Cubic.inside_thread` `Cubic.along_thread` `Cubic.thread_connected` |
| [ThreadDegree](../Theoretical/Inverse/Threads/ThreadDegree.lean#L16) | P230 · `Cubic.thread_degree` |
| [ThreadGirth](../Theoretical/Inverse/Threads/ThreadGirth.lean#L16) | P230 · `Cubic.thread_wide` |
| [ThreadReturn](../Theoretical/Inverse/Threads/ThreadReturn.lean#L20) | P230 · `Cubic.thread_return` |
| [ThreadScore](../Theoretical/Inverse/Threads/ThreadScore.lean#L20) | Via P230 · `Cubic.rank_to_score` `Cubic.score_le_of_rank` |
| [ThreadTables](../Theoretical/Inverse/Threads/ThreadTables.lean#L21) | Via II 8.1 · `Cubic.thread_extend`<br>Via P230 · `Cubic.thread_restrict`<br>Via II 8.1 · `Cubic.thread_rank` |
| [ThreadTransfer](../Theoretical/Inverse/Threads/ThreadTransfer.lean#L19) | Via II 8.1 · `Cubic.thread_transfer` |
| [PaddedBuild](../Theoretical/Inverse/ThresholdWriter/PaddedBuild.lean#L16) | Via II 22.1 · `Minimum.reserved_write`<br>Via P335 · `Minimum.reserved_extension` |
| [PaddedList](../Theoretical/Inverse/ThresholdWriter/PaddedList.lean#L17) | Via II 22.1 · `Minimum.reserve_price`<br>P335 · `Minimum.same_window` |
| [PaddedTerms](../Theoretical/Inverse/ThresholdWriter/PaddedTerms.lean#L17) | Via II 22.1 · `Minimum.reserve_value`<br>P335 · `Minimum.reserve_multiplicity`<br>Via II 22.1 · `Minimum.reserve_bound` |
| [BasePrice](../Theoretical/Inverse/Timetable/BasePrice.lean#L17) | Via II 31.3 · `Controller.UnitStream.tariff_range` `Controller.UnitStream.payout_nonneg` `Controller.UnitStream.payout_shift` |
| [DiscountFactor](../Theoretical/Inverse/Timetable/DiscountFactor.lean#L17) | Via II 31.3 · `Controller.factor_ratio` `Controller.factor_ok` `Controller.radix_bound` `Controller.price_ok` |
| [DiscountZero](../Theoretical/Inverse/Timetable/DiscountZero.lean#L19) | Via P369 · `Controller.UnitStream.payouts`<br>Via P400 · `Controller.UnitStream.payout_sum`<br>Via P369 · `Controller.UnitStream.tariff_eq` |
| [EstimateAll](../Theoretical/Inverse/Timetable/EstimateAll.lean#L21) | Via P374 · `Controller.Costs.all_times`<br>P374 · `Controller.scheduled_bound` |
| [Exponential](../Theoretical/Inverse/Timetable/Exponential.lean#L16) | Via P374 · `Controller.times64` `Controller.absorb` `Controller.scale_absorb` |
| [FiniteInputs](../Theoretical/Inverse/Timetable/FiniteInputs.lean#L17) | II 28.1 · `Controller.Supplies.prefix_multiples`<br>Via P369 · `Controller.Supplies.prefix` |
| [PayoutTail](../Theoretical/Inverse/Timetable/PayoutTail.lean#L17) | Via P400 · `Controller.time_step` `Controller.UnitStream.tail_ratio`<br>P400 · `Controller.UnitStream.tail_time` `Controller.UnitStream.tail_index` |
| [TimesBasic](../Theoretical/Inverse/Timetable/TimesBasic.lean#L17) | Via II 32.1 · `Controller.start_le` `Controller.at_end`<br>Via P369 · `Controller.epoch_le`<br>Via P374 · `Controller.epoch_right` `Controller.epoch_left`<br>Via P369 · `Controller.epoch_eq`<br>Via P374 · `Controller.epoch_pay` |
| [TimesCover](../Theoretical/Inverse/Timetable/TimesCover.lean#L17) | Via P374 · `Controller.inside_segment`<br>Via P369 · `Controller.epoch_inside`<br>Via P374 · `Controller.stream_tick` `Controller.stream_inside`<br>Via P369 · `Controller.UnitStream.sparse` |
| [ProjectionTrace](../Theoretical/Inverse/TraceConvergence/ProjectionTrace.lean#L14) | Via P312 · `Tracial.FiniteFactor.proj_ball`<br>Via II 20.2 · `Tracial.proj_square` `Tracial.FiniteFactor.compressed_trace`<br>Via P321 · `Tracial.FiniteFactor.proj_trace_le` |
| [RisingLimits](../Theoretical/Inverse/TraceConvergence/RisingLimits.lean#L14) | Via P312 · `Tracial.FiniteFactor.rising_cauchy` |
| [TraceConvergence](../Theoretical/Inverse/TraceConvergence/TraceConvergence.lean#L15) | Via II 20.2 · `Tracial.FiniteFactor.ball_limit` `Tracial.FiniteFactor.limit_const` `Tracial.FiniteFactor.limit_single`<br>Via II 20.3 · `Tracial.LimitTwo.length`<br>Via II 20.2 · `Tracial.LimitTwo.square` `Tracial.LimitTwo.eq_of_eventually`<br>Via P312 · `Tracial.LimitTwo.adjoint`<br>Via II 20.3 · `Tracial.LimitTwo.scale`<br>Via II 20.2 · `Tracial.LimitTwo.add` `Tracial.LimitTwo.sub` |
| [TraceProducts](../Theoretical/Inverse/TraceConvergence/TraceProducts.lean#L14) | Via II 20.2 · `Tracial.LimitTwo.mul_left` `Tracial.LimitTwo.mul_right`<br>Via P312 · `Tracial.LimitTwo.mul`<br>Via II 20.3 · `Tracial.LimitTwo.bound`<br>Via P312 · `Tracial.LimitTwo.trace`<br>Via II 20.3 · `Tracial.FiniteFactor.length_cauchy` |
| [CompareLarge](../Theoretical/Inverse/TraceGate/CompareLarge.lean#L13) | II 20.4 · `RankRing.lower_comparison` `RankRing.upper_comparison` |
| [CompareSmall](../Theoretical/Inverse/TraceGate/CompareSmall.lean#L15) | Via II 20.4 · `RankRing.witness_cost` `RankRing.slot_lower` `RankRing.slot_upper` |
| [CostScalar](../Theoretical/Inverse/TraceGate/CostScalar.lean#L13) | Via II 20.4 · `RankRing.lower_scalar` `RankRing.upper_scalar` |
| [OneSpace](../Theoretical/Inverse/TraceGate/OneSpace.lean#L15) | Via II 20.4 · `RankRing.one_space`<br>Via P320 · `RankRing.OneSpace.right` `RankRing.OneSpace.left` |
| [RoundOne](../Theoretical/Inverse/TraceGate/RoundOne.lean#L14) | Via II 20.4 · `RankRing.rank_reverse` `RankRing.drop_bound` |
| [SlotColumns](../Theoretical/Inverse/TraceGate/SlotColumns.lean#L14) | Via II 20.5 · `RankRing.rank_repeated` `RankRing.flat_zone` |
| [SlotCount](../Theoretical/Inverse/TraceGate/SlotCount.lean#L13) | Via II 20.4 · `RankRing.slot_count`<br>Via II 20.5 · `RankRing.zone_rank` |
| [BoundedMultiplier](../Theoretical/Inverse/TraceMetric/BoundedMultiplier.lean#L16) | Via II 20.3 · `Tracial.FiniteFactor.rescale` `Tracial.FiniteFactor.mul_cont` |
| [CrossPair](../Theoretical/Inverse/TraceMetric/CrossPair.lean#L16) | Via II 20.3 · `Tracial.FiniteFactor.qreal` `Tracial.FiniteFactor.pair_bound` |
| [ProbeBounds](../Theoretical/Inverse/TraceMetric/ProbeBounds.lean#L16) | Via II 20.3 · `Tracial.FiniteFactor.trial_diff` `Tracial.FiniteFactor.test_change` |
| [RootTriangle](../Theoretical/Inverse/TraceMetric/RootTriangle.lean#L16) | Via II 20.3 · `Tracial.FiniteFactor.length_add`<br>Via P312 · `Tracial.FiniteFactor.length_diff`<br>Via II 20.2 · `Tracial.FiniteFactor.length_neg` `Tracial.FiniteFactor.length_sub`<br>Via P312 · `Tracial.FiniteFactor.through` |
| [StarBall](../Theoretical/Inverse/TraceMetric/StarBall.lean#L16) | Via II 20.2 · `Tracial.FiniteFactor.star_ball` `Tracial.FiniteFactor.right_ball` |
| [TraceExpansions](../Theoretical/Inverse/TraceMetric/TraceExpansions.lean#L16) | Via II 20.2 · `Tracial.FiniteFactor.trace_sub`<br>Via P312 · `Tracial.FiniteFactor.adjoint_len`<br>Via II 20.3 · `Tracial.FiniteFactor.cross` `Tracial.FiniteFactor.qadd` `Tracial.FiniteFactor.qsub` |
| [TracePair](../Theoretical/Inverse/TraceMetric/TracePair.lean#L16) | Via II 32.1 · `Tracial.FiniteFactor.star_scale`<br>Via II 20.3 · `Tracial.FiniteFactor.qscale` `Tracial.FiniteFactor.pair_scale` `Tracial.FiniteFactor.length_sq` `Tracial.FiniteFactor.length_zero` `Tracial.nonneg_length` |
| [TraceTriangle](../Theoretical/Inverse/TraceMetric/TraceTriangle.lean#L16) | Via II 20.3 · `Tracial.FiniteFactor.length_scale`<br>Via P312 · `Tracial.FiniteFactor.length_star`<br>Via II 20.3 · `Tracial.FiniteFactor.left_ball`<br>Via P312 · `Tracial.FiniteFactor.ball_iff` |
| [ImageBound](../Theoretical/Inverse/TraceNormalization/ImageBound.lean#L18) | II 20.3 · `RankRing.bounded_representative` |
| [IntegerUnitary](../Theoretical/Inverse/TraceNormalization/IntegerUnitary.lean#L16) | Via P315 · `RankRing.rotate_unitary`<br>P315 · `RankRing.rational_unitaries` |
| [ProjectionOrder](../Theoretical/Inverse/TraceNormalization/ProjectionOrder.lean#L14) | Via II 20.3 · `RankRing.contraction_under` `RankRing.contraction_over` `RankRing.unit_spectral_split` `RankRing.above_unit_norm` |
| [SpectralRounding](../Theoretical/Inverse/TraceNormalization/SpectralRounding.lean#L16) | Via II 20.3 · `RankRing.rounded_projection_error` `RankRing.positive_re_agrees` |
| [StripApproximation](../Theoretical/Inverse/TraceNormalization/StripApproximation.lean#L14) | Via II 20.3 · `RankRing.strip_sandwich` `RankRing.additive_mono` `RankRing.step_error` |
| [TraceAgreement](../Theoretical/Inverse/TraceNormalization/TraceAgreement.lean#L16) | Via II 20.3 · `RankRing.all_re_agree` `RankRing.additive_trace_agrees` |
| [UniformEstimates](../Theoretical/Inverse/TraceNormalization/UniformEstimates.lean#L14) | Via II 20.3 · `RankRing.Tower.controlled.zero` `RankRing.Tower.controlled.add` `RankRing.Tower.controlled.sub` `RankRing.Tower.controlled.mul` `RankRing.Tower.controlled.adj` `RankRing.Tower.controlled.scale` `RankRing.Tower.controlled.of_unitary` `RankRing.Tower.controlled.scalar` |
| [CountCuts](../Theoretical/Inverse/TracePadding/CountCuts.lean#L14) | Via II 19.3 · `Program.total_higher` `Program.total_negative` `Program.padded_higher` |
| [CutDecomposition](../Theoretical/Inverse/TracePadding/CutDecomposition.lean#L14) | Via II 19.3 · `Program.below_support` `Program.cut_expansion` `Program.total_expansion` |
| [SmallRemainder](../Theoretical/Inverse/TracePadding/SmallRemainder.lean#L14) | Via II 19.3 · `Program.total_abs`<br>II 19.3 · `Program.padded_difference` |
| [SumByCounts](../Theoretical/Inverse/TracePadding/SumByCounts.lean#L15) | II 19.3 · `Program.padded_spectrum` |
| [ClosedCeiling](../Theoretical/Inverse/TraceRange/ClosedCeiling.lean#L15) | P312 · `Tracial.FiniteFactor.maximal_projection` |
| [DiffuseCriterion](../Theoretical/Inverse/TraceRange/DiffuseCriterion.lean#L16) | II 20.2 · `Tracial.FiniteFactor.no_minimal` `Tracial.FiniteFactor.of_no_minimal` |
| [TraceInterval](../Theoretical/Inverse/TraceRange/TraceInterval.lean#L15) | Via II 20.2 · `Tracial.FiniteFactor.small_corner`<br>II 20.2 · `Tracial.FiniteFactor.traces` |
| [TraceSmall](../Theoretical/Inverse/TraceRange/TraceSmall.lean#L14) | II 20.1 · `Tracial.small_from_range` |
| [TraceSplitting](../Theoretical/Inverse/TraceRange/TraceSplitting.lean#L13) | II 20.2 · `Tracial.small_from_splitting` |
| [FloorTrace](../Theoretical/Inverse/TraceScale/FloorTrace.lean#L19) | Via P316 · `Tracial.flag_range`<br>Via P311 · `Tracial.flag_rank`<br>Via P316 · `Tracial.flag_mul` |
| [OrderedDiagonal](../Theoretical/Inverse/TraceScale/OrderedDiagonal.lean#L17) | Via P316 · `Tracial.initial_projector`<br>Via P311 · `Tracial.initial_rank`<br>Via P316 · `Tracial.initial_product` |
| [EvaluateRank](../Theoretical/Inverse/Transfer/EvaluateRank.lean#L15) | Via II 20.5 · `RankRing.reduce_eval` |
| [ExtractModel](../Theoretical/Inverse/Transfer/ExtractModel.lean#L13) | Via P316 · `RankRing.quotient_model` |
| [RankLiftUnit](../Theoretical/Inverse/Transfer/RankLiftUnit.lean#L14) | Via II 20.3 · `RankRing.unit_lift` |
| [SelectRank](../Theoretical/Inverse/Transfer/SelectRank.lean#L13) | Via P316 · `RankRing.rank_limit_zero` |
| [Semantics](../Theoretical/Inverse/Transfer/Semantics.lean#L14) | Via II 20.3 · `RankRing.rational_value`<br>Via P316 · `RankRing.polynomial_map`<br>Via II 20.3 · `RankRing.unitary_map` |
| [UniformResidual](../Theoretical/Inverse/Transfer/UniformResidual.lean#L14) | Via P316 · `RankRing.unitary_rows` |
| [CharacterTable](../Theoretical/Inverse/WordPrinter/CharacterTable.lean#L16) | Via II 32.1 · `Counter.table_for` `Counter.table` |
| [ClockDelay](../Theoretical/Inverse/WordPrinter/ClockDelay.lean#L17) | Via II 32.1 · `Counter.delay_computable`<br>P369 · `Counter.delay_lower` |
| [MoveTime](../Theoretical/Inverse/WordPrinter/MoveTime.lean#L17) | Via II 32.1 · `Counter.measure_body`<br>Via P368 · `Counter.turn_program` |
| [NewMeasuredRun](../Theoretical/Inverse/WordPrinter/NewMeasuredRun.lean#L14) | Via II 32.1 · `Counter.measure_steps` |
| [OneLetter](../Theoretical/Inverse/WordPrinter/OneLetter.lean#L17) | Via II 32.1 · `Counter.testAt_computable` `Counter.sing_one` `Counter.one_letter` |
| [RowBody](../Theoretical/Inverse/WordPrinter/RowBody.lean#L17) | Via II 32.1 · `Counter.row_body` |
| [RowClock](../Theoretical/Inverse/WordPrinter/RowClock.lean#L17) | Via II 32.1 · `Counter.stream_of_run`<br>P368 · `Counter.stream` |
| [ShiftRegisters](../Theoretical/Inverse/WordPrinter/ShiftRegisters.lean#L15) | Via II 32.1 · `Counter.push_step` `Counter.tick` `Counter.after_tick` |
| [TypeRow](../Theoretical/Inverse/WordPrinter/TypeRow.lean#L16) | Via II 32.1 · `Counter.type_row` |
| [WordLoop](../Theoretical/Inverse/WordPrinter/WordLoop.lean#L16) | Via II 32.1 · `Counter.word_loop` |
| [BundleLaws](../Theoretical/Inverse/Words/BundleLaws.lean#L16) | Via I 21.1 · `Short.sum_finite_list`<br>Via P297 · `Short.defects_numerator`<br>Via P264 · `Short.defects_append` `Short.defects_flat`<br>P264 · `Short.restrict_feasible`<br>Via II 22.1 · `Short.together_feasible`<br>Via P264 · `Short.private_wire`<br>Via II 14.2 · `Short.private_output`<br>P264 · `Short.private_charge` `Short.bundle_charge`<br>Via II 14.2 · `Short.bundle_length` |
| [ChainBuild](../Theoretical/Inverse/Words/ChainBuild.lean#L14) | P162 · `Short.chain_exact` |
| [ChainEstimate](../Theoretical/Inverse/Words/ChainEstimate.lean#L13) | Via P264 · `Short.head_error`<br>P264 · `Short.chain_charge` |
| [ChainTotal](../Theoretical/Inverse/Words/ChainTotal.lean#L17) | Via I 12.2 · `Short.wordPrice_nonneg`<br>II 14.2 · `Short.chains_error`<br>Via II 14.2 · `Short.chains_exact` |
| [ChainWire](../Theoretical/Inverse/Words/ChainWire.lean#L14) | Via P264 · `Short.empty_output` `Short.head_output` `Short.head_charge` `Short.head_decompose`<br>Via II 14.2 · `Short.chain_size` |
| [WordTerms](../Theoretical/Inverse/Words/WordTerms.lean#L14) | Via P162 · `Short.word_mem`<br>Via II 22.1 · `Short.word_append` `Short.turned` `Short.polynomial_add` `Short.term_times` `Short.polynomial_mul` `Short.polynomial_star` `Short.expand_value` |
| [CarryThirds](../Theoretical/Inverse/WorkedValues/CarryThirds.lean#L10) | II 4.2 · `Program.path_thirds` |
| [DenseEntries](../Theoretical/Inverse/WorkedValues/DenseEntries.lean#L10) | II 9.1 · `Joint.dense_entries` |
| [OrderExample](../Theoretical/Inverse/WorkedValues/OrderExample.lean#L10) | II 2.1 · `Joint.four_and_six` |
| [PeriodExample](../Theoretical/Inverse/WorkedValues/PeriodExample.lean#L10) | II 11.1 · `Joint.minimum_without_period` |
| [PrivateProduct](../Theoretical/Inverse/WorkedValues/PrivateProduct.lean#L13) | II 14.2 · `Short.repeated_product` |
| [VanishingNorm](../Theoretical/Inverse/WorkedValues/VanishingNorm.lean#L13) | II 14.1 · `Short.full_rank_limit` |

</details>

<details>
<summary>Volume III · 2,040 theorems</summary>

| Source | Declarations and uses |
| --- | --- |
| [EntryOperations](../Theoretical/Bounds/AlgebraicFrames/EntryOperations.lean#L18) | Via III 3.1 · `Bounds.AlgFrame.entry_add` `Bounds.AlgFrame.entry_star` `Bounds.AlgFrame.entry_mul` `Bounds.AlgFrame.entry_scale` `Bounds.AlgFrame.entry_sum` |
| [FrameEntries](../Theoretical/Bounds/AlgebraicFrames/FrameEntries.lean#L21) | Via III 3.1 · `Bounds.AlgFrame.alg_I` `Bounds.AlgFrame.alg_coe` `Bounds.AlgFrame.alg_parts` `Bounds.AlgFrame.alg_entry`<br>III 3.1 · `Bounds.AlgFrame.fixed_entry`<br>Via III 3.1 · `Bounds.AlgFrame.parts` |
| [FrameSamples](../Theoretical/Bounds/AlgebraicFrames/FrameSamples.lean#L14) | Via III 3.1 · `Bounds.AlgFrame.property` `Bounds.AlgFrame.representatives` `Bounds.AlgFrame.seq_mem` `Bounds.AlgFrame.converges` `Bounds.AlgFrame.algebraic` `Bounds.AlgFrame.agrees` `Bounds.AlgFrame.fixed` |
| [FrameScalars](../Theoretical/Bounds/AlgebraicFrames/FrameScalars.lean#L17) | Via III 3.1 · `Bounds.AlgFrame.plus` `Bounds.AlgFrame.times` `Bounds.AlgFrame.minus` `Bounds.AlgFrame.subtract` `Bounds.AlgFrame.order` `Bounds.AlgFrame.floor_algebraic` |
| [SampleBlocks](../Theoretical/Bounds/AlgebraicFrames/SampleBlocks.lean#L18) | Via III 3.1 · `Bounds.AlgFrame.fixed_block` `Bounds.AlgFrame.fixed_I` `Bounds.AlgFrame.column_sum` `Bounds.AlgFrame.gram` `Bounds.AlgFrame.block_scale` |
| [SampleTests](../Theoretical/Bounds/AlgebraicFrames/SampleTests.lean#L19) | III 3.1 · `Bounds.AlgFrame.samples_ortho`<br>Via III 3.1 · `Bounds.AlgFrame.samples_cross`<br>III 3.1 · `Bounds.AlgFrame.samples_interval` `Bounds.AlgFrame.samples_radial` `Bounds.AlgFrame.algebraic_cross` |
| [AnchorNeighbor](../Theoretical/Bounds/AnchorLength/AnchorNeighbor.lean#L15) | III 22.2 · `Bounds.Anchor.anchor_neighbors` `Bounds.Anchor.sign_distance` |
| [LengthSquare](../Theoretical/Bounds/AnchorLength/LengthSquare.lean#L16) | Via III 22.2 · `Bounds.Anchor.length_to_square` `Bounds.Anchor.square_to_length` |
| [RadialDirection](../Theoretical/Bounds/AnchorLength/RadialDirection.lean#L17) | Via III 22.2 · `Bounds.Anchor.radial_change` `Bounds.Anchor.radial_band`<br>P534 · `Bounds.Anchor.radial_length` |
| [AxisIsometry](../Theoretical/Bounds/Anchors/AxisIsometry.lean#L16) | Via P533 · `Bounds.Anchor.based_difference`<br>Via III 22.2 · `Bounds.Anchor.axis_inner` `Bounds.Anchor.basis_preserves_inner` `Bounds.Anchor.anchor_isometry` |
| [DirectFrame](../Theoretical/Bounds/Anchors/DirectFrame.lean#L14) | Via III 22.2 · `Bounds.Anchor.pair_coordinates` `Bounds.Anchor.direct_coordinates` |
| [LengthPair](../Theoretical/Bounds/Anchors/LengthPair.lean#L16) | Via III 22.2 · `Bounds.Anchor.square_split` `Bounds.Anchor.length_pair` `Bounds.Anchor.antipodal` |
| [Reflected](../Theoretical/Bounds/Anchors/Reflected.lean#L15) | Via III 22.2 · `Bounds.Anchor.residual_model` |
| [Residual](../Theoretical/Bounds/Anchors/Residual.lean#L17) | Via III 22.2 · `Bounds.Anchor.anchor_inner` `Bounds.Anchor.residual_perp` `Bounds.Anchor.residual_length` |
| [SignAxis](../Theoretical/Bounds/Anchors/SignAxis.lean#L14) | Via P528 · `Bounds.Anchor.sign_sq`<br>Via P534 · `Bounds.Anchor.sign_abs`<br>Via III 22.2 · `Bounds.Anchor.scaled_norm` `Bounds.Anchor.signed_length`<br>P534 · `Bounds.Anchor.change_target` `Bounds.Anchor.abs_change` |
| [SpanSplit](../Theoretical/Bounds/Anchors/SpanSplit.lean#L14) | Via III 22.2 · `Bounds.Anchor.plane_dimension` `Bounds.Anchor.coordinates` `Bounds.Anchor.count_remaining` `Bounds.Anchor.remaining_coordinates` |
| [BasisEnergy](../Theoretical/Bounds/BasisChange/BasisEnergy.lean#L16) | Via III 18.2 · `Bounds.Budget.rotated_energy` `Bounds.Budget.edge_energy` |
| [CellIntegral](../Theoretical/Bounds/BasisChange/CellIntegral.lean#L11) | P511 · `Bounds.Budget.split_integral` |
| [EdgeRotationMap](../Theoretical/Bounds/BasisChange/EdgeRotationMap.lean#L15) | Via III 18.2 · `Bounds.Budget.test_block` `Bounds.Budget.test_rotation` |
| [FrameRotation](../Theoretical/Bounds/BasisChange/FrameRotation.lean#L15) | Via III 18.2 · `Bounds.Budget.sandwich_rotation` `Bounds.Budget.rotation_corner`<br>P511 · `Bounds.Budget.frame_change` |
| [InertiaRotation](../Theoretical/Bounds/BasisChange/InertiaRotation.lean#L20) | III 18.2 · `Bounds.Budget.inertia_rotation` |
| [IntervalMasks](../Theoretical/Bounds/BasisChange/IntervalMasks.lean#L18) | P511 · `Bounds.Budget.spectral_interval` `Bounds.Budget.price_thresholds` |
| [PriceSum](../Theoretical/Bounds/BasisChange/PriceSum.lean#L19) | III 18.2 · `Bounds.Budget.price_sum` |
| [RetainedChange](../Theoretical/Bounds/BasisChange/RetainedChange.lean#L18) | III 18.2 · `Bounds.Budget.retained_charge` |
| [RotationNorm](../Theoretical/Bounds/BasisChange/RotationNorm.lean#L15) | Via III 18.2 · `Bounds.Budget.input_rotation` `Bounds.Budget.target_rotation` |
| [ScaleRotation](../Theoretical/Bounds/BasisChange/ScaleRotation.lean#L16) | Via P511 · `Bounds.Budget.conjugate_root`<br>P511 · `Bounds.Budget.natural_rotation` |
| [SpectralChange](../Theoretical/Bounds/BasisChange/SpectralChange.lean#L16) | Via P511 · `Bounds.Inertia.positive_transport` `Bounds.Inertia.square_transport`<br>P511 · `Bounds.Inertia.index_transport` |
| [BinaryLog](../Theoretical/Bounds/Binary/BinaryLog.lean#L14) | Via III 9.2 · `Bounds.Local.log_square`<br>P443 · `Bounds.Local.binary_log` |
| [CellMass](../Theoretical/Bounds/Binary/CellMass.lean#L14) | Via P444 · `Bounds.Local.mem_cell` `Bounds.Local.cell_self` `Bounds.Local.cell_symm`<br>Via III 9.2 · `Bounds.Local.cell_eq`<br>Via P444 · `Bounds.Local.positive_size` `Bounds.Local.positive_mass`<br>Via P443 · `Bounds.Local.mem_past`<br>Via III 9.2 · `Bounds.Local.side_nonempty` `Bounds.Local.positive_side` `Bounds.Local.positive_share` `Bounds.Local.side_sum` `Bounds.Local.share_sum` |
| [Centering](../Theoretical/Bounds/Binary/Centering.lean#L14) | Via P444 · `Bounds.Local.equal_sides` `Bounds.Local.fair_bias` |
| [ChainCost](../Theoretical/Bounds/Binary/ChainCost.lean#L16) | P443 · `Bounds.Local.chain_cost`<br>Via P444 · `Bounds.Local.bias_cost` |
| [Conditional](../Theoretical/Bounds/Binary/Conditional.lean#L14) | Via III 9.2 · `Bounds.Local.tower`<br>P444 · `Bounds.Local.average_known`<br>Via III 9.2 · `Bounds.Local.average_side` |
| [EntropyStep](../Theoretical/Bounds/Binary/EntropyStep.lean#L15) | Via III 9.2 · `Bounds.Local.next_surprise`<br>Via P443 · `Bounds.Local.cost_step` |
| [ParentWeights](../Theoretical/Bounds/Binary/ParentWeights.lean#L14) | Via III 9.2 · `Bounds.Local.share_lt_one`<br>Via P445 · `Bounds.Local.bias_bound`<br>Via P444 · `Bounds.Local.bias_square` `Bounds.Local.signal_square` `Bounds.Local.signal_identity` `Bounds.Local.predictable_bias` `Bounds.Local.earlier_signal` `Bounds.Local.centered`<br>Via III 9.2 · `Bounds.Local.next_cell` |
| [PastOrder](../Theoretical/Bounds/Binary/PastOrder.lean#L14) | Via P443 · `Bounds.Local.idx_inj`<br>Via P444 · `Bounds.Local.earlier`<br>Via P443 · `Bounds.Local.telescope` `Bounds.Local.full_size` `Bounds.Local.empty_size` |
| [RevealSum](../Theoretical/Bounds/Binary/RevealSum.lean#L15) | Via III 9.2 · `Bounds.Local.moment_add` `Bounds.Local.moment_scale`<br>Via P444 · `Bounds.Local.moment_const`<br>Via III 9.2 · `Bounds.Local.moment_le`<br>Via P443 · `Bounds.Local.moment_sum`<br>Via P444 · `Bounds.Local.row_mass` |
| [BlockSum](../Theoretical/Bounds/Box/BlockSum.lean#L18) | Via P490 · `Bounds.Panels.Box.coord`<br>Via P491 · `Bounds.Panels.Box.product`<br>Via III 15.1 · `Bounds.Panels.Box.rebuild` `Bounds.Panels.Box.stack_entries` |
| [BoxBasis](../Theoretical/Bounds/Box/BoxBasis.lean#L20) | Via P492 · `Bounds.Panels.Box.iso`<br>Via P490 · `Bounds.Panels.Box.clique` `Bounds.Panels.Box.size` `Bounds.Panels.Box.cover` `Bounds.Panels.Box.space_entries` |
| [BoxCoordinates](../Theoretical/Bounds/Box/BoxCoordinates.lean#L17) | Via P490 · `Bounds.Panels.zero_row` `Bounds.Panels.port_eq` |
| [BoxCover](../Theoretical/Bounds/Box/BoxCover.lean#L18) | Via P490 · `Bounds.Panels.display_repeat`<br>Via III 15.1 · `Bounds.Panels.box_of_axes` |
| [FixedPlane](../Theoretical/Bounds/Box/FixedPlane.lean#L17) | Via III 15.1 · `Bounds.Panels.flat_eq`<br>Via P490 · `Bounds.Panels.flat_annihilate` |
| [FlatPlane](../Theoretical/Bounds/Box/FlatPlane.lean#L17) | Via III 15.1 · `Bounds.Panels.flat_left`<br>Via P490 · `Bounds.Panels.flat_proj` `Bounds.Panels.flat_rank`<br>Via P492 · `Bounds.Panels.flat_field` |
| [MapCoordinates](../Theoretical/Bounds/Box/MapCoordinates.lean#L19) | Via III 15.1 · `Bounds.Panels.choose_meters` |
| [OrthogonalBlocks](../Theoretical/Bounds/Box/OrthogonalBlocks.lean#L18) | Via P490 · `Bounds.Panels.transport_map`<br>Via III 15.1 · `Bounds.Panels.local_unit` `Bounds.Panels.recover_map` |
| [ReadBox](../Theoretical/Bounds/Box/ReadBox.lean#L22) | Via III 15.1 · `Bounds.Panels.display_tuple`<br>Via P490 · `Bounds.Panels.repeated_tuple` |
| [RebaseBox](../Theoretical/Bounds/Box/RebaseBox.lean#L20) | Via III 15.1 · `Bounds.Panels.choose_origin` |
| [RowSurjection](../Theoretical/Bounds/Box/RowSurjection.lean#L16) | Via III 15.1 · `Bounds.Panels.factor_surjective` `Bounds.Panels.column_fixed` |
| [StandardBox](../Theoretical/Bounds/Box/StandardBox.lean#L16) | Via P492 · `Bounds.Panels.tag_box`<br>P490 · `Bounds.Panels.standard_frame` |
| [BudgetWindow](../Theoretical/Bounds/Budget/BudgetWindow.lean#L20) | P510 · `Bounds.Budget.budget_window` |
| [CodeInverse](../Theoretical/Bounds/Budget/CodeInverse.lean#L20) | P508 · `Bounds.Budget.code_unpack` `Bounds.Budget.unpack_hermitian` `Bounds.Budget.unpack_code`<br>Via P508 · `Bounds.Budget.sandwich_hermitian`<br>Via P510 · `Bounds.Budget.compress_hermitian`<br>P508 · `Bounds.Budget.herm_dim` |
| [CodeNorm](../Theoretical/Bounds/Budget/CodeNorm.lean#L21) | P508 · `Bounds.Budget.norm_code_sq` |
| [EdgeFold](../Theoretical/Bounds/Budget/EdgeFold.lean#L24) | P508 · `Bounds.Budget.edge_entry` `Bounds.Budget.edge_fold`<br>Via P510 · `Bounds.Budget.vanish_test` |
| [InertiaDimension](../Theoretical/Bounds/Budget/InertiaDimension.lean#L17) | Via P513 · `Bounds.Inertia.index_width` `Bounds.Inertia.index_zero` |
| [CalibrationPair](../Theoretical/Bounds/Calibration/CalibrationPair.lean#L20) | Via III 15.1 · `Bounds.Panels.left_length` `Bounds.Panels.right_length`<br>Via P491 · `Bounds.Panels.left_shape` `Bounds.Panels.right_shape` `Bounds.Panels.left_zero` `Bounds.Panels.column_pair` |
| [CalibrationWrite](../Theoretical/Bounds/Calibration/CalibrationWrite.lean#L19) | Via III 15.1 · `Bounds.Panels.pair_grams`<br>Via P491 · `Bounds.Panels.stage_order` |
| [CommonOrigin](../Theoretical/Bounds/Calibration/CommonOrigin.lean#L18) | Via III 15.1 · `Bounds.Panels.origin_ne` `Bounds.Panels.between_outputs`<br>III 15.1 · `Bounds.Panels.unit_arcs` |
| [Multiplication](../Theoretical/Bounds/Calibration/Multiplication.lean#L19) | Via III 15.1 · `Bounds.Panels.triangle_mid` `Bounds.Panels.triangle_last`<br>III 15.1 · `Bounds.Panels.triangle_law`<br>Via P490 · `Bounds.Panels.Action.triangles` |
| [UniqueReading](../Theoretical/Bounds/Calibration/UniqueReading.lean#L18) | Via III 15.1 · `Bounds.Panels.same_target` `Bounds.Panels.same_source`<br>III 15.1 · `Bounds.Panels.arc_value` `Bounds.Panels.one_tuple` |
| [UnitLaws](../Theoretical/Bounds/Calibration/UnitLaws.lean#L18) | Via III 15.1 · `Bounds.Panels.relation_left` `Bounds.Panels.relation_right`<br>Via P490 · `Bounds.Panels.Action.related` `Bounds.Panels.Action.feasible` |
| [BracketBasis](../Theoretical/Bounds/CertifiedFrames/BracketBasis.lean#L12) | Via III 11.1 · `Bounds.FrameCode.box_certified` |
| [BracketPrecision](../Theoretical/Bounds/CertifiedFrames/BracketPrecision.lean#L13) | Via III 11.1 · `Bounds.FrameCode.digit_approximation` |
| [PositiveSearch](../Theoretical/Bounds/CertifiedFrames/PositiveSearch.lean#L18) | Via III 11.1 · `Bounds.FrameCode.real_entry` `Bounds.FrameCode.has_code` `Bounds.FrameCode.oracle_records` `Bounds.FrameCode.pivot_available` `Bounds.FrameCode.pivot_positive` |
| [RationalNearest](../Theoretical/Bounds/CertifiedFrames/RationalNearest.lean#L16) | Via III 11.1 · `Bounds.FrameCode.mesh_real` `Bounds.FrameCode.mesh_error` `Bounds.FrameCode.integer_answer` |
| [SampleBudget](../Theoretical/Bounds/CertifiedFrames/SampleBudget.lean#L10) | Via III 11.1 · `Bounds.FrameCode.tolerance_cast` `Bounds.FrameCode.tolerance_pos` `Bounds.FrameCode.tolerance_one` `Bounds.FrameCode.refine_bound` `Bounds.FrameCode.sample_bounds` `Bounds.FrameCode.sample_difference` |
| [SampleElimination](../Theoretical/Bounds/CertifiedFrames/SampleElimination.lean#L16) | Via III 11.1 · `Bounds.FrameCode.sample_elimination` `Bounds.FrameCode.sample_column` |
| [SampleInverse](../Theoretical/Bounds/CertifiedFrames/SampleInverse.lean#L10) | Via III 11.1 · `Bounds.FrameCode.lower_le` `Bounds.FrameCode.lower_pos` `Bounds.FrameCode.sample_reciprocal` |
| [SampleProduct](../Theoretical/Bounds/CertifiedFrames/SampleProduct.lean#L10) | Via III 11.1 · `Bounds.FrameCode.sample_product` |
| [SampleRoot](../Theoretical/Bounds/CertifiedFrames/SampleRoot.lean#L10) | Via III 11.1 · `Bounds.FrameCode.sqrt_bounds` `Bounds.FrameCode.sqrt_interval` `Bounds.FrameCode.sample_root` |
| [SignedRoot](../Theoretical/Bounds/CertifiedFrames/SignedRoot.lean#L14) | P462 · `Bounds.FrameCode.oriented_code` |
| [EnergyCompressed](../Theoretical/Bounds/ChargedPacking/EnergyCompressed.lean#L20) | Via P510 · `Bounds.Budget.energy_defect`<br>P510 · `Bounds.Budget.compressed_loss` |
| [InjImage](../Theoretical/Bounds/ChargedPacking/InjImage.lean#L20) | Via P510 · `Bounds.Budget.kernel_frame` `Bounds.Budget.image_projection` |
| [OrthogonalImage](../Theoretical/Bounds/ChargedPacking/OrthogonalImage.lean#L24) | Via P510 · `Bounds.Budget.strict_image`<br>P510 · `Bounds.Budget.image_cost` |
| [SurvivingColumns](../Theoretical/Bounds/ChargedPacking/SurvivingColumns.lean#L20) | Via P510 · `Bounds.Budget.kernel_compression` |
| [SurvivingRank](../Theoretical/Bounds/ChargedPacking/SurvivingRank.lean#L21) | P510 · `Bounds.Budget.surviving_rank` |
| [AmplifiedPlaces](../Theoretical/Bounds/ColumnPlacement/AmplifiedPlaces.lean#L15) | Via III 15.3 · `Bounds.Capacity.amplified_places` |
| [AvailableSize](../Theoretical/Bounds/ColumnPlacement/AvailableSize.lean#L15) | Via III 15.3 · `Bounds.Capacity.fill_fraction` `Bounds.Capacity.place_count` |
| [ColumnMean](../Theoretical/Bounds/ColumnPlacement/ColumnMean.lean#L16) | Via III 15.3 · `Bounds.Capacity.unitary_pair` `Bounds.Capacity.placed_admissible` |
| [ColumnRange](../Theoretical/Bounds/ColumnPlacement/ColumnRange.lean#L17) | Via III 15.3 · `Bounds.Capacity.placed_range` `Bounds.Capacity.placed_norm` |
| [CountPlaces](../Theoretical/Bounds/ColumnPlacement/CountPlaces.lean#L14) | Via III 15.3 · `Bounds.Capacity.count_places` `Bounds.Capacity.allocate` |
| [CrossOrder](../Theoretical/Bounds/ColumnPlacement/CrossOrder.lean#L14) | Via III 15.3 · `Bounds.Capacity.edge_push` `Bounds.Capacity.placed_cross` |
| [CutMask](../Theoretical/Bounds/ColumnPlacement/CutMask.lean#L15) | Via III 15.1 · `Bounds.Capacity.mask_proj`<br>Via P492 · `Bounds.Capacity.mask_entries`<br>Via III 15.3 · `Bounds.Capacity.mask_rank` |
| [ErrorMass](../Theoretical/Bounds/ColumnPlacement/ErrorMass.lean#L15) | Via III 15.3 · `Bounds.Capacity.sum_square_bound` `Bounds.Capacity.total_edges` |
| [InjectionGram](../Theoretical/Bounds/ColumnPlacement/InjectionGram.lean#L17) | Via III 15.3 · `Bounds.Capacity.placed_gram` |
| [PlacedGram](../Theoretical/Bounds/ColumnPlacement/PlacedGram.lean#L15) | Via III 15.3 · `Bounds.Capacity.gram_gap` |
| [RowDeltas](../Theoretical/Bounds/ColumnPlacement/RowDeltas.lean#L17) | Via III 15.3 · `Bounds.Capacity.cell_gram` |
| [SlotDeltas](../Theoretical/Bounds/ColumnPlacement/SlotDeltas.lean#L17) | Via III 15.3 · `Bounds.Capacity.place_inner` `Bounds.Capacity.assigned_inner` `Bounds.Capacity.placed_entries` |
| [SlotFill](../Theoretical/Bounds/ColumnPlacement/SlotFill.lean#L17) | Via III 15.3 · `Bounds.Capacity.slot_fill` |
| [JointGram](../Theoretical/Bounds/CompleteGrams/JointGram.lean#L15) | Via III 2.1 · `Bounds.Reduction.split_columns_back`<br>III 2.1 · `Bounds.Reduction.full_gram` `Bounds.Reduction.full_gram_blocks` `Bounds.Reduction.full_gram_minimum` |
| [MatrixRanges](../Theoretical/Bounds/CompleteGrams/MatrixRanges.lean#L15) | III 2.1 · `Bounds.range_frame_iff` `Bounds.range_overlap` |
| [LocalScales](../Theoretical/Bounds/CompleteSmith/LocalScales.lean#L14) | Via III 11.1 · `Bounds.LocalIndex.normal_pivot` |
| [LocalTransportUnit](../Theoretical/Bounds/CompleteSmith/LocalTransportUnit.lean#L17) | Via III 11.1 · `Bounds.LocalIndex.transport_unit` `Bounds.LocalIndex.transfer_den` `Bounds.LocalIndex.transfer_pivots` |
| [OrderedPivots](../Theoretical/Bounds/CompleteSmith/OrderedPivots.lean#L16) | III 11.1 · `Bounds.LocalIndex.sorted_changes` |
| [SplitRows](../Theoretical/Bounds/CompleteSmith/SplitRows.lean#L15) | Via III 11.1 · `Bounds.LocalIndex.split_surjection` |
| [SquareCompletion](../Theoretical/Bounds/CompleteSmith/SquareCompletion.lean#L12) | Via III 11.1 · `Bounds.LocalIndex.complete_rows` |
| [SquareIntegral](../Theoretical/Bounds/CompleteSmith/SquareIntegral.lean#L12) | III 11.1 · `Bounds.LocalIndex.square_integral` |
| [UnitDiagonal](../Theoretical/Bounds/CompleteSmith/UnitDiagonal.lean#L15) | Via III 11.1 · `Bounds.LocalIndex.units_diagonal` `Bounds.LocalIndex.correct_pivots` |
| [ComplexDimension](../Theoretical/Bounds/ComplexInertia/ComplexDimension.lean#L19) | P508 · `Bounds.Inertia.complex_dimension` |
| [CornerDimensions](../Theoretical/Bounds/ComplexInertia/CornerDimensions.lean#L17) | Via III 18.2 · `Bounds.Budget.outer_iff`<br>III 18.2 · `Bounds.Budget.outer_dimension` |
| [CornerInner](../Theoretical/Bounds/ComplexInertia/CornerInner.lean#L19) | Via III 18.2 · `Bounds.Budget.code_inner` `Bounds.Budget.corner_inner` |
| [CornerRemoval](../Theoretical/Bounds/ComplexInertia/CornerRemoval.lean#L16) | Via P508 · `Bounds.Inertia.restrict_complement`<br>P508 · `Bounds.Inertia.drop_source` |
| [DifferenceExtension](../Theoretical/Bounds/ComplexInertia/DifferenceExtension.lean#L21) | III 18.2 · `Bounds.Inertia.complex_index` |
| [DropTarget](../Theoretical/Bounds/ComplexInertia/DropTarget.lean#L16) | P508 · `Bounds.Inertia.drop_target` |
| [ExtendedSquares](../Theoretical/Bounds/ComplexInertia/ExtendedSquares.lean#L20) | Via III 18.2 · `Bounds.Inertia.extended_on_subspace` `Bounds.Inertia.extended_support` |
| [HermitianSides](../Theoretical/Bounds/ComplexInertia/HermitianSides.lean#L15) | Via III 18.2 · `Bounds.Budget.compression_sandwich`<br>III 18.2 · `Bounds.Budget.complementary_side` `Bounds.Budget.retained_side` |
| [IndependentCounts](../Theoretical/Bounds/ComplexInertia/IndependentCounts.lean#L19) | III 18.2 · `Bounds.Budget.independent_inertia` |
| [PairedInner](../Theoretical/Bounds/ComplexInertia/PairedInner.lean#L18) | P508 · `Bounds.Budget.paired_inner` |
| [PositiveExtension](../Theoretical/Bounds/ComplexInertia/PositiveExtension.lean#L19) | Via P508 · `Bounds.Inertia.positive_supported` `Bounds.Inertia.positive_real_le`<br>P508 · `Bounds.Inertia.positive_pair` |
| [RealPair](../Theoretical/Bounds/ComplexInertia/RealPair.lean#L19) | Via P508 · `Bounds.Inertia.real_scalar` `Bounds.Inertia.pair_scalar` `Bounds.Inertia.pair_unique` |
| [RestrictedInertia](../Theoretical/Bounds/ComplexInertia/RestrictedInertia.lean#L18) | Via P508 · `Bounds.Inertia.supported_index` `Bounds.Inertia.restricted_adjoint` |
| [ScalarExtension](../Theoretical/Bounds/ComplexInertia/ScalarExtension.lean#L18) | Via III 18.2 · `Bounds.Inertia.map_of_real_coordinate` `Bounds.Inertia.extended_range`<br>P508 · `Bounds.Inertia.extended_adjoint` |
| [TestSupport](../Theoretical/Bounds/ComplexInertia/TestSupport.lean#L16) | Via III 18.2 · `Bounds.Budget.actual_target`<br>III 18.2 · `Bounds.Budget.outer_test`<br>Via III 18.2 · `Bounds.Budget.first_target` `Bounds.Budget.second_target` |
| [ZeroExtensions](../Theoretical/Bounds/ComplexInertia/ZeroExtensions.lean#L20) | III 18.2 · `Bounds.Budget.actual_inertia` |
| [Anchors](../Theoretical/Bounds/Compression/Anchors.lean#L14) | Via P416 · `Bounds.anchored_ortho` `Bounds.anchored_cross`<br>III 3.1 · `Bounds.budget_window`<br>P416 · `Bounds.hard_groups`<br>P534 · `Bounds.one_sided_length` |
| [Compression](../Theoretical/Bounds/Compression/Compression.lean#L16) | III 3.1 · `Bounds.common_frames`<br>Via III 3.5 · `Bounds.cross_contracts` `Bounds.radial_error` |
| [Descent](../Theoretical/Bounds/Compression/Descent.lean#L15) | P412 · `Bounds.vary_coefficients`<br>P414 · `Bounds.vary_frames` `Bounds.loss_zero` |
| [Directions](../Theoretical/Bounds/Compression/Directions.lean#L17) | Via III 3.3 · `Bounds.seed_sum`<br>III 3.3 · `Bounds.direction_orthogonal` `Bounds.direction_cross` `Bounds.direction_self`<br>Via P414 · `Bounds.change_sum` |
| [Energy](../Theoretical/Bounds/Compression/Energy.lean#L14) | Via P506 · `Bounds.pair_comm`<br>Via P428 · `Bounds.pair_add`<br>Via P512 · `Bounds.pair_sub`<br>Via P428 · `Bounds.pair_smul` `Bounds.pair_sum`<br>Via P509 · `Bounds.energy_expand`<br>Via P508 · `Bounds.energy_entries`<br>Via P509 · `Bounds.energy_nonneg` `Bounds.energy_zero`<br>P411 · `Bounds.pair_continuous` `Bounds.energy_continuous`<br>Via III 11.1 · `Bounds.complement`<br>P411 · `Bounds.projection_energy`<br>Via I 3.1 · `Bounds.overlap`<br>Via III 3.2 · `Bounds.overlap_nonneg` `Bounds.overlap_le` `Bounds.overlap_lower`<br>Via III 3.3 · `Bounds.trace_overlap` |
| [FrameCoordinates](../Theoretical/Bounds/Compression/FrameCoordinates.lean#L17) | III 3.5 · `Bounds.radial_relative`<br>III 4.1 · `Bounds.group_coordinates` |
| [FreeSpace](../Theoretical/Bounds/Compression/FreeSpace.lean#L14) | P411 · `Bounds.free_space`<br>Via III 3.1 · `Bounds.radialFloor_le_one`<br>III 3.1 · `Bounds.radialFloor_uniform`<br>III 3.2 · `Bounds.beta_mem` |
| [Minimum](../Theoretical/Bounds/Compression/Minimum.lean#L13) | Via P462 · `Bounds.ortho_norm`<br>Via P411 · `Bounds.coordinate_frame` `Bounds.loss_continuous` `Bounds.compact_stiefel`<br>P411 · `Bounds.minimizing_frames`<br>P412 · `Bounds.minimum_variation` |
| [Variation](../Theoretical/Bounds/Compression/Variation.lean#L18) | Via III 3.4 · `Bounds.weight_star`<br>Via P414 · `Bounds.weight_unit` `Bounds.weight_limit` `Bounds.variation_zero`<br>P414 · `Bounds.variation_continuous`<br>Via III 3.4 · `Bounds.raw_cross`<br>III 3.4 · `Bounds.move_cross` `Bounds.move_ortho` |
| [DetAmplify](../Theoretical/Bounds/CongruenceSeries/DetAmplify.lean#L14) | Via P494 · `Bounds.Capacity.det_power` `Bounds.Capacity.unit_det_squared` `Bounds.Capacity.six_det` |
| [GramResidue](../Theoretical/Bounds/CongruenceSeries/GramResidue.lean#L14) | Via P494 · `Bounds.Capacity.mod_gram` `Bounds.Capacity.mod_columns` |
| [IdealLetters](../Theoretical/Bounds/CongruenceSeries/IdealLetters.lean#L14) | Via P494 · `Bounds.Capacity.half_multiple`<br>P494 · `Bounds.Capacity.mod_cells` |
| [IdealSum](../Theoretical/Bounds/CongruenceSeries/IdealSum.lean#L14) | Via P494 · `Bounds.Capacity.mod_identity_sum` `Bounds.Capacity.ModZero.square_minus` |
| [IntegralDefect](../Theoretical/Bounds/CongruenceSeries/IntegralDefect.lean#L14) | Via P494 · `Bounds.Capacity.mod_cross`<br>P494 · `Bounds.Capacity.local_defect` |
| [LocalMultiple](../Theoretical/Bounds/CongruenceSeries/LocalMultiple.lean#L14) | Via P494 · `Bounds.Capacity.minus_multiple` `Bounds.Capacity.ModZero.add` `Bounds.Capacity.ModZero.sub` `Bounds.Capacity.ModZero.star` `Bounds.Capacity.mod_sum` `Bounds.Capacity.ModZero.mul` |
| [LocalizedField](../Theoretical/Bounds/CongruenceSeries/LocalizedField.lean#L15) | Via P494 · `Bounds.Capacity.rational_local`<br>P493 · `Bounds.Capacity.embed_local`<br>Via P494 · `Bounds.Capacity.embed_rational`<br>Library · `Bounds.Capacity.mod_zero` `Bounds.Capacity.ModZero.local`<br>Via P494 · `Bounds.Capacity.ModZero.divide` |
| [PositiveDet](../Theoretical/Bounds/CongruenceSeries/PositiveDet.lean#L14) | Via P494 · `Bounds.Capacity.repeat_unit`<br>P494 · `Bounds.Capacity.six_rotation` |
| [RealBlock](../Theoretical/Bounds/CongruenceSeries/RealBlock.lean#L15) | Via P494 · `Bounds.Capacity.real_rep` `Bounds.Capacity.real_orthogonal` `Bounds.Capacity.real_det` |
| [RealColumns](../Theoretical/Bounds/CongruenceSeries/RealColumns.lean#L15) | Via P494 · `Bounds.Capacity.embed_star` `Bounds.Capacity.embed_product` `Bounds.Capacity.embed_one` `Bounds.Capacity.embed_inj` |
| [RepeatDefect](../Theoretical/Bounds/CongruenceSeries/RepeatDefect.lean#L14) | Via P494 · `Bounds.Capacity.defect_repeat` `Bounds.Capacity.cells_repeat` `Bounds.Capacity.energy_repeat` |
| [RepeatProduct](../Theoretical/Bounds/CongruenceSeries/RepeatProduct.lean#L15) | Via P494 · `Bounds.Capacity.gram_repeat` `Bounds.Capacity.cross_repeat` `Bounds.Capacity.residue_repeat` |
| [RotationTuple](../Theoretical/Bounds/CongruenceSeries/RotationTuple.lean#L14) | Via P494 · `Bounds.Capacity.signed_lift` `Bounds.Capacity.rotation_tuple` |
| [SpecialLetters](../Theoretical/Bounds/CongruenceSeries/SpecialLetters.lean#L14) | Via P494 · `Bounds.Capacity.embed_unit` `Bounds.Capacity.negative_unit` `Bounds.Capacity.signs_feasible` |
| [TraceContinuous](../Theoretical/Bounds/CongruenceSeries/TraceContinuous.lean#L14) | Via P494 · `Bounds.Capacity.defect_continuous` `Bounds.Capacity.energy_continuous` |
| [TupleMap](../Theoretical/Bounds/CongruenceSeries/TupleMap.lean#L14) | Via P494 · `Bounds.Capacity.signs_continuous` `Bounds.Capacity.cells_continuous` `Bounds.Capacity.residue_continuous` `Bounds.Capacity.cross_continuous` |
| [AdjacentSegments](../Theoretical/Bounds/Continuation/AdjacentSegments.lean#L17) | Via III 16.1 · `Bounds.Continuation.walk_segment` `Bounds.Continuation.segment_derivative` |
| [ContinuePath](../Theoretical/Bounds/Continuation/ContinuePath.lean#L15) | Via III 16.1 · `Bounds.Continuation.compact_solution` |
| [GlobalLinear](../Theoretical/Bounds/Continuation/GlobalLinear.lean#L17) | Via III 16.2 · `Bounds.Continuation.global_linear` |
| [JoinDerivative](../Theoretical/Bounds/Continuation/JoinDerivative.lean#L16) | Via III 16.1 · `Bounds.Continuation.walk_derivative` |
| [PicardWindow](../Theoretical/Bounds/Continuation/PicardWindow.lean#L19) | Via III 16.2 · `Bounds.Continuation.linear_growth` `Bounds.Continuation.picard_window` `Bounds.Continuation.local_linear` |
| [SegmentBounds](../Theoretical/Bounds/Continuation/SegmentBounds.lean#L14) | Via III 16.1 · `Bounds.Continuation.right_index` `Bounds.Continuation.left_index` `Bounds.Continuation.index_on` `Bounds.Continuation.walk_start` |
| [TimedPath](../Theoretical/Bounds/Continuation/TimedPath.lean#L17) | Via III 16.2 · `Bounds.Continuation.unlimited` `Bounds.Continuation.timed_curve` |
| [UniformStep](../Theoretical/Bounds/Continuation/UniformStep.lean#L15) | Via III 16.1 · `Bounds.Continuation.finite_step` `Bounds.Continuation.uniform_step` |
| [ColumnStep](../Theoretical/Bounds/Density/ColumnStep.lean#L14) | Via III 15.4 · `Bounds.Congruence.align_column` `Bounds.Congruence.extend_columns` `Bounds.Congruence.axis_det` |
| [CompactSO](../Theoretical/Bounds/Density/CompactSO.lean#L14) | Via P493 · `Bounds.Congruence.transpose_pair` `Bounds.Congruence.preserve`<br>Via III 15.4 · `Bounds.Congruence.closed_rotation` `Bounds.Congruence.closed_identity` `Bounds.Congruence.closed_mul` `Bounds.Congruence.closed_transpose`<br>Via P493 · `Bounds.Congruence.entry_bound` `Bounds.Congruence.compact_level` |
| [DirectionsSpan](../Theoretical/Bounds/Density/DirectionsSpan.lean#L16) | P493 · `Bounds.Congruence.integer_length`<br>Via P493 · `Bounds.Congruence.basis_local` `Bounds.Congruence.four_places` `Bounds.Congruence.integer_vector` |
| [FixedFirst](../Theoretical/Bounds/Density/FixedFirst.lean#L15) | P493 · `Bounds.Congruence.off_direction`<br>Via III 15.4 · `Bounds.Congruence.maximal_support` |
| [PairMirrors](../Theoretical/Bounds/Density/PairMirrors.lean#L14) | Via P493 · `Bounds.Congruence.axis_level`<br>Via III 15.4 · `Bounds.Congruence.mirror_conjugate`<br>Via P493 · `Bounds.Congruence.vanishes.transpose`<br>P493 · `Bounds.Congruence.axis_conjugate`<br>Via III 15.4 · `Bounds.Congruence.closed_axis` `Bounds.Congruence.pair_axis` `Bounds.Congruence.axis_pair` |
| [Powers](../Theoretical/Bounds/Density/Powers.lean#L14) | P493 · `Bounds.Congruence.recurring_power` |
| [SphereMax](../Theoretical/Bounds/Density/SphereMax.lean#L14) | Via III 15.4 · `Bounds.Congruence.maximum_axis` |
| [DiagramLift](../Theoretical/Bounds/Diagram/DiagramLift.lean#L16) | Via P490 · `Bounds.Panels.amplify_clique` |
| [EntryCover](../Theoretical/Bounds/Diagram/EntryCover.lean#L19) | Via P490 · `Bounds.Panels.installed_zero` `Bounds.Panels.installed_proj` |
| [InstallDiagram](../Theoretical/Bounds/Diagram/InstallDiagram.lean#L18) | Via P490 · `Bounds.Panels.install_full` |
| [MissingPair](../Theoretical/Bounds/Diagram/MissingPair.lean#L14) | Via III 15.1 · `Bounds.Panels.edge_deletion` `Bounds.Panels.missing_edge` |
| [PanelElim](../Theoretical/Bounds/Diagram/PanelElim.lean#L17) | Via P490 · `Bounds.Panels.Full.vanish`<br>Via III 15.1 · `Bounds.Panels.Full.axis_clique` `Bounds.Panels.Full.linked`<br>Via P490 · `Bounds.Panels.Full.exclude` `Bounds.Panels.Full.link_port` |
| [PanelSimple](../Theoretical/Bounds/Diagram/PanelSimple.lean#L17) | Via III 15.1 · `Bounds.Panels.directed_ne` `Bounds.Panels.directed_adj` `Bounds.Panels.tests_apart` |
| [StartCover](../Theoretical/Bounds/Diagram/StartCover.lean#L15) | Via III 15.1 · `Bounds.Panels.order_size` |
| [VertexLift](../Theoretical/Bounds/Diagram/VertexLift.lean#L17) | Via P490 · `Bounds.Panels.install_reader` |
| [VertexPlace](../Theoretical/Bounds/Diagram/VertexPlace.lean#L16) | Via III 15.1 · `Bounds.Panels.endpoints` `Bounds.Panels.place_src` `Bounds.Panels.place_dst`<br>Via P490 · `Bounds.Panels.place_answer`<br>Via III 15.1 · `Bounds.Panels.place_injective` `Bounds.Panels.place_test` |
| [Color](../Theoretical/Bounds/Distances/Color.lean#L13) | P417 · `Bounds.group_rank_le` `Bounds.group_neighborhoods` `Bounds.group_load`<br>III 4.2 · `Bounds.group_colors` |
| [ColorEnergy](../Theoretical/Bounds/Distances/ColorEnergy.lean#L14) | Via III 2.1 · `Bounds.withColor_pair`<br>III 4.2 · `Bounds.withColor_energy`<br>Via III 4.2 · `Bounds.pair_radius` `Bounds.radial_distance` `Bounds.corrected_squared` |
| [Metric](../Theoretical/Bounds/Distances/Metric.lean#L13) | P428 · `Bounds.signedWeights_zero` `Bounds.signedWeights_norm`<br>Via P428 · `Bounds.bary_signed`<br>P428 · `Bounds.bary_pair`<br>Via III 7.1 · `Bounds.SameDistances.read` `Bounds.SoftDistances.square_error` `Bounds.SoftDistances.read`<br>III 7.1 · `Bounds.signed_error`<br>Via III 7.2 · `Bounds.column_overlap` `Bounds.unit_column` `Bounds.ClusterTests.metric_lower` |
| [SimplexGram](../Theoretical/Bounds/Distances/SimplexGram.lean#L14) | P428 · `Bounds.Simplex.coord_center` `Bounds.Simplex.coord_gram`<br>Via P428 · `Bounds.Simplex.centered`<br>Via III 7.1 · `Bounds.Simplex.pair_coordinates` `Bounds.Simplex.base_gram`<br>Via P428 · `Bounds.Simplex.base_orthogonal` `Bounds.Simplex.offset_gram` |
| [SimplexPairs](../Theoretical/Bounds/Distances/SimplexPairs.lean#L14) | P428 · `Bounds.Simplex.bary_encode`<br>III 7.1 · `Bounds.Simplex.recovered`<br>Via III 7.1 · `Bounds.Simplex.displacement_sq`<br>P428 · `Bounds.Simplex.simplex_gram` `Bounds.Simplex.radius`<br>Via III 7.1 · `Bounds.Simplex.unit_pair` |
| [SimplexWindow](../Theoretical/Bounds/Distances/SimplexWindow.lean#L13) | Via III 7.1 · `Bounds.Simplex.label_identity` `Bounds.Simplex.simplex_size` `Bounds.Simplex.product_window`<br>III 7.1 · `Bounds.Simplex.distance_window` |
| [DoubleBlock](../Theoretical/Bounds/DoubleWidths/DoubleBlock.lean#L16) | Via III 13.2 · `Bounds.Spectral.label_left` `Bounds.Spectral.label_right` `Bounds.Spectral.split_real` `Bounds.Spectral.doubled_identity` `Bounds.Spectral.doubled_zero` |
| [DoubleTrace](../Theoretical/Bounds/DoubleWidths/DoubleTrace.lean#L16) | Via III 13.2 · `Bounds.Spectral.realified_positive` `Bounds.Spectral.realified_real` `Bounds.Spectral.realified_rank` `Bounds.Spectral.realified_above` |
| [ExactBits](../Theoretical/Bounds/DoubleWidths/ExactBits.lean#L17) | Via III 13.2 · `Bounds.Spectral.fixed_bits` `Bounds.Spectral.rational_close` |
| [PositiveRounding](../Theoretical/Bounds/DoubleWidths/PositiveRounding.lean#L15) | Via III 13.2 · `Bounds.Spectral.regular_positive` `Bounds.Spectral.regular_rational` |
| [RationalBlocks](../Theoretical/Bounds/DoubleWidths/RationalBlocks.lean#L15) | Via III 13.2 · `Bounds.Spectral.regular_identity` `Bounds.Spectral.regular_zero` |
| [ScaledRank](../Theoretical/Bounds/DoubleWidths/ScaledRank.lean#L15) | Via III 13.2 · `Bounds.Spectral.scaled_rank` `Bounds.Spectral.regular_norm` `Bounds.Spectral.regular_shift` |
| [CompressionGram](../Theoretical/Bounds/EdgeCapacity/CompressionGram.lean#L15) | Via P491 · `Bounds.Capacity.raw_overlap` `Bounds.Capacity.scale_identity`<br>P491 · `Bounds.Capacity.compression_gram` |
| [CompressionRank](../Theoretical/Bounds/EdgeCapacity/CompressionRank.lean#L14) | P491 · `Bounds.Capacity.normalized_rank` `Bounds.Capacity.normalized_trace` |
| [CompressionTrace](../Theoretical/Bounds/EdgeCapacity/CompressionTrace.lean#L17) | P491 · `Bounds.Capacity.compression_cost` `Bounds.Capacity.pair_cost` |
| [CornerSetup](../Theoretical/Bounds/EdgeCapacity/CornerSetup.lean#L17) | P489 · `Bounds.Capacity.choose_setup`<br>Via III 15.1 · `Bounds.Capacity.Setup.large` `Bounds.Capacity.Setup.scale` |
| [RepeatedValue](../Theoretical/Bounds/EdgeCapacity/RepeatedValue.lean#L17) | Via P492 · `Bounds.Capacity.rank_repeat` `Bounds.Capacity.rank_value_repeat`<br>Via P494 · `Bounds.Capacity.mass_repeat`<br>Via P492 · `Bounds.Capacity.compress_repeat` |
| [ScaledGram](../Theoretical/Bounds/EdgeCapacity/ScaledGram.lean#L15) | Via P491 · `Bounds.Capacity.rank_scale` `Bounds.Capacity.restrict_rank` `Bounds.Capacity.restrict_trace` |
| [ConflictBound](../Theoretical/Bounds/EdgeColors/ConflictBound.lean#L16) | Via P529 · `Bounds.Bridge.peer_of_near` `Bounds.Bridge.own_peer` `Bounds.Bridge.peer_count` |
| [EdgeDiagonal](../Theoretical/Bounds/EdgeColors/EdgeDiagonal.lean#L16) | Via P529 · `Bounds.Bridge.amp_square` `Bounds.Bridge.amp_across` |
| [GreedyEdges](../Theoretical/Bounds/EdgeColors/GreedyEdges.lean#L15) | Via P529 · `Bounds.Bridge.palette`<br>P529 · `Bounds.Bridge.edge_colors`<br>Via III 21.2 · `Bounds.Bridge.vertex_colors` |
| [Incidence](../Theoretical/Bounds/EdgeColors/Incidence.lean#L14) | Via P530 · `Bounds.Bridge.soft_iff`<br>Via P529 · `Bounds.Bridge.soft_reverse` `Bounds.Bridge.adj_ne` `Bounds.Bridge.side` `Bounds.Bridge.distinct` `Bounds.Bridge.incident_iff` `Bounds.Bridge.other_mem` `Bounds.Bridge.ends` `Bounds.Bridge.across` |
| [Orientation](../Theoretical/Bounds/EdgeColors/Orientation.lean#L16) | Via P529 · `Bounds.Bridge.no_reverse` `Bounds.Bridge.other_inj` `Bounds.Bridge.orient` `Bounds.Bridge.incident_card` |
| [ScalarBudget](../Theoretical/Bounds/EdgeColors/ScalarBudget.lean#L14) | Via III 21.1 · `Bounds.Bridge.factor_pos` `Bounds.Bridge.factor_le` `Bounds.Bridge.factor_size` `Bounds.Bridge.rescale_ok` `Bounds.Bridge.scaled_budget` |
| [TagCoordinates](../Theoretical/Bounds/EdgeColors/TagCoordinates.lean#L16) | Via P529 · `Bounds.Bridge.tag_apply` `Bounds.Bridge.tag_right` `Bounds.Bridge.tag_self` |
| [TagNorm](../Theoretical/Bounds/EdgeColors/TagNorm.lean#L18) | Via P529 · `Bounds.Bridge.tag_norm` `Bounds.Bridge.tag_adjacent`<br>P529 · `Bounds.Bridge.corrections` |
| [DirectedDiagonal](../Theoretical/Bounds/EdgeCorrection/DirectedDiagonal.lean#L15) | Via P476 · `Bounds.Spectral.normalize_star` `Bounds.Spectral.normalize_eq_one`<br>Via III 13.2 · `Bounds.Spectral.normalize_commute`<br>P476 · `Bounds.Spectral.normalize_contraction` |
| [EdgeLift](../Theoretical/Bounds/EdgeCorrection/EdgeLift.lean#L16) | Via III 13.2 · `Bounds.Spectral.lifted_root` `Bounds.Spectral.lifted_trace` `Bounds.Spectral.lifted_norm` `Bounds.Spectral.disjoint_square` `Bounds.Spectral.lifted_addition` |
| [EdgeNorm](../Theoretical/Bounds/EdgeCorrection/EdgeNorm.lean#L13) | Via III 13.2 · `Bounds.Spectral.addition_factor` `Bounds.Spectral.addition_gram`<br>Via P476 · `Bounds.Spectral.addition_positive`<br>III 13.2 · `Bounds.Spectral.addition_norm` `Bounds.Spectral.addition_trace` |
| [EdgePolar](../Theoretical/Bounds/EdgeCorrection/EdgePolar.lean#L14) | Via III 13.2 · `Bounds.Spectral.polar_align` `Bounds.Spectral.polar_exchange` `Bounds.Spectral.polar_orthogonal` |
| [EdgeRoot](../Theoretical/Bounds/EdgeCorrection/EdgeRoot.lean#L15) | Via III 13.2 · `Bounds.Spectral.root_nonnegative` `Bounds.Spectral.root_star` `Bounds.Spectral.root_square` `Bounds.Spectral.root_gram` `Bounds.Spectral.root_norm`<br>Via P476 · `Bounds.Spectral.root_rank` `Bounds.Spectral.root_trace` `Bounds.Spectral.root_support` `Bounds.Spectral.root_order` |
| [SingularTrace](../Theoretical/Bounds/EdgeCorrection/SingularTrace.lean#L14) | Via III 13.2 · `Bounds.Spectral.sqrt_spectral`<br>III 13.2 · `Bounds.Spectral.singular_trace` |
| [CoordinateTail](../Theoretical/Bounds/EdgeValue/CoordinateTail.lean#L18) | Via III 15.5 · `Bounds.Capacity.projection_tail` `Bounds.Capacity.coordinate_free` |
| [CostDual](../Theoretical/Bounds/EdgeValue/CostDual.lean#L15) | Via P495 · `Bounds.Capacity.quote_nonempty` `Bounds.Capacity.dual_le`<br>Via III 15.5 · `Bounds.Capacity.invoice_log` |
| [EigenMass](../Theoretical/Bounds/EdgeValue/EigenMass.lean#L15) | Via III 15.5 · `Bounds.Capacity.positive_mass`<br>III 15.5 · `Bounds.Capacity.compression_log` |
| [FixedApproach](../Theoretical/Bounds/EdgeValue/FixedApproach.lean#L15) | Via P496 · `Bounds.Capacity.bounded_lines` `Bounds.Capacity.vanishing_fractions` |
| [LocalHeight](../Theoretical/Bounds/EdgeValue/LocalHeight.lean#L17) | Via P495 · `Bounds.Capacity.priced_support`<br>P495 · `Bounds.Capacity.adjusted_bounds`<br>Via III 15.5 · `Bounds.Capacity.required_fee` |
| [LocalSubring](../Theoretical/Bounds/EdgeValue/LocalSubring.lean#L16) | Via P495 · `Bounds.Capacity.local_subring` `Bounds.Capacity.local_charpoly` |
| [LocalTail](../Theoretical/Bounds/EdgeValue/LocalTail.lean#L15) | P495 · `Bounds.Capacity.tail_local`<br>Via III 15.5 · `Bounds.Capacity.charge_unique` |
| [MeasuredField](../Theoretical/Bounds/EdgeValue/MeasuredField.lean#L19) | Via P496 · `Bounds.Capacity.Valid.measured` `Bounds.Capacity.Measured.lift`<br>Via III 15.5 · `Bounds.Capacity.natural_priced` |
| [MinimalFee](../Theoretical/Bounds/EdgeValue/MinimalFee.lean#L17) | III 15.5 · `Bounds.Capacity.schedule_exists` |
| [PolicyControl](../Theoretical/Bounds/EdgeValue/PolicyControl.lean#L15) | Via P496 · `Bounds.Capacity.benchmark_nonneg` `Bounds.Capacity.benchmark_zero` |
| [PositiveCorner](../Theoretical/Bounds/EdgeValue/PositiveCorner.lean#L17) | Via III 15.5 · `Bounds.Capacity.corner_positive` `Bounds.Capacity.measured_positive` |
| [PositiveFactors](../Theoretical/Bounds/EdgeValue/PositiveFactors.lean#L15) | Via III 15.5 · `Bounds.Capacity.positive_eigenvalue` `Bounds.Capacity.tail_positive` `Bounds.Capacity.supported_trace` |
| [PriceGraph](../Theoretical/Bounds/EdgeValue/PriceGraph.lean#L18) | Via III 15.5 · `Bounds.Capacity.Priced.consequences`<br>Via P496 · `Bounds.Capacity.Priced.line` |
| [PrimeEstimate](../Theoretical/Bounds/EdgeValue/PrimeEstimate.lean#L15) | Via P495 · `Bounds.Capacity.numerator_size`<br>P495 · `Bounds.Capacity.prime_charge` |
| [PrimeFraction](../Theoretical/Bounds/EdgeValue/PrimeFraction.lean#L15) | Via III 15.5 · `Bounds.Capacity.positive_fraction`<br>Via P495 · `Bounds.Capacity.prime_value` |
| [PrincipalValue](../Theoretical/Bounds/EdgeValue/PrincipalValue.lean#L16) | Via P487 · `Bounds.Capacity.support_size`<br>Via III 15.5 · `Bounds.Capacity.principal_product` |
| [RationalTail](../Theoretical/Bounds/EdgeValue/RationalTail.lean#L16) | Via III 15.5 · `Bounds.Capacity.local_amount`<br>P495 · `Bounds.Capacity.nonnegative_fee` |
| [RationalTarget](../Theoretical/Bounds/EdgeValue/RationalTarget.lean#L15) | Via III 15.5 · `Bounds.Capacity.positive_ratio` `Bounds.Capacity.scaled_target` |
| [SelectedSum](../Theoretical/Bounds/EdgeValue/SelectedSum.lean#L15) | Via III 15.5 · `Bounds.Capacity.exponential_bound` `Bounds.Capacity.sum_exponential` `Bounds.Capacity.normalized_exponential` |
| [SupremumTarget](../Theoretical/Bounds/EdgeValue/SupremumTarget.lean#L15) | Via III 15.5 · `Bounds.Capacity.target_sup` |
| [CutEstimate](../Theoretical/Bounds/EndpointTest/CutEstimate.lean#L14) | Via P494 · `Bounds.Capacity.small_cut` |
| [KernelEstimate](../Theoretical/Bounds/EndpointTest/KernelEstimate.lean#L17) | Via P494 · `Bounds.Capacity.hs_copies` `Bounds.Capacity.missing_rank` `Bounds.Capacity.order_norm` |
| [MeasuredBounds](../Theoretical/Bounds/EndpointTest/MeasuredBounds.lean#L17) | III 15.1 · `Bounds.Capacity.full_iff_sums` `Bounds.Capacity.edge_network` |
| [RankBound](../Theoretical/Bounds/EndpointTest/RankBound.lean#L15) | Via P494 · `Bounds.Capacity.missing_fraction` `Bounds.Capacity.benchmark_le`<br>Via III 15.1 · `Bounds.Capacity.le_benchmark` |
| [TraceBound](../Theoretical/Bounds/EndpointTest/TraceBound.lean#L15) | Via P494 · `Bounds.Capacity.lost_fraction` `Bounds.Capacity.pay_missing` |
| [ComplexCount](../Theoretical/Bounds/ExactTests/ComplexCount.lean#L15) | Via III 5.1 · `Bounds.Reduction.hermitian_count` |
| [ExactGram](../Theoretical/Bounds/ExactTests/ExactGram.lean#L15) | P404 · `Bounds.Reduction.rank_factor` |
| [RealCount](../Theoretical/Bounds/ExactTests/RealCount.lean#L14) | Via III 5.1 · `Bounds.Reduction.symmetric_count` |
| [ReduceRank](../Theoretical/Bounds/ExactTests/ReduceRank.lean#L14) | P419 · `Bounds.Reduction.restricted_zero`<br>III 5.1 · `Bounds.Reduction.minimal_support` |
| [SingularShift](../Theoretical/Bounds/ExactTests/SingularShift.lean#L13) | Via P419 · `Bounds.Reduction.last_scale` `Bounds.Reduction.singular_diagonal`<br>P419 · `Bounds.Reduction.singular_shift` |
| [SupportReduction](../Theoretical/Bounds/ExactTests/SupportReduction.lean#L16) | III 5.1 · `Bounds.Reduction.real_support` `Bounds.Reduction.complex_support`<br>Via III 5.2 · `Bounds.Reduction.compress_real` `Bounds.Reduction.compress_complex` |
| [TestBlocks](../Theoretical/Bounds/ExactTests/TestBlocks.lean#L14) | P404 · `Bounds.Reduction.block_split`<br>Via III 17.1 · `Bounds.Reduction.columns_split` `Bounds.Reduction.block_columns`<br>Via III 5.2 · `Bounds.Reduction.recover_edges` `Bounds.Reduction.read_real` `Bounds.Reduction.read_complex` |
| [TestCount](../Theoretical/Bounds/ExactTests/TestCount.lean#L15) | Via III 5.2 · `Bounds.Reduction.edges_count` `Bounds.Reduction.real_count` `Bounds.Reduction.complex_count` |
| [CheckExpansion](../Theoretical/Bounds/ExpanderSearch/CheckExpansion.lean#L12) | Via P422 · `Bounds.Expanders.bit_cast` `Bounds.Expanders.exits_cast`<br>P422 · `Bounds.Expanders.checkEdges_iff`<br>Via III 6.1 · `Bounds.Expanders.candidate_mem` |
| [EnergyExpansion](../Theoretical/Bounds/Expansion/EnergyExpansion.lean#L19) | Via P488 · `Bounds.Capacity.four_square`<br>P488 · `Bounds.Capacity.energy_expansion` |
| [Expansion](../Theoretical/Bounds/Expansion/Expansion.lean#L15) | Via III 8.1 · `Bounds.mark_sum`<br>Via III 6.2 · `Bounds.Expansion.incidence`<br>Via III 6.3 · `Bounds.Expansion.count`<br>P423 · `Bounds.Expansion.coarea`<br>Via III 6.2 · `Bounds.Expansion.small_support` `Bounds.finite_median` `Bounds.mean_minimizes`<br>III 6.2 · `Bounds.Expansion.poincare`<br>III 6.3 · `Bounds.cluster_of_expansion` |
| [GoodDraw](../Theoretical/Bounds/Expansion/GoodDraw.lean#L14) | Via P421 · `Bounds.Expanders.union_estimate`<br>P421 · `Bounds.Expanders.failures_bound` `Bounds.Expanders.quarter_sum` `Bounds.Expanders.good_draw` |
| [Links](../Theoretical/Bounds/Expansion/Links.lean#L14) | P421 · `Bounds.Expanders.link_degree` `Bounds.Expanders.link_cut` |
| [PaddingCount](../Theoretical/Bounds/Expansion/PaddingCount.lean#L17) | P489 · `Bounds.Capacity.padding` `Bounds.Capacity.padded_size` |
| [SignedProduct](../Theoretical/Bounds/Expansion/SignedProduct.lean#L17) | Via P488 · `Bounds.Capacity.signed_product` `Bounds.Capacity.square_sum`<br>P488 · `Bounds.Capacity.signed_bill` |
| [SmallImage](../Theoretical/Bounds/Expansion/SmallImage.lean#L15) | Via P421 · `Bounds.Expanders.choose_ratio` `Bounds.Expanders.small_subset`<br>P421 · `Bounds.Expanders.ten_bound` |
| [UniformImage](../Theoretical/Bounds/Expansion/UniformImage.lean#L13) | Via P421 · `Bounds.Expanders.same_size`<br>P421 · `Bounds.Expanders.equal_fibers`<br>Via P421 · `Bounds.Expanders.contained_count`<br>P421 · `Bounds.Expanders.contained_prob` `Bounds.Expanders.trapped_count` |
| [CountAbove](../Theoretical/Bounds/FiniteGram/CountAbove.lean#L14) | Via III 13.2 · `Bounds.Spectral.count_roots` `Bounds.Spectral.count_above` |
| [GramVariables](../Theoretical/Bounds/FiniteGram/GramVariables.lean#L17) | Via III 13.2 · `Bounds.Spectral.gram_diagonal` `Bounds.Spectral.diagonal_gram` |
| [GramWidths](../Theoretical/Bounds/FiniteGram/GramWidths.lean#L15) | P475 · `Bounds.Spectral.cut_width`<br>P480 · `Bounds.Spectral.cut_size`<br>III 13.2 · `Bounds.Spectral.cut_finite` |
| [OrthogonalDouble](../Theoretical/Bounds/FiniteGram/OrthogonalDouble.lean#L13) | III 13.1 · `Bounds.Spectral.orthogonal_double` |
| [RelabelDiagonal](../Theoretical/Bounds/FiniteGram/RelabelDiagonal.lean#L13) | Via III 13.2 · `Bounds.Spectral.initial_card` `Bounds.Spectral.first_labels` |
| [TimeConstants](../Theoretical/Bounds/FiniteReadings/TimeConstants.lean#L13) | Via P516 · `Bounds.Budget.sqrt_linear` `Bounds.Budget.delta_upper` |
| [CountingGrid](../Theoretical/Bounds/FixedPoint/CountingGrid.lean#L17) | Via III 9.2 · `Bounds.Preference.priority_strict` `Bounds.Preference.low_coordinate` `Bounds.Preference.near_top` `Bounds.Preference.grid_floor` |
| [CubeLift](../Theoretical/Bounds/FixedPoint/CubeLift.lean#L16) | Via III 9.2 · `Bounds.Preference.complete_mass`<br>III 9.2 · `Bounds.Preference.cube_point` |
| [GridBounds](../Theoretical/Bounds/FixedPoint/GridBounds.lean#L16) | Via III 9.2 · `Bounds.Preference.grid_coloring` `Bounds.Preference.grid_witness` |
| [GridLimit](../Theoretical/Bounds/FixedPoint/GridLimit.lean#L16) | Via III 9.2 · `Bounds.Preference.simplex_point` |
| [FlagEndpoint](../Theoretical/Bounds/FlagMotion/FlagEndpoint.lean#L13) | Via III 18.2 · `Bounds.Flow.prefix_zero`<br>Via P512 · `Bounds.Flow.prefix_diagonal` `Bounds.Flow.prefix_endpoint`<br>P512 · `Bounds.Flow.flag_endpoint` |
| [FlagIntegration](../Theoretical/Bounds/FlagMotion/FlagIntegration.lean#L18) | III 18.2 · `Bounds.Flow.joint_motion` |
| [FlagSpeeds](../Theoretical/Bounds/FlagMotion/FlagSpeeds.lean#L15) | Via P512 · `Bounds.Flow.flag_energy` `Bounds.Flow.flag_pair`<br>P512 · `Bounds.Flow.flag_speed`<br>III 18.2 · `Bounds.Flow.prefix_derivative`<br>P512 · `Bounds.Flow.flag_derivative` |
| [IncrementDirections](../Theoretical/Bounds/FlagMotion/IncrementDirections.lean#L13) | Via III 18.2 · `Bounds.Flow.slice_project`<br>III 18.2 · `Bounds.Flow.slice_rank` `Bounds.Flow.slice_zero`<br>Via P512 · `Bounds.Flow.slice_pair` |
| [NestedVolumes](../Theoretical/Bounds/FlagMotion/NestedVolumes.lean#L15) | Via III 18.2 · `Bounds.Flow.prefix_ortho` `Bounds.Flow.prefix_invertible` `Bounds.Flow.prefix_project` `Bounds.Flow.prefix_dimension` `Bounds.Flow.prefix_contains` |
| [CrossFrames](../Theoretical/Bounds/Flow/CrossFrames.lean#L15) | Via III 17.1 · `Bounds.Flow.cover_gram` `Bounds.Flow.cover_iso` `Bounds.Flow.cover_orth` `Bounds.Flow.bottom_bound` |
| [FlowTrace](../Theoretical/Bounds/Flow/FlowTrace.lean#L17) | Via III 16.1 · `Bounds.Flow.both_sides` `Bounds.Flow.shift_pair` `Bounds.Flow.trace_drop` `Bounds.Flow.summed_drop` |
| [MassBounds](../Theoretical/Bounds/Flow/MassBounds.lean#L17) | Via III 17.2 · `Bounds.Flow.mass_trace` `Bounds.Flow.mass_upper` `Bounds.Flow.mass_lower` `Bounds.Flow.rank_bounds` |
| [Motion](../Theoretical/Bounds/Flow/Motion.lean#L18) | Via III 16.1 · `Bounds.Flow.orbit_derivative` |
| [NearbyFrames](../Theoretical/Bounds/Flow/NearbyFrames.lean#L15) | Via III 17.1 · `Bounds.Flow.cover_distance` `Bounds.Flow.projection_distance` `Bounds.Flow.cover_projection` |
| [PreserveUnitary](../Theoretical/Bounds/Flow/PreserveUnitary.lean#L20) | Via III 16.1 · `Bounds.Flow.gram_stationary` `Bounds.Flow.stays_unitary` `Bounds.Flow.global_turn` |
| [SmoothField](../Theoretical/Bounds/Flow/SmoothField.lean#L18) | Via III 16.1 · `Bounds.Flow.orbit_smooth` `Bounds.Flow.smooth_turn` |
| [Spinning](../Theoretical/Bounds/Flow/Spinning.lean#L18) | Via III 16.1 · `Bounds.Flow.orbit_hermitian` `Bounds.Flow.orbit_proj` `Bounds.Flow.orbit_rank`<br>Via P502 · `Bounds.Flow.mass_star`<br>Via III 16.1 · `Bounds.Flow.spin_skew` `Bounds.Flow.commutator` |
| [TraceCalculus](../Theoretical/Bounds/Flow/TraceCalculus.lean#L20) | Via III 16.1 · `Bounds.Flow.real_trace_deriv` `Bounds.Flow.trace_square_deriv`<br>Via P502 · `Bounds.Flow.mass_deriv`<br>Via III 16.1 · `Bounds.Flow.value_deriv` |
| [UnitarySet](../Theoretical/Bounds/Flow/UnitarySet.lean#L18) | Via III 16.1 · `Bounds.Flow.compact_frames`<br>Via III 16.2 · `Bounds.Flow.initially_constant` |
| [Vertical](../Theoretical/Bounds/Flow/Vertical.lean#L18) | Via III 17.1 · `Bounds.Flow.high_bottom` `Bounds.Flow.low_bottom` `Bounds.Flow.up_gram` `Bounds.Flow.down_gram` `Bounds.Flow.up_down` `Bounds.Flow.down_up`<br>Via III 17.2 · `Bounds.Flow.inc_iso`<br>Via III 17.1 · `Bounds.Flow.inc_mul` `Bounds.Flow.up_projection` |
| [AngleBounds](../Theoretical/Bounds/FrameAngles/AngleBounds.lean#L14) | Via III 11.1 · `Bounds.FrameCode.two_gaps` `Bounds.FrameCode.normalized_gaps` |
| [ExactMesh](../Theoretical/Bounds/FrameAngles/ExactMesh.lean#L13) | Via III 11.1 · `Bounds.FrameCode.rectangular_error` `Bounds.FrameCode.rectangular_scale` |
| [InputStretch](../Theoretical/Bounds/FrameAngles/InputStretch.lean#L14) | Via III 11.1 · `Bounds.FrameCode.stretch` `Bounds.FrameCode.restricted_inverse` |
| [MaximumGap](../Theoretical/Bounds/FrameAngles/MaximumGap.lean#L13) | Via III 11.1 · `Bounds.FrameCode.part_le`<br>III 11.1 · `Bounds.FrameCode.maximum_gap` |
| [SquareParts](../Theoretical/Bounds/FrameAngles/SquareParts.lean#L14) | Via III 11.1 · `Bounds.FrameCode.square_parts` `Bounds.FrameCode.partition_norm` `Bounds.FrameCode.partition_difference` `Bounds.FrameCode.input_part` |
| [FrameRecoveryCast](../Theoretical/Bounds/FrameReconstruction/FrameRecoveryCast.lean#L14) | Via III 11.1 · `Bounds.FrameCode.reconstructed` |
| [LaplaceCofactors](../Theoretical/Bounds/FrameReconstruction/LaplaceCofactors.lean#L13) | Via III 11.1 · `Bounds.FrameCode.expand_det` `Bounds.FrameCode.cofactors_adj` |
| [CertifiedPlane](../Theoretical/Bounds/FrameRounding/CertifiedPlane.lean#L13) | P462 · `Bounds.ApproximateFrame.certified_plane` |
| [EntryPerturb](../Theoretical/Bounds/FrameRounding/EntryPerturb.lean#L13) | Via III 11.1 · `Bounds.ApproximateFrame.rounded_entry`<br>III 11.1 · `Bounds.ApproximateFrame.rounded_frame` |
| [LeastLoads](../Theoretical/Bounds/Frames/LeastLoads.lean#L13) | P408 · `Bounds.covers_iff_closedTests` `Bounds.least_load` `Bounds.least_estimate` `Bounds.empty_load` |
| [GramColumn](../Theoretical/Bounds/GramTree/GramColumn.lean#L17) | Via III 20.2 · `Bounds.Bag.pivot` |
| [GramStep](../Theoretical/Bounds/GramTree/GramStep.lean#L17) | Via III 20.2 · `Bounds.Bag.gram_step` |
| [PaddedBag](../Theoretical/Bounds/GramTree/PaddedBag.lean#L17) | Via III 20.1 · `Bounds.Bag.pad_factor` |
| [RankBag](../Theoretical/Bounds/GramTree/RankBag.lean#L16) | Via III 20.1 · `Bounds.Bag.rank_bag`<br>III 20.1 · `Bounds.Bag.rank_width` |
| [RankRemainder](../Theoretical/Bounds/GramTree/RankRemainder.lean#L17) | Via III 20.2 · `Bounds.Bag.residual_rank` |
| [ResidualFactor](../Theoretical/Bounds/GramTree/ResidualFactor.lean#L17) | Via III 20.2 · `Bounds.Bag.project_row` `Bounds.Bag.residual_psd` `Bounds.Bag.residual_entries` |
| [TreeBag](../Theoretical/Bounds/GramTree/TreeBag.lean#L19) | III 20.2 · `Bounds.Bag.inside_bag` |
| [MetricCoordinates](../Theoretical/Bounds/HardComponents/MetricCoordinates.lean#L14) | III 2.1 · `Bounds.Worst.point_distance`<br>Via III 2.1 · `Bounds.Worst.distance_window`<br>III 2.1 · `Bounds.Worst.aspect_iff` |
| [ReachableLabels](../Theoretical/Bounds/HardComponents/ReachableLabels.lean#L13) | Via III 2.1 · `Bounds.Worst.component_mem` `Bounds.Worst.component_eq` `Bounds.Worst.Test.same_group`<br>III 2.1 · `Bounds.Worst.Test.component_subset`<br>Via III 2.1 · `Bounds.Worst.Test.graph_bound` |
| [DenominatorNorm](../Theoretical/Bounds/HeightBase/DenominatorNorm.lean#L17) | Via P486 · `Bounds.LogPotential.tuple_nonzero` `Bounds.LogPotential.integral_extension` `Bounds.LogPotential.finite_tower` |
| [EmbeddingDegree](../Theoretical/Bounds/HeightBase/EmbeddingDegree.lean#L14) | Via P486 · `Bounds.LogPotential.extension_count` `Bounds.LogPotential.extension_product` |
| [InfiniteDegree](../Theoretical/Bounds/HeightBase/InfiniteDegree.lean#L16) | Via P486 · `Bounds.LogPotential.arch_product` `Bounds.LogPotential.arch_tower` |
| [IntegralCoordinates](../Theoretical/Bounds/HeightBase/IntegralCoordinates.lean#L15) | Via P486 · `Bounds.LogPotential.tuple_extension` `Bounds.LogPotential.tuple_division` |
| [RelativeHeight](../Theoretical/Bounds/HeightBase/RelativeHeight.lean#L14) | Via P486 · `Bounds.LogPotential.logarithm_extension` `Bounds.LogPotential.normalized_extension` |
| [RawHeight](../Theoretical/Bounds/HeightExamples/RawHeight.lean#L17) | P486 · `Bounds.LogPotential.absolute_degree`<br>III 14.3 · `Bounds.LogPotential.rational_height` `Bounds.LogPotential.absolute_product`<br>Via III 14.3 · `Bounds.LogPotential.absolute_embedding`<br>III 14.3 · `Bounds.LogPotential.local_degree_bound` |
| [ArithmeticCost](../Theoretical/Bounds/Heights/ArithmeticCost.lean#L23) | P486 · `Bounds.LogPotential.descent`<br>Via III 14.3 · `Bounds.LogPotential.integral_root` `Bounds.LogPotential.finite_splitting` `Bounds.LogPotential.first_bound` `Bounds.LogPotential.second_bound` `Bounds.LogPotential.priced_limit` `Bounds.LogPotential.cost_requirement` |
| [HeightEmbeddings](../Theoretical/Bounds/Heights/HeightEmbeddings.lean#L18) | Via III 14.3 · `Bounds.LogPotential.embedding_height` `Bounds.LogPotential.base_height`<br>III 14.3 · `Bounds.LogPotential.extended_height` |
| [KernelLimits](../Theoretical/Bounds/Heights/KernelLimits.lean#L13) | Via P483 · `Bounds.LogPotential.right_zero`<br>P483 · `Bounds.LogPotential.pointwise` `Bounds.LogPotential.fixed` `Bounds.LogPotential.small_kernel`<br>Via III 14.3 · `Bounds.LogPotential.large_kernel` |
| [LogPolynomial](../Theoretical/Bounds/Heights/LogPolynomial.lean#L18) | III 14.1 · `Bounds.LogPotential.shifted`<br>Via III 14.3 · `Bounds.LogPotential.coeff_at_nullity`<br>III 14.3 · `Bounds.LogPotential.pseudo_in_base` |
| [LogPrice](../Theoretical/Bounds/Heights/LogPrice.lean#L13) | Via III 14.3 · `Bounds.LogPotential.neg_logs` `Bounds.LogPotential.priced_sum` `Bounds.LogPotential.priced` |
| [MovingSpectrum](../Theoretical/Bounds/Heights/MovingSpectrum.lean#L14) | Via III 14.3 · `Bounds.LogPotential.bdd_mass` `Bounds.LogPotential.bdd_potential`<br>Via P481 · `Bounds.LogPotential.mass_mono`<br>Via III 14.3 · `Bounds.LogPotential.threshold_limit` `Bounds.LogPotential.uniform` `Bounds.LogPotential.moving` |
| [PenalizedLimit](../Theoretical/Bounds/Heights/PenalizedLimit.lean#L15) | Via III 14.3 · `Bounds.LogPotential.demand` `Bounds.LogPotential.fixed_price` `Bounds.LogPotential.priced_bounds` `Bounds.LogPotential.penalized` `Bounds.LogPotential.price_floor` |
| [ProductHeight](../Theoretical/Bounds/Heights/ProductHeight.lean#L19) | P486 · `Bounds.LogPotential.product_height` `Bounds.LogPotential.price_one` `Bounds.LogPotential.price_two` |
| [Regularization](../Theoretical/Bounds/Heights/Regularization.lean#L13) | Via P475 · `Bounds.LogPotential.width_pos`<br>III 14.1 · `Bounds.LogPotential.difference`<br>Via III 14.3 · `Bounds.LogPotential.mass_range` `Bounds.LogPotential.potential_range` `Bounds.LogPotential.sandwich` |
| [ScalarLog](../Theoretical/Bounds/Heights/ScalarLog.lean#L13) | Via P483 · `Bounds.LogPotential.log_two`<br>P483 · `Bounds.LogPotential.between` `Bounds.LogPotential.at_zero` `Bounds.LogPotential.decreasing`<br>Via III 14.2 · `Bounds.LogPotential.log_over_e` `Bounds.LogPotential.kernel_tail`<br>III 14.2 · `Bounds.LogPotential.scalar_bound` |
| [StarExistence](../Theoretical/Bounds/Incidence/StarExistence.lean#L19) | Via P490 · `Bounds.Panels.write_shape` |
| [StarGram](../Theoretical/Bounds/Incidence/StarGram.lean#L19) | Via III 15.1 · `Bounds.Panels.shape_field` `Bounds.Panels.column_gram` |
| [StarOrbit](../Theoretical/Bounds/Incidence/StarOrbit.lean#L20) | Via P490 · `Bounds.Panels.arrow_axis` `Bounds.Panels.read_sign`<br>Via III 15.1 · `Bounds.Panels.displayed_sign` |
| [StarProjection](../Theoretical/Bounds/Incidence/StarProjection.lean#L21) | Via P490 · `Bounds.Panels.obeys_port` `Bounds.Panels.write_port` |
| [StarRecovery](../Theoretical/Bounds/Incidence/StarRecovery.lean#L19) | Via III 15.1 · `Bounds.Panels.read_extra` |
| [StarRestriction](../Theoretical/Bounds/Incidence/StarRestriction.lean#L20) | Via III 15.1 · `Bounds.Panels.read_shape` `Bounds.Panels.read_test` |
| [StarWeights](../Theoretical/Bounds/Incidence/StarWeights.lean#L18) | Via III 15.1 · `Bounds.Panels.shape_root` `Bounds.Panels.shape_blank` `Bounds.Panels.shape_branch`<br>Via P490 · `Bounds.Panels.active_count`<br>Via III 15.1 · `Bounds.Panels.flip_star` `Bounds.Panels.shape_gram` |
| [AdjointNorm](../Theoretical/Bounds/Inertia/AdjointNorm.lean#L17) | Via III 18.1 · `Bounds.Inertia.adjoint_bound` `Bounds.Inertia.remainder_range` |
| [FactorExtension](../Theoretical/Bounds/Inertia/FactorExtension.lean#L18) | Via III 18.1 · `Bounds.Inertia.extend_bound` |
| [NonpositiveSide](../Theoretical/Bounds/Inertia/NonpositiveSide.lean#L17) | III 18.1 · `Bounds.Inertia.off_positive`<br>Via P513 · `Bounds.Inertia.symmetric_difference`<br>Via III 18.1 · `Bounds.Inertia.comparison` |
| [ColumnError](../Theoretical/Bounds/KernelCut/ColumnError.lean#L15) | Via III 15.2 · `Bounds.Capacity.cross_pair` `Bounds.Capacity.retained_pair` `Bounds.Capacity.retained_norm` |
| [CutGram](../Theoretical/Bounds/KernelCut/CutGram.lean#L14) | Via III 15.2 · `Bounds.Capacity.lifted_norm` `Bounds.Capacity.lifted_pair` |
| [CutRange](../Theoretical/Bounds/KernelCut/CutRange.lean#L17) | Via III 15.2 · `Bounds.Capacity.cut_range` `Bounds.Capacity.exact_range` `Bounds.Capacity.expansion` |
| [ExactCells](../Theoretical/Bounds/KernelCut/ExactCells.lean#L14) | Via III 15.2 · `Bounds.Capacity.part_cross` |
| [MatrixCut](../Theoretical/Bounds/KernelCut/MatrixCut.lean#L17) | Via III 15.2 · `Bounds.Capacity.kernel_projector` `Bounds.Capacity.strict_rows` |
| [ColumnSum](../Theoretical/Bounds/KernelPacking/ColumnSum.lean#L15) | Via III 15.2 · `Bounds.Capacity.rows_injective` `Bounds.Capacity.fixed_range` |
| [CountRange](../Theoretical/Bounds/KernelPacking/CountRange.lean#L14) | Via III 15.2 · `Bounds.Capacity.count_range` `Bounds.Capacity.score_from_count` |
| [Covariance](../Theoretical/Bounds/KernelPacking/Covariance.lean#L15) | Via III 15.2 · `Bounds.Capacity.spread_positive` `Bounds.Capacity.spread_self` `Bounds.Capacity.contract` `Bounds.Capacity.compressed` |
| [EnergyRows](../Theoretical/Bounds/KernelPacking/EnergyRows.lean#L14) | Via III 15.2 · `Bounds.Capacity.row_subset` `Bounds.Capacity.energy_nonneg` `Bounds.Capacity.energy_zero` `Bounds.Capacity.row_dual` |
| [FieldGram](../Theoretical/Bounds/KernelPacking/FieldGram.lean#L15) | Via III 15.2 · `Bounds.Capacity.field_sum` `Bounds.Capacity.field_defect` `Bounds.Capacity.field_spread` |
| [GramTotal](../Theoretical/Bounds/KernelPacking/GramTotal.lean#L14) | Via III 15.2 · `Bounds.Capacity.scalar_sum_sq` `Bounds.Capacity.gram_total` |
| [GramVectors](../Theoretical/Bounds/KernelPacking/GramVectors.lean#L14) | Via III 15.2 · `Bounds.Capacity.interchange` `Bounds.Capacity.interchange_four` `Bounds.Capacity.gram_vectors` `Bounds.Capacity.gram_error` |
| [Operators](../Theoretical/Bounds/KernelPacking/Operators.lean#L15) | Via P488 · `Bounds.Capacity.move`<br>Via III 11.1 · `Bounds.Capacity.act` `Bounds.Capacity.bound`<br>Via III 15.2 · `Bounds.Capacity.quadratic`<br>P488 · `Bounds.Capacity.squares`<br>Via III 15.2 · `Bounds.Capacity.act_sum`<br>Via III 11.1 · `Bounds.Capacity.act_one`<br>Via III 15.2 · `Bounds.Capacity.rank_image` |
| [ResidualBounds](../Theoretical/Bounds/KernelPacking/ResidualBounds.lean#L14) | Via III 15.2 · `Bounds.Capacity.gram_norm` `Bounds.Capacity.cross_norm` |
| [RowCut](../Theoretical/Bounds/KernelPacking/RowCut.lean#L14) | Via III 15.2 · `Bounds.Capacity.cut_row` |
| [SquareBudget](../Theoretical/Bounds/KernelPacking/SquareBudget.lean#L15) | Via III 15.2 · `Bounds.Capacity.budget` `Bounds.Capacity.residual_bound` |
| [AnchorBounds](../Theoretical/Bounds/Labels/AnchorBounds.lean#L17) | Via P532 · `Bounds.Anchor.ratio_small`<br>P532 · `Bounds.Anchor.vertex_tag` |
| [AnchorPlane](../Theoretical/Bounds/Labels/AnchorPlane.lean#L19) | Via III 22.1 · `Bounds.Anchor.plane_coordinates` `Bounds.Anchor.simplex_coordinates` |
| [AspectPairs](../Theoretical/Bounds/Labels/AspectPairs.lean#L19) | P533 · `Bounds.Anchor.Labels.all_pairs` |
| [CenteredBasis](../Theoretical/Bounds/Labels/CenteredBasis.lean#L18) | Via III 22.1 · `Bounds.Anchor.ones_square` `Bounds.Anchor.centered_plane` `Bounds.Anchor.vertex_plane`<br>Via P532 · `Bounds.Anchor.centered_inner` `Bounds.Anchor.vertex_inner`<br>Via III 22.1 · `Bounds.Anchor.centered_gram` |
| [CenteredSum](../Theoretical/Bounds/Labels/CenteredSum.lean#L18) | Via III 22.1 · `Bounds.Anchor.sum_centered` `Bounds.Anchor.sum_vertex` `Bounds.Anchor.vertex_gram` `Bounds.Anchor.vertex_unit` |
| [LabelDistances](../Theoretical/Bounds/Labels/LabelDistances.lean#L19) | P533 · `Bounds.Anchor.label_interval` `Bounds.Anchor.term_interval` |
| [LabelOverlap](../Theoretical/Bounds/Labels/LabelOverlap.lean#L17) | Via III 22.1 · `Bounds.Anchor.tag_zero`<br>P532 · `Bounds.Anchor.tag_small`<br>Via III 22.1 · `Bounds.Anchor.separated_tags` |
| [LabelSize](../Theoretical/Bounds/Labels/LabelSize.lean#L18) | Via P533 · `Bounds.Anchor.reserve_size`<br>P533 · `Bounds.Anchor.simplex_size` `Bounds.Anchor.aspect_bound` |
| [PairLabels](../Theoretical/Bounds/Labels/PairLabels.lean#L17) | Via III 22.1 · `Bounds.Anchor.coord_count` `Bounds.Anchor.ones_inner` `Bounds.Anchor.pattern_zero`<br>Via P532 · `Bounds.Anchor.pattern_prod` |
| [PairedNorm](../Theoretical/Bounds/Labels/PairedNorm.lean#L16) | Via III 22.1 · `Bounds.Anchor.tag_plane`<br>Via P532 · `Bounds.Anchor.tag_prod`<br>Via III 22.1 · `Bounds.Anchor.tag_norm`<br>Via P532 · `Bounds.Anchor.pattern_abs` |
| [PlaneBasis](../Theoretical/Bounds/Labels/PlaneBasis.lean#L19) | Via III 22.1 · `Bounds.Anchor.Labels.independent` `Bounds.Anchor.Labels.basis` |
| [RescaleChart](../Theoretical/Bounds/Labels/RescaleChart.lean#L18) | Via P533 · `Bounds.Anchor.Labels.scale_simplex`<br>Via III 22.1 · `Bounds.Anchor.Labels.chart` |
| [IntegralBound](../Theoretical/Bounds/LayerIntegral/IntegralBound.lean#L15) | Via III 17.2 · `Bounds.Level.integrated` |
| [LayerSum](../Theoretical/Bounds/LayerIntegral/LayerSum.lean#L15) | Via P513 · `Bounds.Level.count_integrable`<br>Via III 16.2 · `Bounds.Level.count_integral`<br>Via P511 · `Bounds.Level.layer_lower`<br>Via P513 · `Bounds.Level.layer_value` |
| [StepIntegral](../Theoretical/Bounds/LayerIntegral/StepIntegral.lean#L13) | Via P511 · `Bounds.Level.step_integrable` `Bounds.Level.step_integral`<br>Via III 18.2 · `Bounds.Level.count_le_zero`<br>Via P511 · `Bounds.Level.count_pos` |
| [ChosenAxes](../Theoretical/Bounds/LayerPrice/ChosenAxes.lean#L24) | Via P513 · `Bounds.Budget.axes_spec` `Bounds.Budget.chosen_columns` |
| [ChosenCuts](../Theoretical/Bounds/LayerPrice/ChosenCuts.lean#L23) | Via P513 · `Bounds.Budget.chosen_bounds`<br>Via III 18.2 · `Bounds.Budget.chosen_edge` |
| [FiniteHeights](../Theoretical/Bounds/LayerPrice/FiniteHeights.lean#L24) | P511 · `Bounds.Budget.finite_height` `Bounds.Budget.price_measurable` `Bounds.Budget.price_integrable` |
| [NaturalScale](../Theoretical/Bounds/LayerPrice/NaturalScale.lean#L22) | Via P476 · `Bounds.Budget.gram_scale`<br>Via P513 · `Bounds.Budget.scale_gram` |
| [NaturalTail](../Theoretical/Bounds/LayerPrice/NaturalTail.lean#L22) | Via P513 · `Bounds.Budget.natural_bounds` |
| [PriceBound](../Theoretical/Bounds/LayerPrice/PriceBound.lean#L25) | P513 · `Bounds.Budget.price_bounds`<br>Via P513 · `Bounds.Budget.price_zero` `Bounds.Budget.price_full` |
| [PriceIntegral](../Theoretical/Bounds/LayerPrice/PriceIntegral.lean#L15) | Via P511 · `Bounds.Level.integrated_price` |
| [PriceSupport](../Theoretical/Bounds/LayerPrice/PriceSupport.lean#L25) | Via P513 · `Bounds.Budget.price_empty`<br>Via P511 · `Bounds.Budget.at_bounds`<br>Via P513 · `Bounds.Budget.at_full` |
| [FiveVariables](../Theoretical/Bounds/LengthForms/FiveVariables.lean#L14) | III 20.1 · `Bounds.Bag.scaled_coefficient` `Bounds.Bag.MeyerDiagonal.rational`<br>III 20.2 · `Bounds.Bag.represent_four` |
| [FourLengths](../Theoretical/Bounds/LengthForms/FourLengths.lean#L16) | Via III 20.2 · `Bounds.Bag.four_lengths` |
| [LineSplit](../Theoretical/Bounds/LengthForms/LineSplit.lean#L15) | Via III 20.2 · `Bounds.Bag.remove_line` |
| [MixNorm](../Theoretical/Bounds/LengthForms/MixNorm.lean#L14) | Via III 20.2 · `Bounds.Bag.scale_line` `Bounds.Bag.add_line` `Bounds.Bag.add_scaled` |
| [NormColumn](../Theoretical/Bounds/LengthForms/NormColumn.lean#L15) | Via III 20.2 · `Bounds.Bag.positive_diagonal` `Bounds.Bag.sample_line` |
| [PositiveRational](../Theoretical/Bounds/LengthForms/PositiveRational.lean#L15) | Via III 20.2 · `Bounds.Bag.of_re` `Bounds.Bag.rat_length` `Bounds.Bag.rational_step` |
| [RealLength](../Theoretical/Bounds/LengthForms/RealLength.lean#L15) | Via III 20.2 · `Bounds.Bag.real_length` |
| [SelectedLength](../Theoretical/Bounds/LengthForms/SelectedLength.lean#L16) | Via III 20.2 · `Bounds.Bag.select_length` |
| [TwoPairs](../Theoretical/Bounds/LengthForms/TwoPairs.lean#L16) | Via III 20.2 · `Bounds.Bag.gaussian_norm` `Bounds.Bag.two_pairs` |
| [FirstMatch](../Theoretical/Bounds/LengthSearch/FirstMatch.lean#L12) | Via III 20.2 · `Bounds.Bag.enumeration_complete` `Bounds.Bag.succeeds_of_value` `Bounds.Bag.first_match` |
| [FourToMany](../Theoretical/Bounds/LengthSearch/FourToMany.lean#L13) | P527 · `Bounds.Bag.diagonal_length` |
| [RepresentLength](../Theoretical/Bounds/LengthSearch/RepresentLength.lean#L13) | III 20.2 · `Bounds.Bag.represent_length` |
| [ChooseLetters](../Theoretical/Bounds/Letters/ChooseLetters.lean#L18) | Via P494 · `Bounds.Capacity.half_pair` `Bounds.Capacity.choose_letters` `Bounds.Capacity.cells_admissible`<br>Via P488 · `Bounds.Capacity.cells_entries` |
| [EdgeTiles](../Theoretical/Bounds/Letters/EdgeTiles.lean#L17) | Via P488 · `Bounds.Capacity.edge_tiles` |
| [FoldTest](../Theoretical/Bounds/Letters/FoldTest.lean#L18) | Via P488 · `Bounds.Capacity.expand_test` `Bounds.Capacity.sum_tests` |
| [GramTiles](../Theoretical/Bounds/Letters/GramTiles.lean#L17) | Via P488 · `Bounds.Capacity.constant_part` `Bounds.Capacity.gram_tiles` |
| [InputAverage](../Theoretical/Bounds/Letters/InputAverage.lean#L17) | Via P488 · `Bounds.Capacity.four_products` `Bounds.Capacity.cancel_pair` |
| [TileAction](../Theoretical/Bounds/Letters/TileAction.lean#L19) | Via P488 · `Bounds.Capacity.eval_action`<br>P490 · `Bounds.Capacity.plain_feasible`<br>Via P488 · `Bounds.Capacity.negative` |
| [TileLaws](../Theoretical/Bounds/Letters/TileLaws.lean#L17) | Via P488 · `Bounds.Capacity.reverse_value` `Bounds.Capacity.eval_tile` `Bounds.Capacity.eval_law` |
| [TileReading](../Theoretical/Bounds/Letters/TileReading.lean#L19) | Via P488 · `Bounds.Capacity.tile_read` `Bounds.Capacity.pair_read` `Bounds.Capacity.bill_read` |
| [UnitFields](../Theoretical/Bounds/Letters/UnitFields.lean#L18) | Via P488 · `Bounds.Capacity.tile_field` `Bounds.Capacity.tile_unit` `Bounds.Capacity.evaluate_field` `Bounds.Capacity.evaluate_unit` |
| [TwoFrames](../Theoretical/Bounds/LineLoss/TwoFrames.lean#L13) | Via III 12.1 · `Bounds.Loss.first_unit` `Bounds.Loss.moving_unit` `Bounds.Loss.axis_cross` `Bounds.Loss.line_units` |
| [CellWeights](../Theoretical/Bounds/LinearSample/CellWeights.lean#L20) | Via P441 · `Bounds.Local.vector_energy`<br>Via P444 · `Bounds.Local.cell_weight_bound` `Bounds.Local.cell_weights` |
| [CombinedLoss](../Theoretical/Bounds/LinearSample/CombinedLoss.lean#L21) | Via III 9.2 · `Bounds.Local.word_count`<br>Via P445 · `Bounds.Local.insert_budget` `Bounds.Local.edgewise_loss`<br>P445 · `Bounds.Local.total_error`<br>Via III 9.2 · `Bounds.Local.small_sample` |
| [EndpointMass](../Theoretical/Bounds/LinearSample/EndpointMass.lean#L19) | Via III 9.2 · `Bounds.Local.weights_positive`<br>Via P443 · `Bounds.Local.incident_mem` `Bounds.Local.incident_lower` `Bounds.Local.loads_at_word`<br>Via III 9.2 · `Bounds.Local.mass_sum` |
| [IncidentBudget](../Theoretical/Bounds/LinearSample/IncidentBudget.lean#L18) | Via P443 · `Bounds.Local.log_payment` `Bounds.Local.excess_cap`<br>P443 · `Bounds.Local.incident_budget`<br>Via III 9.2 · `Bounds.Local.uniform_budget` |
| [PosteriorDisagreement](../Theoretical/Bounds/LinearSample/PosteriorDisagreement.lean#L21) | Via P443 · `Bounds.Local.replica_sq` `Bounds.Local.sample_cell`<br>P443 · `Bounds.Local.sample_disagreement` |
| [VectorSample](../Theoretical/Bounds/LinearSample/VectorSample.lean#L19) | Via P444 · `Bounds.Local.running_sample` `Bounds.Local.sample_energy`<br>P444 · `Bounds.Local.sample_bound` |
| [CommonValue](../Theoretical/Bounds/LocalIndex/CommonValue.lean#L16) | Via III 11.1 · `Bounds.LocalIndex.int_value` `Bounds.LocalIndex.nat_value` `Bounds.LocalIndex.divides_value` `Bounds.LocalIndex.residue_zero` `Bounds.LocalIndex.one_congruence` |
| [CoordinatesDvd](../Theoretical/Bounds/LocalIndex/CoordinatesDvd.lean#L14) | Via III 11.1 · `Bounds.LocalIndex.image_dvd` `Bounds.LocalIndex.left_dvd` `Bounds.LocalIndex.coordinate_dvd` `Bounds.LocalIndex.right_onto` |
| [LocalQuotient](../Theoretical/Bounds/LocalIndex/LocalQuotient.lean#L15) | Via III 11.1 · `Bounds.LocalIndex.inputs_kernel` `Bounds.LocalIndex.input_index` `Bounds.LocalIndex.index_log` `Bounds.LocalIndex.cost_log` |
| [PadicTest](../Theoretical/Bounds/LocalIndex/PadicTest.lean#L16) | Via III 11.1 · `Bounds.LocalIndex.cleared_entry` `Bounds.LocalIndex.clear_action`<br>III 11.1 · `Bounds.LocalIndex.input_iff` |
| [ProductResidues](../Theoretical/Bounds/LocalIndex/ProductResidues.lean#L17) | Via III 11.1 · `Bounds.LocalIndex.padic_factors`<br>III 11.1 · `Bounds.LocalIndex.residues_onto` `Bounds.LocalIndex.residues_test`<br>Via III 11.1 · `Bounds.LocalIndex.digits_size` |
| [ConditionalContinuity](../Theoretical/Bounds/LocalMaps/ConditionalContinuity.lean#L19) | Via P445 · `Bounds.Local.gibbs_continuous` `Bounds.Local.weights_continuous` `Bounds.Local.bias_continuous` |
| [ExponentialLaw](../Theoretical/Bounds/LocalMaps/ExponentialLaw.lean#L18) | Via P445 · `Bounds.Local.exp_sum_pos` `Bounds.Local.gibbs_positive` `Bounds.Local.gibbs_total`<br>P445 · `Bounds.Local.gibbs_peak` |
| [NormTriangle](../Theoretical/Bounds/LocalMaps/NormTriangle.lean#L21) | Via P446 · `Bounds.Local.len_frob` `Bounds.Local.len_nonneg`<br>Via III 9.1 · `Bounds.Local.len_sq`<br>Via P446 · `Bounds.Local.len_mul` `Bounds.Local.len_scale` `Bounds.Local.len_sub`<br>Via III 9.2 · `Bounds.Local.len_tri` `Bounds.Local.len_unit`<br>Via P444 · `Bounds.Local.len_loss` |
| [RuleAccuracy](../Theoretical/Bounds/LocalMaps/RuleAccuracy.lean#L19) | Via P445 · `Bounds.Local.log_factor`<br>P445 · `Bounds.Local.rule_bound` |
| [ScoreContinuity](../Theoretical/Bounds/LocalMaps/ScoreContinuity.lean#L21) | Via P445 · `Bounds.Local.forecast_continuous` `Bounds.Local.loss_continuous` `Bounds.Local.update_continuous`<br>P445 · `Bounds.Local.fixed_rule` |
| [TransferLength](../Theoretical/Bounds/LocalMaps/TransferLength.lean#L19) | Via III 9.2 · `Bounds.Local.endpoint_loss` `Bounds.Local.loss_transfer` |
| [FiniteResidues](../Theoretical/Bounds/LocalRing/FiniteResidues.lean#L14) | Via P493 · `Bounds.Congruence.cross_integer` `Bounds.Congruence.two_powers`<br>P493 · `Bounds.Congruence.return_power` |
| [PrimeBase](../Theoretical/Bounds/LocalRing/PrimeBase.lean#L14) | Via P492 · `Bounds.Congruence.local_int`<br>Via P493 · `Bounds.Congruence.local_nat`<br>Via P492 · `Bounds.Congruence.local_zero`<br>Via P495 · `Bounds.Congruence.local_one` `Bounds.Congruence.localAt.add` `Bounds.Congruence.localAt.neg`<br>Via P494 · `Bounds.Congruence.localAt.sub`<br>Via P495 · `Bounds.Congruence.localAt.mul`<br>Via P493 · `Bounds.Congruence.local_sum`<br>Via P494 · `Bounds.Congruence.multiple_zero` `Bounds.Congruence.multiple.local` `Bounds.Congruence.multiple.mul` `Bounds.Congruence.multiple.add` `Bounds.Congruence.multiple_sum` |
| [RingClosure](../Theoretical/Bounds/LocalRing/RingClosure.lean#L14) | Via P493 · `Bounds.Congruence.integral_identity` `Bounds.Congruence.rationalAt.mul` `Bounds.Congruence.rationalAt.power` `Bounds.Congruence.vanishes.mul` `Bounds.Congruence.vanishes.add` `Bounds.Congruence.identity_level` `Bounds.Congruence.level_transpose` `Bounds.Congruence.level_mul` `Bounds.Congruence.level_pow` |
| [NearSimplexGram](../Theoretical/Bounds/LocalScale/NearSimplexGram.lean#L15) | Via III 9.1 · `Bounds.Local.center_apply` `Bounds.Local.apply_center` `Bounds.Local.center_identity` `Bounds.Local.augmentation_pair`<br>III 9.1 · `Bounds.Local.center_gram` |
| [SharpDistortion](../Theoretical/Bounds/LocalScale/SharpDistortion.lean#L15) | Via III 9.1 · `Bounds.Local.lifted_lower`<br>III 9.1 · `Bounds.Local.sharp_lifted_cross` `Bounds.Local.sharp_height` |
| [LocalTransport](../Theoretical/Bounds/LocalSmith/LocalTransport.lean#L15) | Via III 11.1 · `Bounds.LocalIndex.local_action` `Bounds.LocalIndex.integral_image` `Bounds.LocalIndex.changed_kernel` |
| [PowerResidues](../Theoretical/Bounds/LocalSmith/PowerResidues.lean#L15) | Via III 11.1 · `Bounds.LocalIndex.integral_power` `Bounds.LocalIndex.changed_onto` |
| [QuotientDepth](../Theoretical/Bounds/LocalSmith/QuotientDepth.lean#L15) | Via III 11.1 · `Bounds.LocalIndex.digit_annihilator` `Bounds.LocalIndex.input_annihilator` `Bounds.LocalIndex.local_quotient` |
| [RealHilbertBound](../Theoretical/Bounds/MarkedErrors/RealHilbertBound.lean#L18) | Via III 22.3 · `Bounds.Anchor.real_trace_dominates` `Bounds.Anchor.real_hilbert_bound`<br>III 22.3 · `Bounds.Anchor.entry_estimate` |
| [ColumnInner](../Theoretical/Bounds/MarkedFrames/ColumnInner.lean#L19) | Via P535 · `Bounds.Anchor.column_inner` `Bounds.Anchor.assemble_column`<br>Via III 22.3 · `Bounds.Anchor.column_unit` `Bounds.Anchor.assemble_frame` |
| [FrameChange](../Theoretical/Bounds/MarkedFrames/FrameChange.lean#L21) | Via P407 · `Bounds.Anchor.norm_isometric_left` `Bounds.Anchor.norm_isometric_right`<br>P407 · `Bounds.Anchor.frame_change` |
| [FrameSpectrum](../Theoretical/Bounds/MarkedFrames/FrameSpectrum.lean#L16) | III 22.3 · `Bounds.Anchor.frame_singular_values` `Bounds.Anchor.Represents.singular_values` |
| [FrameTrace](../Theoretical/Bounds/MarkedFrames/FrameTrace.lean#L22) | Via P536 · `Bounds.Anchor.trace_cross`<br>Via P535 · `Bounds.Anchor.norm_scaled`<br>Via P536 · `Bounds.Anchor.energy_scaled` |
| [MarkedValues](../Theoretical/Bounds/MarkedFrames/MarkedValues.lean#L24) | P535 · `Bounds.Anchor.distance_matrix` `Bounds.Anchor.Represents.cross_norm`<br>P536 · `Bounds.Anchor.Represents.cross_energy` |
| [RealSupport](../Theoretical/Bounds/MarkedFrames/RealSupport.lean#L23) | P407 · `Bounds.Anchor.support_frame`<br>Via III 22.3 · `Bounds.Anchor.support_table`<br>Via P537 · `Bounds.Anchor.Represents.profile` |
| [ColumnCut](../Theoretical/Bounds/MetricCuts/ColumnCut.lean#L20) | Via P502 · `Bounds.Flow.positive_compression`<br>P502 · `Bounds.Flow.positive_metric_block`<br>Via P502 · `Bounds.Flow.inverse_compression`<br>Via P513 · `Bounds.Flow.retained_low` `Bounds.Flow.iso_mul`<br>Via P504 · `Bounds.Flow.keep_columns` |
| [CompressionTest](../Theoretical/Bounds/MetricCuts/CompressionTest.lean#L20) | Via P504 · `Bounds.Flow.gram_difference`<br>P504 · `Bounds.Flow.compressed_error` `Bounds.Flow.compressed_table` |
| [CutScore](../Theoretical/Bounds/MetricCuts/CutScore.lean#L22) | Via P510 · `Bounds.Flow.count_cut`<br>Via P504 · `Bounds.Flow.window_ratio` |
| [DiagonalOrder](../Theoretical/Bounds/MetricCuts/DiagonalOrder.lean#L23) | Via III 16.2 · `Bounds.Flow.resolved_le`<br>Via P513 · `Bounds.Flow.resolve_high`<br>Via III 16.2 · `Bounds.Flow.resolve_original`<br>Via P512 · `Bounds.Flow.resolve_reciprocal` |
| [LogSpectrum](../Theoretical/Bounds/MetricCuts/LogSpectrum.lean#L22) | P503 · `Bounds.Flow.list_volume`<br>Via III 18.2 · `Bounds.Flow.list_nonneg`<br>P503 · `Bounds.Flow.count_height` `Bounds.Flow.shifted_height` |
| [LostNorm](../Theoretical/Bounds/MetricCuts/LostNorm.lean#L20) | Via P504 · `Bounds.Flow.lost_form` `Bounds.Flow.lost_gram`<br>P504 · `Bounds.Flow.lost_norm`<br>Via P504 · `Bounds.Flow.cost_shift` `Bounds.Flow.discarded` |
| [MetricGrowth](../Theoretical/Bounds/MetricCuts/MetricGrowth.lean#L18) | Via P502 · `Bounds.Flow.mass_nonneg`<br>P502 · `Bounds.Flow.above_identity` |
| [MetricLayer](../Theoretical/Bounds/MetricCuts/MetricLayer.lean#L23) | Via P504 · `Bounds.Flow.layer_packing` |
| [MetricTail](../Theoretical/Bounds/MetricCuts/MetricTail.lean#L21) | Via P504 · `Bounds.Flow.outside_le`<br>Via P513 · `Bounds.Flow.inside_le`<br>Via P502 · `Bounds.Flow.compress_le`<br>Via P513 · `Bounds.Flow.selected_inverse` |
| [ThresholdProjection](../Theoretical/Bounds/MetricCuts/ThresholdProjection.lean#L21) | Via P513 · `Bounds.Flow.spectral_proj` `Bounds.Flow.spectral_rank`<br>Via P504 · `Bounds.Flow.spectral_frame` `Bounds.Flow.height_le` |
| [MetricBand](../Theoretical/Bounds/MetricEndpoints/MetricBand.lean#L19) | Via P502 · `Bounds.Flow.reciprocal_band`<br>P502 · `Bounds.Flow.compressed_band`<br>III 16.2 · `Bounds.Flow.exponential_band` |
| [ChargeArithmetic](../Theoretical/Bounds/Observation/ChargeArithmetic.lean#L24) | Via P511 · `Bounds.Budget.adjust_bound` `Bounds.Budget.loss_small` |
| [CompressionMass](../Theoretical/Bounds/Observation/CompressionMass.lean#L26) | Via P515 · `Bounds.Budget.lift_multiply` `Bounds.Budget.lift_rank` `Bounds.Budget.lift_mass` `Bounds.Budget.compress_start` |
| [FixedLength](../Theoretical/Bounds/Observation/FixedLength.lean#L20) | Via P502 · `Bounds.Flow.fixed_length` |
| [InitialRank](../Theoretical/Bounds/Observation/InitialRank.lean#L27) | Via P511 · `Bounds.Budget.rank_sum_initial`<br>Via P515 · `Bounds.Budget.range_mass` `Bounds.Budget.initial_rank_pos` |
| [IntegrateLog](../Theoretical/Bounds/Observation/IntegrateLog.lean#L21) | Via P502 · `Bounds.Flow.log_curve`<br>P502 · `Bounds.Flow.log_ceiling` |
| [IntervalLog](../Theoretical/Bounds/Observation/IntervalLog.lean#L22) | Via P512 · `Bounds.Budget.speed_bound`<br>P512 · `Bounds.Budget.individual_spread` |
| [LiftVelocity](../Theoretical/Bounds/Observation/LiftVelocity.lean#L28) | Via P515 · `Bounds.Budget.lift_projection` `Bounds.Budget.lift_velocity` `Bounds.Budget.lift_path` `Bounds.Budget.lift_value` |
| [LogDirection](../Theoretical/Bounds/Observation/LogDirection.lean#L22) | Via P502 · `Bounds.Flow.direction_derivative` `Bounds.Flow.direction_upper` |
| [MotionBounds](../Theoretical/Bounds/Observation/MotionBounds.lean#L21) | P512 · `Bounds.Flow.log_motion` |
| [SpreadBounds](../Theoretical/Bounds/Observation/SpreadBounds.lean#L18) | III 18.2 · `Bounds.Flow.center_energy`<br>Via P512 · `Bounds.Flow.direction_square` |
| [SpreadCost](../Theoretical/Bounds/Observation/SpreadCost.lean#L25) | Via P513 · `Bounds.Budget.all_active` `Bounds.Budget.none_active`<br>Via P511 · `Bounds.Budget.fee_nonneg`<br>P513 · `Bounds.Budget.support_fee` |
| [TrialData](../Theoretical/Bounds/Observation/TrialData.lean#L29) | Via P515 · `Bounds.Budget.prepare`<br>Via P513 · `Bounds.Budget.Trial.penalty_eq`<br>Via III 18.3 · `Bounds.Budget.Trial.penalty_nonneg`<br>Via P513 · `Bounds.Budget.parameter_bound` |
| [LastColumn](../Theoretical/Bounds/Obstruction/LastColumn.lean#L16) | Via III 20.1 · `Bounds.Bag.last_column` |
| [LastCoordinates](../Theoretical/Bounds/Obstruction/LastCoordinates.lean#L15) | Via III 20.1 · `Bounds.Bag.last_coordinates` `Bounds.Bag.scaled_obstruction` |
| [LocalSeven](../Theoretical/Bounds/Obstruction/LocalSeven.lean#L14) | Via III 20.1 · `Bounds.Bag.square_mod_eight` `Bounds.Bag.seven_local` `Bounds.Bag.no_seven` |
| [ResidualLength](../Theoretical/Bounds/Obstruction/ResidualLength.lean#L15) | Via III 20.1 · `Bounds.Bag.last_blocks` `Bounds.Bag.forced_length` |
| [SevenLengths](../Theoretical/Bounds/Obstruction/SevenLengths.lean#L16) | Via III 20.1 · `Bounds.Bag.three_coordinates` `Bounds.Bag.single_coordinate` `Bounds.Bag.length_seven` |
| [SharpMatrix](../Theoretical/Bounds/Obstruction/SharpMatrix.lean#L18) | Via III 20.1 · `Bounds.Bag.last_rank` `Bounds.Bag.last_positive` `Bounds.Bag.last_entries` |
| [UnitExtension](../Theoretical/Bounds/Obstruction/UnitExtension.lean#L14) | P523 · `Bounds.Bag.extend_identity`<br>Via III 20.1 · `Bounds.Bag.scalar_field` `Bounds.Bag.scalar_gram` |
| [UnitResidual](../Theoretical/Bounds/Obstruction/UnitResidual.lean#L15) | P523 · `Bounds.Bag.length_witness` |
| [CornerRoot](../Theoretical/Bounds/OrientedCut/CornerRoot.lean#L19) | Via III 12.3 · `Bounds.Oriented.projection_nonneg` `Bounds.Oriented.projection_interval` `Bounds.Oriented.corner_bound` `Bounds.Oriented.root_square` `Bounds.Oriented.norm_root` `Bounds.Oriented.root_one` `Bounds.Oriented.root_cross` |
| [IncomingCut](../Theoretical/Bounds/OrientedCut/IncomingCut.lean#L14) | Via III 12.3 · `Bounds.Oriented.incoming_pos` `Bounds.Oriented.incoming_self` `Bounds.Oriented.incoming_edge` `Bounds.Oriented.edge_small` `Bounds.Oriented.recover` |
| [LowRank](../Theoretical/Bounds/OrientedCut/LowRank.lean#L14) | Via III 12.3 · `Bounds.Oriented.low_add_above`<br>III 12.3 · `Bounds.Oriented.cut_card` `Bounds.Oriented.low_space` |
| [TransferCut](../Theoretical/Bounds/OrientedCut/TransferCut.lean#L14) | Via III 12.3 · `Bounds.Oriented.triple_norm` `Bounds.Oriented.incoming_corner` `Bounds.Oriented.from_table` `Bounds.Oriented.rank_transfer` |
| [ReverseBound](../Theoretical/Bounds/OrientedExamples/ReverseBound.lean#L12) | Via III 12.3 · `Bounds.Oriented.inward_bound` `Bounds.Oriented.outward_bound` |
| [ScalarCount](../Theoretical/Bounds/OrientedExamples/ScalarCount.lean#L13) | Via III 12.3 · `Bounds.Oriented.reverse_star` `Bounds.Oriented.scalar_count` `Bounds.Oriented.scalar_le_one` `Bounds.Oriented.finite_three` |
| [ScalarWitness](../Theoretical/Bounds/OrientedExamples/ScalarWitness.lean#L12) | Via III 12.3 · `Bounds.Oriented.outward_witness` `Bounds.Oriented.inward_witness` |
| [FirstFour](../Theoretical/Bounds/Panel/FirstFour.lean#L14) | Via III 15.1 · `Bounds.Panels.zero_rev` `Bounds.Panels.plane_orth` `Bounds.Panels.four_clique` `Bounds.Panels.front_columns` |
| [FixedReader](../Theoretical/Bounds/Panel/FixedReader.lean#L15) | Via III 15.1 · `Bounds.Panels.front_complete` |
| [FrameRemainder](../Theoretical/Bounds/Panel/FrameRemainder.lean#L15) | Via III 15.1 · `Bounds.Panels.remainder` |
| [FrontPair](../Theoretical/Bounds/Panel/FrontPair.lean#L17) | Via III 15.1 · `Bounds.Panels.filler_field` `Bounds.Panels.filler_clique` `Bounds.Panels.filler_full` |
| [PanelAmplify](../Theoretical/Bounds/Panel/PanelAmplify.lean#L15) | Via III 15.1 · `Bounds.Panels.lift_residue` |
| [PortRepeat](../Theoretical/Bounds/Panel/PortRepeat.lean#L15) | Via III 15.1 · `Bounds.Panels.axis_repeat` `Bounds.Panels.graph_repeat` `Bounds.Panels.next_axis` |
| [RearPair](../Theoretical/Bounds/Panel/RearPair.lean#L16) | Via III 15.1 · `Bounds.Panels.plane_projection` `Bounds.Panels.plane_fixed` `Bounds.Panels.rectangular_orth` `Bounds.Panels.plane_map` |
| [SpareRoom](../Theoretical/Bounds/Panel/SpareRoom.lean#L14) | Via III 15.1 · `Bounds.Panels.pick_columns` `Bounds.Panels.two_columns` |
| [CountingPairs](../Theoretical/Bounds/Petersen/CountingPairs.lean#L16) | III 8.1 · `Bounds.Petersen.incidence_counts` `Bounds.Petersen.incidence_products` `Bounds.Petersen.incidence_degrees` `Bounds.Petersen.incidence_sums` `Bounds.Petersen.constant_moment` |
| [FrameColumns](../Theoretical/Bounds/Petersen/FrameColumns.lean#L13) | Via III 8.1 · `Bounds.Petersen.coordinate_frames`<br>III 8.1 · `Bounds.Petersen.standard_frames` |
| [PairClique](../Theoretical/Bounds/Petersen/PairClique.lean#L14) | Via P440 · `Bounds.Petersen.coordinate_size` `Bounds.Petersen.clique_bound` `Bounds.Petersen.choice_injective`<br>P440 · `Bounds.Petersen.clique_max` |
| [PairColumns](../Theoretical/Bounds/Petersen/PairColumns.lean#L14) | Via III 21.2 · `Bounds.Petersen.column_injective`<br>Via P440 · `Bounds.Petersen.separate_column` `Bounds.Petersen.repeated_injective`<br>P440 · `Bounds.Petersen.tensor_frames` |
| [PairPowers](../Theoretical/Bounds/Petersen/PairPowers.lean#L16) | Via III 21.2 · `Bounds.Petersen.tensor_integer`<br>P440 · `Bounds.Petersen.tensor_diagonal`<br>Via P440 · `Bounds.Petersen.tensor_trace`<br>P440 · `Bounds.Petersen.tensor_sum`<br>Via P440 · `Bounds.Petersen.tensor_gram`<br>P440 · `Bounds.Petersen.tensor_positive` `Bounds.Petersen.tensor_parameter` `Bounds.Petersen.tensor_support` |
| [SingleClique](../Theoretical/Bounds/Petersen/SingleClique.lean#L10) | Via P440 · `Bounds.Petersen.no_triangle` `Bounds.Petersen.pair_bound` `Bounds.Petersen.two_options` `Bounds.Petersen.option_injective`<br>Via III 21.2 · `Bounds.Petersen.pick_injective` |
| [SingleWeights](../Theoretical/Bounds/Petersen/SingleWeights.lean#L10) | III 8.1 · `Bounds.Petersen.increasing` `Bounds.Petersen.distinct_pairs` `Bounds.Petersen.all_pairs`<br>Via P440 · `Bounds.Petersen.diagonal` `Bounds.Petersen.separate`<br>Via III 8.1 · `Bounds.Petersen.row_sum`<br>P438 · `Bounds.Petersen.integer_gram` `Bounds.Petersen.single_gram` |
| [ThreeSpaces](../Theoretical/Bounds/Petersen/ThreeSpaces.lean#L14) | III 8.1 · `Bounds.Petersen.three_actions` `Bounds.Petersen.split_spaces` |
| [AxisMask](../Theoretical/Bounds/Placement/AxisMask.lean#L16) | Via P492 · `Bounds.Capacity.coordinate_axis` `Bounds.Capacity.local_axis` `Bounds.Capacity.square_column` `Bounds.Capacity.square_flat` `Bounds.Capacity.first_coordinate` |
| [CapitalFrame](../Theoretical/Bounds/Placement/CapitalFrame.lean#L17) | Via P492 · `Bounds.Capacity.tag_scale` `Bounds.Capacity.rational_frame` `Bounds.Capacity.rational_box` `Bounds.Capacity.rational_action` |
| [ChangeFrame](../Theoretical/Bounds/Placement/ChangeFrame.lean#L14) | Via P492 · `Bounds.Capacity.change_frame` `Bounds.Capacity.change_column` `Bounds.Capacity.written_entries` |
| [CompleteGram](../Theoretical/Bounds/Placement/CompleteGram.lean#L15) | P492 · `Bounds.Capacity.rational_pair`<br>Via P492 · `Bounds.Capacity.shrink_gap` `Bounds.Capacity.placed_gap` `Bounds.Capacity.gap_rank` |
| [CongruentPair](../Theoretical/Bounds/Placement/CongruentPair.lean#L16) | Via P492 · `Bounds.Capacity.match_columns` |
| [EntryMask](../Theoretical/Bounds/Placement/EntryMask.lean#L15) | Via P492 · `Bounds.Capacity.tag_row` `Bounds.Capacity.tag_entry` |
| [FieldMask](../Theoretical/Bounds/Placement/FieldMask.lean#L16) | Via P492 · `Bounds.Capacity.coordinate_iff`<br>Via III 15.1 · `Bounds.Capacity.coordinate_projection`<br>Via P492 · `Bounds.Capacity.coordinate_local`<br>Via III 15.1 · `Bounds.Capacity.coordinate_mass`<br>Via P492 · `Bounds.Capacity.rational_entries` |
| [LiftLocal](../Theoretical/Bounds/Placement/LiftLocal.lean#L14) | Via P492 · `Bounds.Capacity.localized.star` `Bounds.Capacity.localized.mul` `Bounds.Capacity.localized.square` |
| [LiftMask](../Theoretical/Bounds/Placement/LiftMask.lean#L15) | Via P492 · `Bounds.Capacity.amp_at` `Bounds.Capacity.lift_coordinate` `Bounds.Capacity.lift_local` |
| [PlaceCoordinate](../Theoretical/Bounds/Placement/PlaceCoordinate.lean#L15) | P492 · `Bounds.Capacity.place_coordinate` |
| [PlaceRational](../Theoretical/Bounds/Placement/PlaceRational.lean#L14) | P492 · `Bounds.Capacity.place_rational` |
| [RationalGram](../Theoretical/Bounds/Placement/RationalGram.lean#L16) | Via P492 · `Bounds.Capacity.rational_length` `Bounds.Capacity.seven_coefficients` |
| [SevenAxes](../Theoretical/Bounds/Placement/SevenAxes.lean#L15) | Via P492 · `Bounds.Capacity.restricted_coord` `Bounds.Capacity.restricted_gram` `Bounds.Capacity.self_factor` `Bounds.Capacity.scaled_gram` |
| [ShiftColumns](../Theoretical/Bounds/Placement/ShiftColumns.lean#L16) | Via P492 · `Bounds.Capacity.columns_field`<br>P491 · `Bounds.Capacity.columns_gram`<br>Via P492 · `Bounds.Capacity.columns_align` |
| [PowerWeights](../Theoretical/Bounds/PortCounting/PowerWeights.lean#L17) | III 8.1 · `Bounds.Weighted.weight_injective` `Bounds.Weighted.constant_word` `Bounds.Weighted.constant_data` `Bounds.Weighted.polynomial_small` |
| [ColumnRows](../Theoretical/Bounds/PortTests/ColumnRows.lean#L18) | Via III 21.2 · `Bounds.Port.unit_columns` `Bounds.Port.frame_entry` `Bounds.Port.bundle_entry` `Bounds.Port.sum_diagonal` `Bounds.Port.error_valid` `Bounds.Port.error_small` `Bounds.Port.read_tolerance` `Bounds.Port.scale_tolerance` |
| [LiftColumns](../Theoretical/Bounds/PortTests/LiftColumns.lean#L18) | Via III 21.2 · `Bounds.Port.split_fits` `Bounds.Port.frame_to_scalar` |
| [PortDegree](../Theoretical/Bounds/PortTests/PortDegree.lean#L19) | Via III 21.2 · `Bounds.Port.hard_iff` `Bounds.Port.hard_group` `Bounds.Port.hard_card` `Bounds.Port.colAdj_iff` `Bounds.Port.colAdj_reverse` `Bounds.Port.colAdj_bound` |
| [PortLift](../Theoretical/Bounds/PortTests/PortLift.lean#L16) | Via III 21.2 · `Bounds.Port.build_lift` `Bounds.Port.is_hard` `Bounds.Port.test_iff`<br>P530 · `Bounds.Port.soft_count` |
| [ReadColumns](../Theoretical/Bounds/PortTests/ReadColumns.lean#L19) | Via III 21.2 · `Bounds.Port.exact_entry` `Bounds.Port.bundle_ortho` `Bounds.Port.bundle_hard` `Bounds.Port.diagonal_trace` |
| [ScaleCosts](../Theoretical/Bounds/PortTests/ScaleCosts.lean#L16) | Via III 21.2 · `Bounds.Port.dimension_extra` `Bounds.Port.reduce_upper` `Bounds.Port.reduce_lower` |
| [WidthDegree](../Theoretical/Bounds/PortTests/WidthDegree.lean#L14) | III 21.2 · `Bounds.Port.hard_columns` `Bounds.Port.metric_count` `Bounds.Port.port_clique` `Bounds.Port.width_degree` |
| [WindowBounds](../Theoretical/Bounds/PortTests/WindowBounds.lean#L18) | Via III 21.2 · `Bounds.Port.window_ge` `Bounds.Port.window_lower` `Bounds.Port.window_upper` |
| [ColorRows](../Theoretical/Bounds/Preference/ColorRows.lean#L14) | Via III 9.2 · `Bounds.Preference.second_deletion` `Bounds.Preference.either_face` |
| [Dominating](../Theoretical/Bounds/Preference/Dominating.lean#L14) | Via III 9.2 · `Bounds.Preference.low_unique` `Bounds.Preference.retain` `Bounds.Preference.tied` `Bounds.Preference.size_condition` `Bounds.Preference.no_tie` `Bounds.Preference.image_low` |
| [FlagCount](../Theoretical/Bounds/Preference/FlagCount.lean#L15) | Via III 9.2 · `Bounds.Preference.parity_count` `Bounds.Preference.cell_parity` `Bounds.Preference.face_parity` `Bounds.Preference.balanced` |
| [OuterFace](../Theoretical/Bounds/Preference/OuterFace.lean#L15) | Via III 9.2 · `Bounds.Preference.zero_face` `Bounds.Preference.empty_faces` `Bounds.Preference.outer_neighbor` |
| [PivotChoice](../Theoretical/Bounds/Preference/PivotChoice.lean#L14) | Via III 9.2 · `Bounds.Preference.blocked_by` `Bounds.Preference.chosen_max` `Bounds.Preference.pivot_exists` `Bounds.Preference.pivot_unique` `Bounds.Preference.label_unique` |
| [PivotCount](../Theoretical/Bounds/Preference/PivotCount.lean#L14) | Via III 9.2 · `Bounds.Preference.side_choice` `Bounds.Preference.choice_side` `Bounds.Preference.two_neighbors` |
| [SwapColor](../Theoretical/Bounds/Preference/SwapColor.lean#L14) | Via III 9.2 · `Bounds.Preference.face_injective` `Bounds.Preference.face_labels` `Bounds.Preference.erase_color` `Bounds.Preference.side_kind` `Bounds.Preference.erase_face` `Bounds.Preference.add_face` `Bounds.Preference.has_deletion` |
| [TwoPivots](../Theoretical/Bounds/Preference/TwoPivots.lean#L14) | Via III 9.2 · `Bounds.Preference.two_moves` |
| [ConjugateHeight](../Theoretical/Bounds/PrimitivePrice/ConjugateHeight.lean#L18) | Via III 14.3 · `Bounds.LogPotential.conjugate_height` |
| [DenominatorProduct](../Theoretical/Bounds/PrimitivePrice/DenominatorProduct.lean#L15) | Via III 14.3 · `Bounds.LogPotential.finite_max_support` `Bounds.LogPotential.denominator_product` |
| [GaussContent](../Theoretical/Bounds/PrimitivePrice/GaussContent.lean#L15) | Via III 14.3 · `Bounds.LogPotential.local_contribution` |
| [GaussEstimate](../Theoretical/Bounds/PrimitivePrice/GaussEstimate.lean#L17) | Via III 14.3 · `Bounds.LogPotential.nonarch_place` `Bounds.LogPotential.integer_estimate` `Bounds.LogPotential.primitive_gauss` |
| [GaussLinear](../Theoretical/Bounds/PrimitivePrice/GaussLinear.lean#L15) | Via III 14.3 · `Bounds.LogPotential.gauss_linear` `Bounds.LogPotential.gauss_product` |
| [LocalProduct](../Theoretical/Bounds/PrimitivePrice/LocalProduct.lean#L16) | Via III 14.3 · `Bounds.LogPotential.height_product` `Bounds.LogPotential.complex_places` `Bounds.LogPotential.place_product` |
| [LogDenominator](../Theoretical/Bounds/PrimitivePrice/LogDenominator.lean#L16) | Via III 14.3 · `Bounds.LogPotential.norm_log_max` `Bounds.LogPotential.embedding_height_formula` |
| [PolynomialFactor](../Theoretical/Bounds/PrimitivePrice/PolynomialFactor.lean#L15) | Via III 14.3 · `Bounds.LogPotential.generator_factor` `Bounds.LogPotential.generator_logs` |
| [PrimitivePart](../Theoretical/Bounds/PrimitivePrice/PrimitivePart.lean#L11) | Via III 14.3 · `Bounds.LogPotential.primitive_part` `Bounds.LogPotential.positive_primitive` |
| [SingleOrientation](../Theoretical/Bounds/Profiles/SingleOrientation.lean#L14) | Via III 12.2 · `Bounds.Loss.single_orientation`<br>III 12.2 · `Bounds.Loss.edge_count_once`<br>Via III 12.2 · `Bounds.Loss.single_fits` `Bounds.Loss.single_scores`<br>III 12.2 · `Bounds.Loss.single_endpoints` |
| [BoxMinimum](../Theoretical/Bounds/RankFace/BoxMinimum.lean#L24) | Via P509 · `Bounds.Budget.compact_box`<br>P509 · `Bounds.Budget.box_minimum` |
| [BoxPerturb](../Theoretical/Bounds/RankFace/BoxPerturb.lean#L23) | P509 · `Bounds.Budget.extreme_line` |
| [EnergyLimit](../Theoretical/Bounds/RankFace/EnergyLimit.lean#L21) | Via P509 · `Bounds.Budget.face_distance`<br>P509 · `Bounds.Budget.reduce_rank` |
| [InteriorRank](../Theoretical/Bounds/RankFace/InteriorRank.lean#L24) | P509 · `Bounds.Budget.interior_rank` |
| [RelativeBound](../Theoretical/Bounds/RankFace/RelativeBound.lean#L21) | Via P509 · `Bounds.Budget.commute_diff` `Bounds.Budget.positive_square_le` `Bounds.Budget.bound_sandwich` `Bounds.Budget.bound_perturb` |
| [SmallVariation](../Theoretical/Bounds/RankFace/SmallVariation.lean#L21) | Via P509 · `Bounds.Budget.simultaneous_scale` `Bounds.Budget.small_variation` |
| [TraceDefect](../Theoretical/Bounds/RankFace/TraceDefect.lean#L21) | Via P510 · `Bounds.Budget.trace_mono`<br>Via P509 · `Bounds.Budget.trace_corner` `Bounds.Budget.trace_defect` |
| [VariationSpace](../Theoretical/Bounds/RankFace/VariationSpace.lean#L22) | Via P509 · `Bounds.Budget.image_basis` `Bounds.Budget.interior_variation` |
| [ClosedTuples](../Theoretical/Bounds/RankPatterns/ClosedTuples.lean#L16) | Via III 10.3 · `Bounds.Patterns.windows_nonempty` `Bounds.Patterns.windows_bounded` `Bounds.Patterns.threshold_le` `Bounds.Patterns.above_threshold` `Bounds.Patterns.closed_at_threshold` |
| [FinitePatterns](../Theoretical/Bounds/RankPatterns/FinitePatterns.lean#L14) | Via III 10.3 · `Bounds.Patterns.feasible_nonempty` `Bounds.Patterns.bounded_patterns` `Bounds.Patterns.finite_feasible` `Bounds.Patterns.decrement` `Bounds.Patterns.below_total` |
| [SelectRank](../Theoretical/Bounds/RankPatterns/SelectRank.lean#L15) | Via III 10.3 · `Bounds.Patterns.independent_slice` `Bounds.Patterns.select_rank` |
| [TupleEnvelope](../Theoretical/Bounds/RankPatterns/TupleEnvelope.lean#L16) | Via III 10.3 · `Bounds.Patterns.weighted_mono` `Bounds.Patterns.support_bounds` `Bounds.Patterns.support_at` `Bounds.Patterns.weighted_linear` `Bounds.Patterns.weighted_scale` `Bounds.Patterns.weighted_total` |
| [TupleReduction](../Theoretical/Bounds/RankPatterns/TupleReduction.lean#L15) | Via III 10.3 · `Bounds.Patterns.reduce_table`<br>III 10.3 · `Bounds.Patterns.downward`<br>Via III 10.3 · `Bounds.Patterns.rank_box` `Bounds.Patterns.within_one` |
| [BridgeMeans](../Theoretical/Bounds/ReadMetric/BridgeMeans.lean#L14) | Via P529 · `Bounds.Bridge.centers_inner` `Bounds.Bridge.split_mean` `Bounds.Bridge.signed_mean` |
| [EdgeTest](../Theoretical/Bounds/ReadMetric/EdgeTest.lean#L15) | Via P529 · `Bounds.Bridge.mean_const` `Bounds.Bridge.mean_bound`<br>P529 · `Bounds.Bridge.mean_decode` |
| [Mixed](../Theoretical/Bounds/ReadMetric/Mixed.lean#L14) | Via P529 · `Bounds.Bridge.mean_opposite` `Bounds.Bridge.same_row` `Bounds.Bridge.mean_same` `Bounds.Bridge.decoded_norm` |
| [BridgeSize](../Theoretical/Bounds/Reserve/BridgeSize.lean#L14) | Via III 21.1 · `Bounds.Bridge.height_bounds`<br>P528 · `Bounds.Bridge.width_bounds`<br>Via III 21.1 · `Bounds.Bridge.reserve_pos` `Bounds.Bridge.reserve_small` |
| [ColorBlock](../Theoretical/Bounds/Reserve/ColorBlock.lean#L17) | Via P528 · `Bounds.Bridge.raised_inner` `Bounds.Bridge.raised_norm` `Bounds.Bridge.raised_distinct` |
| [CrossDistance](../Theoretical/Bounds/Reserve/CrossDistance.lean#L17) | P529 · `Bounds.Bridge.raised_test`<br>Via III 21.1 · `Bounds.Bridge.move_points` |
| [DirectSpace](../Theoretical/Bounds/Reserve/DirectSpace.lean#L16) | Via P528 · `Bounds.Bridge.combine_inner` `Bounds.Bridge.main_inner` `Bounds.Bridge.simplex_inner` |
| [InputRange](../Theoretical/Bounds/Reserve/InputRange.lean#L14) | Via III 21.1 · `Bounds.Bridge.target_bound`<br>P528 · `Bounds.Bridge.between_range` `Bounds.Bridge.within_range`<br>Via P529 · `Bounds.Bridge.length_interval` |
| [Internal](../Theoretical/Bounds/Reserve/Internal.lean#L16) | Via P528 · `Bounds.Bridge.equal_sign_length`<br>P528 · `Bounds.Bridge.raised_within` `Bounds.Bridge.raised_between` |
| [SimplexFrame](../Theoretical/Bounds/Reserve/SimplexFrame.lean#L16) | Via III 21.1 · `Bounds.Bridge.simplex_exists` `Bounds.Bridge.axes_card` `Bounds.Bridge.fresh_coordinates`<br>P528 · `Bounds.Bridge.neighbor_iff`<br>III 21.1 · `Bounds.Bridge.neighbor_degree` |
| [GrowthTransfer](../Theoretical/Bounds/ResourceOrder/GrowthTransfer.lean#L15) | Via P451 · `Bounds.Experiment.rescaled_limits` `Bounds.Experiment.log_exponents` |
| [JointDrops](../Theoretical/Bounds/ResourceOrder/JointDrops.lean#L10) | III 10.1 · `Bounds.Experiment.efficient_iff`<br>Via III 10.1 · `Bounds.Experiment.drop_iff` `Bounds.Experiment.drops_finite` `Bounds.Experiment.efficient_finite` |
| [JointMinimum](../Theoretical/Bounds/ResourceOrder/JointMinimum.lean#L10) | Via III 10.1 · `Bounds.Experiment.meets.raise` `Bounds.Experiment.denominator_le` `Bounds.Experiment.orderAt_le` `Bounds.Experiment.cap_antitone` |
| [AngleLimit](../Theoretical/Bounds/Rotation/AngleLimit.lean#L14) | Via P493 · `Bounds.Congruence.pulse_limit`<br>P493 · `Bounds.Congruence.vanish_transverse` |
| [LongStep](../Theoretical/Bounds/Rotation/LongStep.lean#L16) | Via P493 · `Bounds.Congruence.local_mirror` `Bounds.Congruence.local_turn` `Bounds.Congruence.maximal_angle` |
| [Mirror](../Theoretical/Bounds/Rotation/Mirror.lean#L15) | Via P493 · `Bounds.Congruence.mirror_action` `Bounds.Congruence.mirror_symm` `Bounds.Congruence.mirror_sq` `Bounds.Congruence.turn_orthogonal`<br>Via III 15.4 · `Bounds.Congruence.mirror_fixed`<br>Via P493 · `Bounds.Congruence.mirror_reverse`<br>Via III 15.4 · `Bounds.Congruence.dot_positive` `Bounds.Congruence.normal_unit` `Bounds.Congruence.normal_switch`<br>Via P493 · `Bounds.Congruence.basis_dot` `Bounds.Congruence.basis_unit`<br>P493 · `Bounds.Congruence.basis_off` |
| [NoPeriod](../Theoretical/Bounds/Rotation/NoPeriod.lean#L15) | Via P493 · `Bounds.Congruence.scaled_integral`<br>P493 · `Bounds.Congruence.no_return`<br>Via P493 · `Bounds.Congruence.large_projection` |
| [Plane](../Theoretical/Bounds/Rotation/Plane.lean#L14) | Via P493 · `Bounds.Congruence.mirrored_coeff` `Bounds.Congruence.plane_power` `Bounds.Congruence.reversing_power` `Bounds.Congruence.coordinate_pair` `Bounds.Congruence.plane_value` `Bounds.Congruence.plane_size` |
| [Recursions](../Theoretical/Bounds/Rotation/Recursions.lean#L14) | Via P493 · `Bounds.Congruence.pulse_one` `Bounds.Congruence.trace_step` `Bounds.Congruence.trace_recursion` |
| [FourthBound](../Theoretical/Bounds/RowMoments/FourthBound.lean#L17) | P444 · `Bounds.Local.fluctuation_bound` `Bounds.Local.squared_error` |
| [IncrementSquare](../Theoretical/Bounds/RowMoments/IncrementSquare.lean#L17) | Via P444 · `Bounds.Local.running_step`<br>P444 · `Bounds.Local.row_increment` |
| [OrderedCross](../Theoretical/Bounds/RowMoments/OrderedCross.lean#L17) | Via P444 · `Bounds.Local.ordered_cross` `Bounds.Local.distinct_cross` `Bounds.Local.predictable_prior` `Bounds.Local.predictable_slope` |
| [PrefixMoment](../Theoretical/Bounds/RowMoments/PrefixMoment.lean#L15) | Via P444 · `Bounds.Local.weight_unit`<br>P444 · `Bounds.Local.partial_second`<br>Via P444 · `Bounds.Local.slope_sq` |
| [RangeWeights](../Theoretical/Bounds/RowMoments/RangeWeights.lean#L16) | Via P444 · `Bounds.Local.penalty_nonneg` `Bounds.Local.penalty_cap` `Bounds.Local.penalty_cost` `Bounds.Local.penalty_sq` |
| [RowSquare](../Theoretical/Bounds/RowMoments/RowSquare.lean#L16) | Via P444 · `Bounds.Local.energy_decomposition` |
| [SquaredMartingale](../Theoretical/Bounds/RowMoments/SquaredMartingale.lean#L15) | Via P444 · `Bounds.Local.squared_sum` |
| [BorderFormula](../Theoretical/Bounds/Schur/BorderFormula.lean#L14) | Via III 11.1 · `Bounds.Schur.border_factor` `Bounds.Schur.list_border` `Bounds.Schur.border_one` |
| [DoubleExtension](../Theoretical/Bounds/Schur/DoubleExtension.lean#L14) | Via III 11.1 · `Bounds.Schur.list_pair` `Bounds.Schur.border_two` `Bounds.Schur.new_pivot` `Bounds.Schur.residual_step` |
| [NestedDeterminant](../Theoretical/Bounds/Schur/NestedDeterminant.lean#L15) | Via III 11.1 · `Bounds.Schur.residual_empty` `Bounds.Schur.sweep_identity` |
| [RowHistory](../Theoretical/Bounds/Schur/RowHistory.lean#L12) | Via III 11.1 · `Bounds.Schur.sweep_append` `Bounds.Schur.record_first` `Bounds.Schur.pivots_append` `Bounds.Schur.pivots_length` `Bounds.Schur.sweep_hermitian` |
| [StageUpdate](../Theoretical/Bounds/Schur/StageUpdate.lean#L12) | Via P070 · `Bounds.Schur.pack_parts` `Bounds.Schur.packed_zero`<br>Via III 11.1 · `Bounds.Schur.packed_diagonal` `Bounds.Schur.packed_step` `Bounds.Schur.step_hermitian` |
| [ProductTally](../Theoretical/Bounds/SchurArithmetic/ProductTally.lean#L14) | Via III 11.1 · `Bounds.Schur.raw_product` `Bounds.Schur.raw_quotient` |
| [RawBounds](../Theoretical/Bounds/SchurArithmetic/RawBounds.lean#L13) | Via P070 · `Bounds.Schur.fits_width`<br>Via III 11.1 · `Bounds.Schur.fits_mono` `Bounds.Schur.integer_product` `Bounds.Schur.one_product` `Bounds.Schur.two_products` `Bounds.Schur.integer_den` `Bounds.Schur.den_nonzero` |
| [SumTally](../Theoretical/Bounds/SchurArithmetic/SumTally.lean#L14) | Via III 11.1 · `Bounds.Schur.raw_sum` `Bounds.Schur.raw_difference` |
| [WorkTrace](../Theoretical/Bounds/SchurArithmetic/WorkTrace.lean#L13) | Via III 11.1 · `Bounds.Schur.work_values` `Bounds.Schur.work_profile`<br>Via P070 · `Bounds.Schur.profile_bound` `Bounds.Schur.work_fits` |
| [BitFormat](../Theoretical/Bounds/SchurBits/BitFormat.lean#L12) | Via III 11.1 · `Bounds.Schur.width_le_iff` `Bounds.Schur.input_width` `Bounds.Schur.common_pos` `Bounds.Schur.common_dvd` `Bounds.Schur.common_bound` |
| [ClearedMinor](../Theoretical/Bounds/SchurBits/ClearedMinor.lean#L17) | Via III 11.1 · `Bounds.Schur.minor_image` `Bounds.Schur.minor_norm` `Bounds.Schur.integer_parts` `Bounds.Schur.component_bound` |
| [ClearingBound](../Theoretical/Bounds/SchurBits/ClearingBound.lean#L12) | Via III 11.1 · `Bounds.Schur.numerator_image` `Bounds.Schur.numerator_bound` `Bounds.Schur.natAbs_real` `Bounds.Schur.complex_bound` |
| [CoordinateSize](../Theoretical/Bounds/SchurBits/CoordinateSize.lean#L14) | Via III 11.1 · `Bounds.Schur.coordinate_fractions` `Bounds.Schur.ratio_size` |
| [FractionBound](../Theoretical/Bounds/SchurBits/FractionBound.lean#L12) | Via P070 · `Bounds.Schur.reduced_bound` `Bounds.Schur.quotient_width`<br>Via III 11.1 · `Bounds.Schur.padded_width` |
| [GaussianImage](../Theoretical/Bounds/SchurBits/GaussianImage.lean#L14) | Via III 11.1 · `Bounds.Schur.integral_image` `Bounds.Schur.gaussian_bound` `Bounds.Schur.integral_bound` |
| [MinorBound](../Theoretical/Bounds/SchurBits/MinorBound.lean#L12) | Via III 11.1 · `Bounds.Schur.count_permutations` `Bounds.Schur.factorial_bound` `Bounds.Schur.minor_bound` |
| [RealDeterminant](../Theoretical/Bounds/SchurBits/RealDeterminant.lean#L17) | Via III 11.1 · `Bounds.Schur.principal_size` `Bounds.Schur.principal_image` `Bounds.Schur.clearing_ratio` |
| [GramEstimate](../Theoretical/Bounds/SchurResidual/GramEstimate.lean#L14) | Via III 11.1 · `Bounds.Schur.scalar_square` `Bounds.Schur.scalar_gram` `Bounds.Schur.residual_entry` |
| [MagnitudeBudget](../Theoretical/Bounds/SchurResidual/MagnitudeBudget.lean#L16) | Via III 11.1 · `Bounds.Schur.scale_input` `Bounds.Schur.scalar_product_bound` `Bounds.Schur.entry_bound` `Bounds.Schur.integer_width` `Bounds.Schur.present_bound` |
| [ProductEstimate](../Theoretical/Bounds/SchurResidual/ProductEstimate.lean#L15) | Via III 11.1 · `Bounds.Schur.entry_product` `Bounds.Schur.scaled_product` |
| [RealFormula](../Theoretical/Bounds/SchurResidual/RealFormula.lean#L12) | Via III 11.1 · `Bounds.Schur.real_formula` `Bounds.Schur.real_symmetric` |
| [RealInput](../Theoretical/Bounds/SchurResidual/RealInput.lean#L12) | Via III 11.1 · `Bounds.Schur.embed_mul` `Bounds.Schur.embed_sub` `Bounds.Schur.embed_smul` `Bounds.Schur.embed_one` `Bounds.Schur.embed_transpose` `Bounds.Schur.present_embed` |
| [ResidualBits](../Theoretical/Bounds/SchurResidual/ResidualBits.lean#L12) | Via III 11.1 · `Bounds.Schur.edge_bits` `Bounds.Schur.state_mono` `Bounds.Schur.work_mono` |
| [ResidualEquivalent](../Theoretical/Bounds/SchurResidual/ResidualEquivalent.lean#L13) | Via I 12.1 · `Bounds.Schur.present_image`<br>Via III 11.1 · `Bounds.Schur.present_hermitian` |
| [UniformBudget](../Theoretical/Bounds/SchurResidual/UniformBudget.lean#L14) | Via III 11.1 · `Bounds.Schur.scale_order` `Bounds.Schur.caps_state` `Bounds.Schur.caps_work` |
| [AcceptedBlock](../Theoretical/Bounds/SchurTest/AcceptedBlock.lean#L13) | Via III 11.1 · `Bounds.Schur.pivot_subset` `Bounds.Schur.removed_psd` `Bounds.Schur.block_psd` |
| [CertifiedRows](../Theoretical/Bounds/SchurTest/CertifiedRows.lean#L13) | Via III 11.1 · `Bounds.Schur.zero_preserved` `Bounds.Schur.row_eliminated` `Bounds.Schur.inspected_zero` `Bounds.Schur.tail_inspected` |
| [PivotFailure](../Theoretical/Bounds/SchurTest/PivotFailure.lean#L16) | P070 · `Bounds.Schur.gate_iff` `Bounds.Schur.zero_failure`<br>Via III 11.1 · `Bounds.Schur.failed_gate` |
| [PositiveSweep](../Theoretical/Bounds/SchurTest/PositiveSweep.lean#L15) | Via III 11.1 · `Bounds.Schur.pivot_loss` `Bounds.Schur.successful_loss` `Bounds.Schur.accepted_psd` |
| [Rejected](../Theoretical/Bounds/SchurTest/Rejected.lean#L17) | Via III 11.1 · `Bounds.Schur.rejected` |
| [ResidualForm](../Theoretical/Bounds/SchurTest/ResidualForm.lean#L14) | Via III 11.1 · `Bounds.Schur.residual_action` `Bounds.Schur.residual_quad` `Bounds.Schur.reverse_quad` |
| [ReversePivot](../Theoretical/Bounds/SchurTest/ReversePivot.lean#L16) | Via III 11.1 · `Bounds.Schur.step_subfield` `Bounds.Schur.row_subfield` `Bounds.Schur.reverse_pivot` |
| [SingleColumn](../Theoretical/Bounds/SchurTest/SingleColumn.lean#L14) | Via III 11.1 · `Bounds.Schur.quad_nonneg`<br>Via P070 · `Bounds.Schur.quad_unit` `Bounds.Schur.quad_shift` |
| [SplitInput](../Theoretical/Bounds/SharedSharpness/SplitInput.lean#L18) | Via III 11.1 · `Bounds.LocalIndex.input_zero` `Bounds.LocalIndex.split_input` |
| [EdgeRange](../Theoretical/Bounds/SharpCharge/EdgeRange.lean#L15) | P508 · `Bounds.Budget.pair_entry`<br>Via III 18.2 · `Bounds.Budget.pairCode_detects` `Bounds.Budget.pair_count`<br>III 18.2 · `Bounds.Budget.target_inertia` |
| [LayerEnvelope](../Theoretical/Bounds/SharpCharge/LayerEnvelope.lean#L20) | Via III 18.2 · `Bounds.Budget.crossing_bounds`<br>III 18.2 · `Bounds.Budget.fee_mean` |
| [LayerRange](../Theoretical/Bounds/SharpCharge/LayerRange.lean#L17) | P508 · `Bounds.Budget.rank_cover`<br>III 18.2 · `Bounds.Budget.layer_bounds`<br>P513 · `Bounds.Budget.height_bounds` |
| [PositiveIndex](../Theoretical/Bounds/SharpCharge/PositiveIndex.lean#L18) | Via P513 · `Bounds.Inertia.zero_component` `Bounds.Inertia.on_positive`<br>P513 · `Bounds.Inertia.index_range` |
| [SourceRange](../Theoretical/Bounds/SharpCharge/SourceRange.lean#L17) | P508 · `Bounds.Budget.corner_inverse`<br>Via III 18.2 · `Bounds.Budget.complementary_zero`<br>III 18.2 · `Bounds.Budget.source_inertia` |
| [WindowArea](../Theoretical/Bounds/SharpCharge/WindowArea.lean#L13) | Via III 18.2 · `Bounds.Level.crossing_low` `Bounds.Level.crossing_high` `Bounds.Level.crossing_nonnegative` `Bounds.Level.crossing_integrable`<br>Via P513 · `Bounds.Level.centered_sum`<br>P513 · `Bounds.Level.crossing_integral` |
| [BinaryDistance](../Theoretical/Bounds/SharpLoss/BinaryDistance.lean#L17) | III 9.2 · `Bounds.Local.sign_difference` `Bounds.Local.binary_four` |
| [SharpBudget](../Theoretical/Bounds/SharpLoss/SharpBudget.lean#L18) | III 9.2 · `Bounds.Local.expected_loss` |
| [ShortInformation](../Theoretical/Bounds/SharpLoss/ShortInformation.lean#L19) | III 9.2 · `Bounds.Local.sign_information` `Bounds.Local.sample_four` |
| [ShiftFeasibility](../Theoretical/Bounds/ShiftChains/ShiftFeasibility.lean#L14) | III 5.1 · `Bounds.Reduction.top_of_singular` `Bounds.Reduction.step_rank`<br>Via III 5.1 · `Bounds.Reduction.kernel_step` |
| [ShiftIteration](../Theoretical/Bounds/ShiftChains/ShiftIteration.lean#L13) | III 5.1 · `Bounds.Reduction.chain_length` `Bounds.Reduction.no_infinite_shifts`<br>Via III 5.1 · `Bounds.Reduction.terminal_chain` |
| [SupportDimension](../Theoretical/Bounds/ShiftChains/SupportDimension.lean#L14) | Via III 5.1 · `Bounds.Reduction.support_retraction`<br>III 5.1 · `Bounds.Reduction.real_support_dimension` `Bounds.Reduction.complex_support_dimension` |
| [TerminalCounts](../Theoretical/Bounds/ShiftChains/TerminalCounts.lean#L15) | Via III 5.1 · `Bounds.Reduction.terminal_kernel` `Bounds.Reduction.terminal_real` `Bounds.Reduction.terminal_complex` |
| [CodeBudget](../Theoretical/Bounds/Signs/CodeBudget.lean#L16) | Via P532 · `Bounds.Anchor.width_positive`<br>P532 · `Bounds.Anchor.dimension_budget` |
| [CodeLength](../Theoretical/Bounds/Signs/CodeLength.lean#L16) | Via P532 · `Bounds.Anchor.log_count` `Bounds.Anchor.width_lower`<br>Via III 22.1 · `Bounds.Anchor.width_room`<br>Via P532 · `Bounds.Anchor.width_large` `Bounds.Anchor.width_upper` |
| [SignChoice](../Theoretical/Bounds/Signs/SignChoice.lean#L16) | Via P532 · `Bounds.Anchor.budget_ineq` `Bounds.Anchor.fresh_word` |
| [SignCode](../Theoretical/Bounds/Signs/SignCode.lean#L19) | P532 · `Bounds.Anchor.sign_family`<br>Via III 22.1 · `Bounds.Anchor.code` |
| [SignSum](../Theoretical/Bounds/Signs/SignSum.lean#L17) | Via P532 · `Bounds.Anchor.correlation_swap`<br>P532 · `Bounds.Anchor.sum_exp_sign` `Bounds.Anchor.sign_moment` `Bounds.Anchor.moment_bound` |
| [SignTail](../Theoretical/Bounds/Signs/SignTail.lean#L16) | Via P532 · `Bounds.Anchor.weight_nonneg` `Bounds.Anchor.weight_bound` `Bounds.Anchor.correlation_small` |
| [SixTargets](../Theoretical/Bounds/SixCounts/SixTargets.lean#L15) | III 5.2 · `Bounds.Sparse.six_edge_count`<br>Via III 5.2 · `Bounds.Sparse.six_input` `Bounds.Sparse.six_direction` `Bounds.Sparse.six_hard` `Bounds.Sparse.six_soft` `Bounds.Sparse.six_equations`<br>III 5.2 · `Bounds.Sparse.six_affine_size` |
| [ClearedFactors](../Theoretical/Bounds/Smith/ClearedFactors.lean#L14) | Via III 11.1 · `Bounds.LocalIndex.diagonal_extract` `Bounds.LocalIndex.map_diag` `Bounds.LocalIndex.transfer` `Bounds.LocalIndex.factor_rank` |
| [IntegerBasis](../Theoretical/Bounds/Smith/IntegerBasis.lean#L14) | Via III 11.1 · `Bounds.LocalIndex.smith_columns` `Bounds.LocalIndex.smith_rows` |
| [MaxPole](../Theoretical/Bounds/Smith/MaxPole.lean#L14) | Via III 11.1 · `Bounds.LocalIndex.depth_exp` `Bounds.LocalIndex.max_pole` `Bounds.LocalIndex.sum_pole` |
| [PrimeGcd](../Theoretical/Bounds/Smith/PrimeGcd.lean#L15) | Via III 11.1 · `Bounds.LocalIndex.reduced_matrix` `Bounds.LocalIndex.unit_pivot` |
| [SmithFactors](../Theoretical/Bounds/Smith/SmithFactors.lean#L15) | Via III 11.1 · `Bounds.LocalIndex.integral_factors` `Bounds.LocalIndex.factor_count` |
| [BoundDimension](../Theoretical/Bounds/SoftDistance/BoundDimension.lean#L20) | Via III 9.1 · `Bounds.Local.close_budget`<br>P446 · `Bounds.Local.sample_budget` |
| [DilateLengths](../Theoretical/Bounds/SoftDistance/DilateLengths.lean#L20) | Via III 9.1 · `Bounds.Local.finish_distances` `Bounds.Local.finish_squared` |
| [EdgeLengths](../Theoretical/Bounds/SoftDistance/EdgeLengths.lean#L21) | Via III 9.1 · `Bounds.Local.label_adj` `Bounds.Local.label_ne` `Bounds.Local.label_degrees` `Bounds.Local.aspect_length` `Bounds.Local.normal_direction` |
| [LengthChange](../Theoretical/Bounds/SoftDistance/LengthChange.lean#L20) | Via P446 · `Bounds.Local.direction_error`<br>P446 · `Bounds.Local.motion_error` `Bounds.Local.final_dilation` |
| [MeanSquare](../Theoretical/Bounds/SoftDistance/MeanSquare.lean#L20) | Via P441 · `Bounds.Local.translation_bounds` `Bounds.Local.augment_energy`<br>Via III 9.1 · `Bounds.Local.lifted_diff`<br>P441 · `Bounds.Local.lifted_bound`<br>Via III 9.1 · `Bounds.Local.lifted_cross` |
| [NearHeight](../Theoretical/Bounds/SoftDistance/NearHeight.lean#L20) | Via III 9.1 · `Bounds.Local.near_height` `Bounds.Local.sampled_height` |
| [TranslateMeans](../Theoretical/Bounds/SoftDistance/TranslateMeans.lean#L22) | Via III 9.1 · `Bounds.Local.translate_diff` `Bounds.Local.translate_zero`<br>Via P441 · `Bounds.Local.centered_distance` `Bounds.Local.distance_total` |
| [GramCoordinates](../Theoretical/Bounds/SpectralBounds/GramCoordinates.lean#L18) | Via P472 · `Bounds.Spectral.insert_field` `Bounds.Spectral.restrict_cols` `Bounds.Spectral.restrict_both`<br>Via P477 · `Bounds.Spectral.restrict_one` `Bounds.Spectral.restrict_off`<br>Via P476 · `Bounds.Spectral.insert_iso`<br>Via P475 · `Bounds.Spectral.block_norm` `Bounds.Spectral.trace_size`<br>Via III 14.3 · `Bounds.Spectral.size_sum`<br>Via III 17.1 · `Bounds.Spectral.make_labels` |
| [GramMass](../Theoretical/Bounds/SpectralBounds/GramMass.lean#L18) | Via III 14.3 · `Bounds.Spectral.above_zero`<br>P475 · `Bounds.Spectral.cut_factor` `Bounds.Spectral.above_pos`<br>Via III 14.1 · `Bounds.Spectral.zero_fraction`<br>Via P474 · `Bounds.Spectral.inverse_fraction` `Bounds.Spectral.fraction_lt` |
| [GramNormalize](../Theoretical/Bounds/SpectralBounds/GramNormalize.lean#L15) | Via P504 · `Bounds.Spectral.inverse_estimate`<br>Via P475 · `Bounds.Spectral.dual_norm`<br>P475 · `Bounds.Spectral.normalized_pair` `Bounds.Spectral.cut_table` |
| [PositiveCut](../Theoretical/Bounds/SpectralBounds/PositiveCut.lean#L18) | Via III 12.3 · `Bounds.Spectral.high_rank` `Bounds.Spectral.truncate` |
| [AmbientLift](../Theoretical/Bounds/StabilityFlow/AmbientLift.lean#L19) | Via III 17.2 · `Bounds.Flow.extend_mul` `Bounds.Flow.extend_trace` `Bounds.Flow.extend_projection` `Bounds.Flow.extend_mass` `Bounds.Flow.extend_rank`<br>III 17.2 · `Bounds.Flow.extend_value` |
| [EmbedPaths](../Theoretical/Bounds/StabilityFlow/EmbedPaths.lean#L19) | Via III 17.2 · `Bounds.Flow.extend_velocity`<br>III 17.2 · `Bounds.Flow.extend_path` |
| [ProductNorm](../Theoretical/Bounds/StabilityFlow/ProductNorm.lean#L18) | Via P506 · `Bounds.Flow.product_change`<br>P506 · `Bounds.Flow.mass_change`<br>Via P506 · `Bounds.Flow.left_change` `Bounds.Flow.right_change` `Bounds.Flow.sandwich_change` |
| [RankStep](../Theoretical/Bounds/StabilityFlow/RankStep.lean#L20) | P517 · `Bounds.Flow.rank_step` `Bounds.Flow.rank_barrier` |
| [TimeScale](../Theoretical/Bounds/StabilityFlow/TimeScale.lean#L21) | Via III 18.4 · `Bounds.Flow.probe_limit` `Bounds.Flow.probe_large` `Bounds.Flow.probe_remainder` |
| [TraceEstimate](../Theoretical/Bounds/StabilityFlow/TraceEstimate.lean#L20) | Via P506 · `Bounds.Flow.projection_pair` `Bounds.Flow.mass_pair`<br>P506 · `Bounds.Flow.trace_distance` |
| [TrajectoryDistance](../Theoretical/Bounds/StabilityFlow/TrajectoryDistance.lean#L21) | P506 · `Bounds.Flow.trajectory_distance`<br>III 16.1 · `Bounds.Flow.projection_uniqueness` |
| [ValueDistance](../Theoretical/Bounds/StabilityFlow/ValueDistance.lean#L21) | P506 · `Bounds.Flow.value_change` `Bounds.Flow.reading_distance` |
| [VelocityLip](../Theoretical/Bounds/StabilityFlow/VelocityLip.lean#L20) | Via P506 · `Bounds.Flow.velocity_change`<br>P506 · `Bounds.Flow.velocity_lipschitz` |
| [Fifths](../Theoretical/Bounds/StackedInputs/Fifths.lean#L15) | Via III 11.1 · `Bounds.LocalIndex.fifth_den` `Bounds.LocalIndex.fifth_num` `Bounds.LocalIndex.fifth_projection` |
| [WeightedColumns](../Theoretical/Bounds/StackedInputs/WeightedColumns.lean#L15) | Via III 11.1 · `Bounds.LocalIndex.left_pick` `Bounds.LocalIndex.first_coordinates` `Bounds.LocalIndex.first_split` `Bounds.LocalIndex.paired_inner` `Bounds.LocalIndex.leading_entry` |
| [ParentPath](../Theoretical/Bounds/TreeOrder/ParentPath.lean#L17) | Via III 20.1 · `Bounds.Bag.prefix_to_root` `Bounds.Bag.parent_in_support` `Bounds.Bag.visit_compatible` |
| [PartialRows](../Theoretical/Bounds/TreeOrder/PartialRows.lean#L17) | P524 · `Bounds.Bag.induced_completion` `Bounds.Bag.restrict_completion` `Bounds.Bag.zero_height` |
| [UnrestrictedLength](../Theoretical/Bounds/TreeOrder/UnrestrictedLength.lean#L19) | Via III 20.2 · `Bounds.Bag.continuous_factor`<br>III 20.2 · `Bounds.Bag.continuous_bag` |
| [VisitTree](../Theoretical/Bounds/TreeOrder/VisitTree.lean#L14) | Via III 20.1 · `Bounds.Bag.exit_walk` `Bounds.Bag.extend_visits` `Bounds.Bag.connected_order` |
| [AffineWindow](../Theoretical/Bounds/TrialLimits/AffineWindow.lean#L24) | Via III 18.2 · `Bounds.Budget.affine_limit` `Bounds.Budget.delta_limit` |
| [CompleteDigits](../Theoretical/Bounds/TriangularGrid/CompleteDigits.lean#L15) | Via III 11.1 · `Bounds.TriangleGrid.recover` |
| [GridCount](../Theoretical/Bounds/TriangularGrid/GridCount.lean#L16) | Via III 11.1 · `Bounds.TriangleGrid.digits_card`<br>III 11.1 · `Bounds.TriangleGrid.trial_size` |
| [GridCoverage](../Theoretical/Bounds/TriangularGrid/GridCoverage.lean#L17) | III 11.1 · `Bounds.TriangleGrid.table_digits` |
| [IntegerAccepted](../Theoretical/Bounds/TriangularGrid/IntegerAccepted.lean#L18) | Via III 11.1 · `Bounds.TriangleGrid.accept_iff` `Bounds.TriangleGrid.accepted_clears` |
| [TraceScore](../Theoretical/Bounds/TriangularGrid/TraceScore.lean#L16) | III 11.1 · `Bounds.TriangleGrid.amount_eq` |
| [AffineCoordinates](../Theoretical/Bounds/UniversalCosts/AffineCoordinates.lean#L14) | III 2.1 · `Bounds.Worst.affine_chart` `Bounds.Worst.affine_distances` |
| [EmptyDegrees](../Theoretical/Bounds/UniversalCosts/EmptyDegrees.lean#L13) | Via III 2.1 · `Bounds.Worst.empty_edges`<br>III 2.1 · `Bounds.Worst.gram_nonempty` `Bounds.Worst.metric_nonempty` |
| [RawCost](../Theoretical/Bounds/UniversalCosts/RawCost.lean#L15) | III 2.1 · `Bounds.Worst.gram_column_bound` `Bounds.Worst.metric_affine_bound`<br>Via III 2.1 · `Bounds.Worst.gram_value_bound` `Bounds.Worst.metric_value_bound` |
| [BlockProjection](../Theoretical/Bounds/Volume/BlockProjection.lean#L21) | Via P513 · `Bounds.Flow.left_inverse_gram`<br>P502 · `Bounds.Flow.same_projection`<br>Via III 16.2 · `Bounds.Flow.onto_columns`<br>Via III 18.2 · `Bounds.Flow.gram_pos` |
| [GramDerivative](../Theoretical/Bounds/Volume/GramDerivative.lean#L20) | Via III 18.2 · `Bounds.Flow.inverse_gram_deriv`<br>Via III 17.2 · `Bounds.Flow.compress_deriv`<br>Via III 18.2 · `Bounds.Flow.column_gram_deriv` |
| [ImageIdentity](../Theoretical/Bounds/Volume/ImageIdentity.lean#L20) | Via III 16.2 · `Bounds.Flow.image_identity` `Bounds.Flow.corner_inverse`<br>Via III 18.2 · `Bounds.Flow.corner_trace` |
| [Jacobi](../Theoretical/Bounds/Volume/Jacobi.lean#L19) | Via III 18.2 · `Bounds.Flow.det_at_one` `Bounds.Flow.jacobi` |
| [JacobiCorner](../Theoretical/Bounds/Volume/JacobiCorner.lean#L20) | Via III 16.2 · `Bounds.Flow.corner_deriv` `Bounds.Flow.sum_deriv` |
| [LeakDerivative](../Theoretical/Bounds/Volume/LeakDerivative.lean#L18) | Via III 16.2 · `Bounds.Flow.leak_eq` `Bounds.Flow.leak_deriv` `Bounds.Flow.leak_bound` |
| [LogVolume](../Theoretical/Bounds/Volume/LogVolume.lean#L18) | Via III 18.2 · `Bounds.Flow.log_det_deriv`<br>Via III 16.2 · `Bounds.Flow.log_inv` |
| [MetricBounds](../Theoretical/Bounds/Volume/MetricBounds.lean#L18) | Via III 16.2 · `Bounds.Flow.paired_solution`<br>III 16.2 · `Bounds.Flow.moving_solution` |
| [MetricStep](../Theoretical/Bounds/Volume/MetricStep.lean#L19) | Via III 16.2 · `Bounds.Flow.directions_lip` `Bounds.Flow.mass_norm` `Bounds.Flow.mass_cont` |
| [ProductDerivative](../Theoretical/Bounds/Volume/ProductDerivative.lean#L19) | Via III 18.2 · `Bounds.Flow.entry_deriv` `Bounds.Flow.displaced` `Bounds.Flow.other_factor` `Bounds.Flow.perm_deriv` |
| [Reciprocal](../Theoretical/Bounds/Volume/Reciprocal.lean#L19) | Via III 16.2 · `Bounds.Flow.stationary_product` `Bounds.Flow.reciprocal`<br>Via III 18.2 · `Bounds.Flow.reciprocal_gram` |
| [RetainedRange](../Theoretical/Bounds/Volume/RetainedRange.lean#L18) | Via III 16.2 · `Bounds.Flow.leak_zero` `Bounds.Flow.retains` |
| [VolumeDerivative](../Theoretical/Bounds/Volume/VolumeDerivative.lean#L20) | P502 · `Bounds.Flow.metric_deriv`<br>Via P513 · `Bounds.Flow.metric_pos`<br>Via III 16.2 · `Bounds.Flow.ambient_trace`<br>Via III 18.2 · `Bounds.Flow.trace_mass`<br>Via III 16.2 · `Bounds.Flow.ambient_deriv` |
| [CompleteParameters](../Theoretical/Bounds/Weights/CompleteParameters.lean#L16) | III 8.1 · `Bounds.Weighted.whole_gram` `Bounds.Weighted.whole_parameters` `Bounds.Weighted.complete_copies` |
| [GramLower](../Theoretical/Bounds/Weights/GramLower.lean#L13) | Via P426 · `Bounds.entry_le` `Bounds.trace_le`<br>P407 · `Bounds.frame_projection`<br>P426 · `Bounds.frame_overlap` `Bounds.gram_error`<br>P425 · `Bounds.Poincare.matrix`<br>III 6.3 · `Bounds.ClusterTests.lower`<br>III 6.4 · `Bounds.ClusterTests.gram_lower`<br>Via III 7.2 · `Bounds.ClusterTests.overlap_lower`<br>Via III 6.4 · `Bounds.standardFrame_cross` |
| [MetricLinks](../Theoretical/Bounds/Weights/MetricLinks.lean#L14) | P424 · `Bounds.Sparse.port_count`<br>Via III 7.2 · `Bounds.Sparse.metric_count` `Bounds.Sparse.hard_size`<br>Via P431 · `Bounds.Sparse.hard_same`<br>III 7.2 · `Bounds.Sparse.metric_degree` |
| [Moment](../Theoretical/Bounds/Weights/Moment.lean#L13) | P425 · `Bounds.energy_three`<br>Via P436 · `Bounds.right_contract` `Bounds.left_contract` `Bounds.port_overlap`<br>P425 · `Bounds.trace_square_le`<br>Via III 6.3 · `Bounds.off_card` `Bounds.off_swap`<br>Via P425 · `Bounds.energy_sum`<br>P425 · `Bounds.moment_bound` |
| [Ports](../Theoretical/Bounds/Weights/Ports.lean#L13) | P426 · `Bounds.energy_diff`<br>P425 · `Bounds.representative`<br>Via III 6.3 · `Bounds.off_rows` `Bounds.port_bound` |
| [UniformChoice](../Theoretical/Bounds/Weights/UniformChoice.lean#L16) | Via III 12.3 · `Bounds.Loss.marginal` `Bounds.Loss.joint_marginal` |
| [Weighted](../Theoretical/Bounds/Weights/Weighted.lean#L14) | Via P436 · `Bounds.weight_scalar`<br>P436 · `Bounds.weight_pair` `Bounds.weighted_moment` |
| [WeightedPorts](../Theoretical/Bounds/Weights/WeightedPorts.lean#L14) | Via P436 · `Bounds.weight_trace`<br>Via III 8.1 · `Bounds.copy_count`<br>Via P436 · `Bounds.copy_sum`<br>P436 · `Bounds.row_representative` `Bounds.weighted_ports`<br>III 8.1 · `Bounds.weighted_certificate` |
| [IntegralRepeat](../Theoretical/Bounds/WindowPadding/IntegralRepeat.lean#L17) | Via P454 · `Bounds.WindowPadding.zero_clears` `Bounds.WindowPadding.clear_multiple` `Bounds.WindowPadding.clear_repeat` `Bounds.WindowPadding.clear_pair`<br>P454 · `Bounds.WindowPadding.clear_lcm`<br>III 10.3 · `Bounds.WindowPadding.pair_denominators` |
| [IntegralTail](../Theoretical/Bounds/WindowPadding/IntegralTail.lean#L16) | III 10.3 · `Bounds.WindowPadding.exact_block`<br>P454 · `Bounds.WindowPadding.zero_padded` |
| [PolynomialError](../Theoretical/Bounds/WordControl/PolynomialError.lean#L14) | Via III 11.1 · `Bounds.Words.trace_norm`<br>III 11.1 · `Bounds.Words.polynomial_error` |
| [WordError](../Theoretical/Bounds/WordControl/WordError.lean#L14) | Via III 11.1 · `Bounds.Words.letter_eq` `Bounds.Words.word_norm`<br>III 11.1 · `Bounds.Words.word_error` |
| [ClusterSize](../Theoretical/Bounds/WorstCase/ClusterSize.lean#L13) | P429 · `Bounds.Worst.cluster_size`<br>Via P431 · `Bounds.Worst.scale_le`<br>P431 · `Bounds.Worst.scale_obstruction` |
| [Enlargement](../Theoretical/Bounds/WorstCase/Enlargement.lean#L16) | P430 · `Bounds.Worst.gram_enlargement` `Bounds.Worst.metric_enlargement` |
| [FreshPoints](../Theoretical/Bounds/WorstCase/FreshPoints.lean#L14) | Via P430 · `Bounds.Worst.fresh_point`<br>P430 · `Bounds.Worst.fresh_table` |
| [Isolates](../Theoretical/Bounds/WorstCase/Isolates.lean#L13) | Via III 21.2 · `Bounds.Worst.active_test`<br>P430 · `Bounds.Worst.add_isolates` |
| [LargestCluster](../Theoretical/Bounds/WorstCase/LargestCluster.lean#L13) | III 2.1 · `Bounds.Worst.largest_cluster` `Bounds.Worst.min_scale` |
| [ShortTable](../Theoretical/Bounds/WorstCase/ShortTable.lean#L13) | P431 · `Bounds.Worst.two_points` |
| [TestCost](../Theoretical/Bounds/WorstCase/TestCost.lean#L14) | P403 · `Bounds.Worst.gram_attained` `Bounds.Worst.metric_attained`<br>Via III 7.2 · `Bounds.Worst.GramFits.cost`<br>Via III 2.1 · `Bounds.Worst.MetricFits.cost`<br>P403 · `Bounds.Worst.edge_list` |

</details>

## Reproduction

Run the commands in the [project directory](../README.md#lean-proof). The [Lake configuration](../lakefile.toml) pins Mathlib to `c55e6e786f49471c72fbddbec5415808896aec1e` for Lean `v4.35.0-rc3`. Lake writes a local manifest on the first update.

```sh
lake --keep-toolchain update
lake exe cache get
lake --wfail build
lake build Challenge
lake env lean --run Audit/CompareStatements.lean
```

The default targets build [Statement](../Statement.lean), [Paper](../Paper.lean), [Theoretical](../Theoretical.lean), [BoundaryDomains](../BoundaryDomains.lean), [Solution](../Solution.lean) and the audit modules. [CheckLayers](CheckLayers.lean) follows the import graph from each public entry point to every theorem in its volume. [TheoreticalSource](TheoreticalSource.lean) checks which hypotheses and quantities occur in selected statements.

Only the separate [Challenge](../Challenge.lean) target uses `sorry`, once per exercise. [CompareStatements](CompareStatements.lean) imports the exercise and solution into separate environments. It checks the theorem types, the auxiliary constants they use and selected dependencies of the proofs. [PrintAxioms](PrintAxioms.lean) checks the theorem roots for trivial conclusions and restricts the axiom list to `propext`, `Quot.sound` and `Classical.choice`.

Install nanoda once, then replay the theorem roots with their dependencies.

```sh
cargo install --locked --git https://github.com/ammkrn/nanoda_lib --rev 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929 --bin nanoda_bin --root .lake/nanoda
lake env lean --run Audit/CheckNanoda.lean all
```

The [runner](CheckNanoda.lean) uses the same three axioms. Pass `paper` or `theoretical` in place of `all` to replay just one group.

### Per-volume imports

Each example is a complete Lean file. In a [client project](../README.md#use-the-library), put one example in `Example.lean` and run `lake --wfail lean Example.lean`. The import at the top determines which part of the library Lake builds.

<details>
<summary>Volume I · One signed system for all coefficient fields</summary>

The [unit-gap construction](../Paper/Foundations/FiberWindow/SignedGap.lean) gives the same output function in every field. The proof below keeps that function fixed while the field varies.

```lean
import BoundaryDomains.Foundations

open BoundaryDomains BoundaryDomains.Flips

example : ∃ (n : ℕ) (g : Word (Slot n) → Bool), Acyclic (rules n) ∧
    ∀ F, approximateAlt F (rules n) g = projectedAlt F (rules n) g + 2 := by
  classical
  obtain ⟨p,H,_,_,_,_,ha,_,_,he⟩ := signed_gap
  let G := graphJoin H (⊥ : SimpleGraph (Fin (Compiler.globalQuota p-1)))
  refine ⟨_,output (labelGraph G),ha,fun F => ?_⟩
  obtain ⟨_,hp,hq⟩ := he F
  rw [hp,hq,sub_add_cancel]
```

</details>

<details>
<summary>Volume II · Shortening at a fixed order</summary>

[Shortening](../Theoretical/Inverse/Shortening/ShortPrice.lean) preserves the strict price at each order. Lean supplies `Short.IndexOrder` for a finite index type. On `Fin n` it uses the order from zero to `n - 1`.

```lean
import BoundaryDomains.Inverse

open BoundaryDomains

example {V J : Type} [Fintype J] (L : J → Program.Expr V) (d : ℕ) :
    Program.price .complex (Short.shorten L) d 0 = Program.price .complex L d 0 :=
  Short.strict_price L d
```

</details>

<details>
<summary>Volume III · A variance bound from expansion</summary>

The [scalar estimate](../Theoretical/Bounds/Expansion/Expansion.lean) gives the constant $2D/h^2$. For $h=1/10$ and $D=20$ this is 4000.

```lean
import BoundaryDomains.Bounds

open BoundaryDomains.Bounds

example (S : Finset (Fin 5)) (T : Finset (Fin 5 × Fin 5))
    (h : Expansion S T (1/10) 20) : Poincare S T 4000 := by
  convert h.poincare using 1
  norm_num
```

</details>

### Client module names

Lake resolves imports by module name across the whole workspace. A client that also declares `Statement` as a module root can claim `Statement.Foundations` from this library. Use a project-specific name for each client module. For example, `Reader.Paper` and `Reader.Statement` both fit under a single `Reader` library.

A client with separate Lake targets can keep the directory and target names used in this repository. Set `roots` explicitly for each layer. Here the target `Paper` builds `Paper/ReaderPaper.lean`, and the client imports it with `import ReaderPaper`.

```toml
[[lean_lib]]
name = "Paper"
srcDir = "Paper"
roots = ["ReaderPaper"]
leanOptions = { autoImplicit = false }
```

| Client target | Source file | Module root |
| --- | --- | --- |
| Statement | `Statement/ReaderStatement.lean` | `ReaderStatement` |
| Theoretical | `Theoretical/ReaderTheoretical.lean` | `ReaderTheoretical` |
| Paper | `Paper/ReaderPaper.lean` | `ReaderPaper` |
| Solution | `ReaderSolution.lean` | `ReaderSolution` |
| Audit | `Audit/ReaderAudit.lean` | `ReaderAudit` |

Use the source directory in each row as `srcDir`. Omit it for the top-level solution file. Keep the public library imports unchanged, for example `import BoundaryDomains.Bounds`.
