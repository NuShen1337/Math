import Paper
import Theoretical

/-! Kernel-checked proofs of the statements in Challenge.lean. -/

open scoped BigOperators Polynomial

namespace NPOracle

theorem errorPropagation {n : Nat} {G : SignedDAG n} {F : System n}
    (hF : Respects G F) {a b : Transcript n} (ha : Runs F a) (hb : Certified F b)
    (j : Fin n) (haj : a j = false) (hbj : b j = true) :
    ∃ i, a i = true ∧ b i = false ∧ Derived G i j := error_propagation hF ha hb j haj hbj

theorem scoreMargin {n : Nat} {G : SignedDAG n} {w : Fin n → Nat}
    (hw : WeightEquation G w) {F : System n} (hF : Respects G F)
    {a b : Transcript n} (ha : Runs F a) (hb : Certified F b) :
    score w b + total (fun i => indicator (Omitted a b i) 1) ≤ score w a := score_margin hw hF ha hb

theorem exactHeight {n : Nat} (G : SignedDAG n) :
    ∃ w : Fin n → Nat, WeightEquation G w ∧
      (∀ v, WeightEquation G v → v = w) ∧
      DropChain G (total w) (fun _ => true) (fun _ => false) ∧
      (∀ k a b, DropChain G k a b → k ≤ total w) ∧
      UniversalScore G (fun x => (score w x : Int)) ∧
      (∀ s, UniversalScore G s → ∀ lo hi : Int, (∀ x, lo ≤ s x ∧ s x ≤ hi) →
        (total w : Int) ≤ hi - lo) := ⟨pathWeight G, pathWeight_equation G,
    fun _ hv => weight_unique hv (pathWeight_equation G),
    height_exact (pathWeight_equation G)⟩

theorem leastEnabling {n : Nat} (G : SignedDAG n) (x : Transcript n) :
    Respects G (Enable G x) ∧ Runs (Enable G x) x ∧
    ∀ F, Respects G F → (Below (Enable G x) F ↔ Certified F x) := ⟨enable_respects x, enable_runs x, fun _ hf => enable_le_iff hf⟩

theorem compatibleChains {n m : Nat} (G : SignedDAG n) (H : System n) (hH : Respects G H)
    (v : Fin m → Transcript n) :
    (∃ F : Fin m → System n,
      SystemChain F ∧ ∀ a, Respects G (F a) ∧ Below (F a) H ∧ Runs (F a) (v a)) ↔
    TranscriptChain G v ∧ ∀ a, Certified H (v a) := chain_iff G H hH

theorem rankThreshold {n : Nat} (G : SignedDAG n) (g : Transcript n → Bool) (H : System n)
    (hH : Respects G H) (k : Nat) :
    RankAtLeast G g H k ↔
      ∃ v : Fin (k + 1) → Transcript n, v 0 = zeroTranscript n ∧ Alternates g v ∧
        TranscriptChain G v ∧ ∀ a, Certified H (v a) := rank_certificate G g H hH k

theorem rankParity {n : Nat} (G : SignedDAG n) (g : Transcript n → Bool) (H : System n)
    (hH : Respects G H) :
    ∃ k, IsRank G g H k ∧ k < 2 ^ n ∧
      g (run H) = Bool.xor (g (zeroTranscript n)) (k % 2 == 1) := by
  obtain ⟨k, hk⟩ := rank_exists G g H hH
  exact ⟨k, hk, rank_bound hH hk.1, rank_output hH hk⟩

theorem activationNormalForm {n : Nat} (G : SignedDAG n) (F H : System n)
    (hF : Respects G F) (hH : Respects G H) (hle : Below F H) :
    ∃ C, Respects G C ∧ Below C H ∧ ActivationChain G F C ∧ run C = run H := activation_normal_form G F H hF hH hle

theorem certificateCompletion {n : Nat} (G : SignedDAG n) (F : System n) :
    (RelativeValid G F ↔ ∃ H, Respects G H ∧ AgreesOnCertified F H) ∧
    (RelativeValid G F ↔ ∃ H, Respects G H ∧ SameCertificates F H) ∧
    (RelativeValid G F → Respects G (Completion G F) ∧ AgreesOnCertified F (Completion G F) ∧
      ∀ H, Respects G H → AgreesOnCertified F H → Below (Completion G F) H) := ⟨(completion_iff G F).1, (completion_iff G F).2, fun h =>
    ⟨completion_respects, completion_agrees h, fun _ hh ha => completion_minimal hh ha⟩⟩

theorem certificateConflicts {n : Nat} (G : SignedDAG n) (F : System n) :
    RelativeValid G F ↔ HitsCertificateConflicts G F := certificate_conflicts_iff

theorem orderedRoundCapacity (r m l : Nat) : ExactIntervalSearch r m l ↔ BatchCapacity r m l := exact_round_capacity r m l

theorem orderedRandomizedUpperBounds {a draws : Nat} (words : Fin draws → Fin (a + 1) → Bool)
    (K correct : Nat) (hK : ∀ d, wordChanges (words d) ≤ K)
    (hc : ∀ i, correct ≤ positionCorrect words i) :
    a * (2 * correct) ≤ (a + K) * draws ∧
    (a + 1) * correct ≤ draws * (a + 1 - (a - K + 1) / 2) := ⟨randomized_edge_bound words K correct hK hc,
    randomized_position_bound words K correct hK hc⟩

theorem flipBlockNumber {n k : Nat} {G : SignedDAG n} {g : Transcript n → Bool} {H : System n}
    (hH : Respects G H) (hr : IsRank G g H k) :
    ∃ s, IsIndependenceNumber G g H s ∧
      k = 2 * s + (if g (zeroTranscript n) = g (run H) then 0 else 1) := block_number_exact hH hr

theorem reverseGameCount {v slots k : Nat} {C : ConflictGraph v} (hs : ∀ a b, C a b = C b a)
    (hk : IsGraphIndependenceNumber C k) :
    (∃ p q : Strategy slots v, acceptCount C p q = slots * (slots - 1) + min slots k) ∧
    ∀ p q : Strategy slots v, acceptCount C p q ≤ slots * (slots - 1) + min slots k := exact_reverse_game hs hk

theorem hiddenWitnessEnvelope {S : Type} (le : S → S → Prop) (Q : S → Prop)
    (hrefl : ∀ x, le x x) (htrans : ∀ {x y z}, le x y → le y z → le x z) :
    (∀ x, SuccessorEnvelope le Q x → Q x) ∧
    (∀ x y, le x y → SuccessorEnvelope le Q x → SuccessorEnvelope le Q y) :=
  ⟨fun _ h => envelope_minorant hrefl h, fun _ _ h => envelope_monotone (le := le) htrans h⟩

theorem conditionalWitnessMismatch {labels marks samples : Nat} {S : Type}
    {le : S → S → Prop} {active : S → Fin labels → Prop}
    {branches : List (Address labels marks × Bool) → Prop}
    (hm : ∀ {F H}, le F H → ∀ e, active F e → active H e) {F : S}
    {br : List (Address labels marks × Bool)} (ensemble : Fin samples → Witnesses labels marks)
    (cap : Nat) (hbr : branches br)
    (haccept : ∀ j, AcceptsBranch (Marked (active F) (ensemble j)) br)
    (hcap : ∀ a ∈ br, total
      (fun j => indicator (NewlyMarked (active F) (ensemble j) a.1) 1) ≤ cap) :
    total (fun j => indicator (¬ SuccessorEnvelope le
      (fun H => BranchQuery branches (Marked (active H) (ensemble j))) F) 1) ≤ br.length * cap := mismatch_count_bound (le := le) (active := active) hm ensemble cap hbr haccept hcap

theorem canonicalLexMaximum {n : Nat} {F : System n} {a b : Transcript n}
    (ha : Runs F a) (hb : Certified F b) (hne : b ≠ a) :
    binaryValue b < binaryValue a := certified_binary_lt ha hb hne

theorem thresholdMixDecoding {thresholds tapes noise : Nat} (v : Fin thresholds)
    (counts : Fin thresholds → Nat)
    (perfect : ∀ k, k ≤ v → counts k = tapes)
    (sound : ∀ k, v < k → counts k ≤ noise) (hnoise : thresholds * noise < tapes) :
    total counts / tapes - 1 = v.val := public_threshold_decode_of_uniform_bound v counts perfect sound hnoise

theorem semanticSigns {n : Nat} (G : SignedDAG n) (F : System n) :
    ContainsSemanticSigns G F ↔ Respects G F := semantic_signs_iff G F

theorem outputSeparation {T : Type} {n : Nat} (cert : T → Prop) (value : T → Int)
    (output : T → Transcript n) (y : Transcript n) (badBound cut : Int)
    (hbad : ∀ tau, cert tau → output tau ≠ y → value tau ≤ badBound)
    (hcut : badBound < cut) (hfeasible : ∃ tau, cert tau ∧ cut ≤ value tau) :
    UniqueOutputAt cert value output y cut ∧
    ∀ i b, (∃ tau, cert tau ∧ cut ≤ value tau ∧ output tau i = b) ↔ y i = b := by
  have h := threshold_separates cert value output y badBound cut hbad hcut hfeasible
  exact ⟨h, threshold_bit h⟩

theorem negativeGraphOrder {n : Nat} (x y : Transcript n) :
    Compatible (CompleteNegative n) x y ↔ binaryValue x ≤ binaryValue y := complete_negative_compatible x y

theorem orderedRandomizedMinimax (a K : Nat) (ha : 0 < a) (hK : K ≤ a) :
    if (a - K) % 2 = 0 then ExactWordSuccess a K a (a - (a - K) / 2)
    else ExactWordSuccess a K (a + 1) (a + 1 - (a - K + 1) / 2) := exact_randomized_words a K ha hK

theorem orderedRandomizedZero (K : Nat) : ExactWordSuccess 0 K 1 1 := exact_randomized_zero K

theorem phaseCountingLowerBound {a words : Nat} (s : Fin words → Fin (a + 1) → Bool)
    (w : Fin words → Nat) (m : Nat) (hn : 0 < total w)
    (hword : ∀ u, wordChanges (s u) ≤ m)
    (half : ∀ i, 2 * phaseChangeMass s w i = total w) : (a + 1) / 2 ≤ m := exact_phase_count_lower s w m hn hword half

theorem derivedPathCount {n : Nat} (G : SignedDAG n) (w : Fin n → Nat)
    (hw : WeightEquation G w) (i : Fin n) : w i = (derivedPaths G i).length :=
  weights_eq_path_count G w hw i

theorem normalizedScoreMargin {n : Nat} (G : SignedDAG n) (w : Fin n → Nat)
    (hw : WeightEquation G w) (hn : 0 < n) :
    (∃ s : Transcript n → ℝ, (∀ a, 0 ≤ s a ∧ s a ≤ 1) ∧
      ∀ a b, Drop G a b → 1 / (total w : ℝ) ≤ s a - s b) ∧
    ∀ s : Transcript n → ℝ, (∀ a, 0 ≤ s a ∧ s a ≤ 1) →
      ∃ a b, Drop G a b ∧ s a - s b ≤ 1 / (total w : ℝ) :=
  normalized_margin_exact G w hw hn

theorem completeNegativeRank (n : Nat) (g : Transcript n → Bool) :
    IsRank (CompleteNegative n) g (topSystem n)
      (prefixChanges (fun k => g (binaryTranscript n k)) (2 ^ n - 1)) :=
  complete_negative_change_count n g

theorem countingGadgetRank (n : Nat) (g : Transcript n → Bool) :
    IsRank (CompleteNegative (n + 2)) (countGadget g) (topSystem (n + 2))
      (2 * acceptingAssignments g) :=
  counting_gadget_rank n g

theorem balancedRoundCapacity (r m l : Nat) :
    BatchCapacity r m l ↔ l ≤ balancedCapacity r m :=
  balanced_capacity_exact r m l

theorem exactMonotoneRounds {n : Nat} {G : SignedDAG n} {g : Transcript n → Bool}
    {a : Nat} (hA : IsRank G g (topSystem n) a) (r m : Nat) :
    (∃ p : MonotoneBatchPlan (CompatibleSystem G) (fun x y => Below x.table y.table) r m,
      ∀ s, p.eval s = g (run s.table)) ↔ a + 1 ≤ balancedCapacity r m :=
  exact_monotone_budget hA r m

theorem randomizedMonotoneRounds {n a : Nat} {G : SignedDAG n} {g : Transcript n → Bool}
    (hA : IsRank G g (topSystem n) a) (r m : Nat) :
    let K := min a (balancedCapacity r m - 1)
    if a = 0 then ExactMonotoneSuccess G g r m 1 1
    else if (a - K) % 2 = 0 then ExactMonotoneSuccess G g r m a (a - (a - K) / 2)
    else ExactMonotoneSuccess G g r m (a + 1) (a + 1 - (a - K + 1) / 2) :=
  exact_randomized_monotone hA r m

theorem rankLevels {n : Nat} {G : SignedDAG n} {g : Transcript n → Bool} {H : System n} {k : Nat} (hk : IsRank G g H k) :
    ∃ F : Fin (k + 1) → System n, SystemChain F ∧
      ∀ j, Respects G (F j) ∧ Below (F j) H ∧ IsRank G g (F j) j.val :=
  rank_levels hk

theorem reverseGameRepair {v slots : Nat} {C : ConflictGraph v} {k : Nat} (hs : ∀ a b, C a b = C b a)
    (hk : IsGraphIndependenceNumber C k) (p q : Strategy slots v) :
    let deficit := slots * (slots - 1) + min slots k - acceptCount C p q
    offDiagonalRejections C p q ≤ 2 * deficit ∧
      ∃ s : Strategy slots v, IndependentStrategy C s ∧ min slots k - deficit ≤ activeCount s :=
  reverse_game_repair hs hk p q

theorem conditionalObservedMismatch {labels marks : Nat}
    {S : Type} {le : S → S → Prop} {active : S → Fin labels → Prop}
    (hm : ∀ {F H}, le F H → ∀ i, active F i → active H i)
    (F : S) (z₀ : Witnesses labels marks)
    (branches : List (Address labels marks × Bool) → Prop)
    (br : List (Address labels marks × Bool)) (hbr : branches br)
    (ha : AcceptsBranch (Marked (active F) z₀) br) :
    marks * Nat.card {z : ObservedWitnesses (active F) z₀ //
        ¬ SuccessorEnvelope le (fun H => BranchQuery branches (Marked (active H) z.val)) F}
      ≤ br.length * Nat.card (ObservedWitnesses (active F) z₀) :=
  hidden_witness_conditional_mismatch (le := le) (active := active) hm F z₀ branches br hbr ha

theorem classicalObservedCoupling {labels marks : Nat} {S Outcome : Type}
    {le : S → S → Prop} (hrefl : ∀ F, le F F)
    {active : S → Fin labels → Prop}
    (hm : ∀ {F H}, le F H → ∀ i, active F i → active H i)
    (F : S) (z₀ : Witnesses labels marks)
    (tree : OracleDecision (WitnessQuestion labels marks) Outcome) :
    let original := fun q : WitnessQuestion labels marks => q.answer (active F) z₀
    marks * eventCount (ObservedWitnesses (active F) z₀)
      (fun z => tree.eval original ≠ tree.eval (fun q => q.monotoneAnswer le active F z.val)) ≤
      ((tree.trace original).map WitnessQuestion.cost).sum *
        Fintype.card (ObservedWitnesses (active F) z₀) :=
  classical_hidden_witness_coupling hrefl hm F z₀ tree

theorem coherentConditionalBatch {Addr Work : Type} {k : Nat} {Ω : Type} [Fintype Ω] [Fintype (BatchBasis Addr Work k)]
    (prior : Ω → ℝ) (hp : ∀ z, 0 ≤ prior z) (hprior : ∑ z, prior z = 1)
    (f : Addr → Bool) (g : Ω → Addr → Bool) (x : EuclideanSpace ℂ (BatchBasis Addr Work k))
    (hx : ‖x‖ = 1) (ε : ℝ)
    (hcollision : ∀ a, ∑ z, prior z * (if f a ≠ g z a then 1 else 0) ≤ ε) :
    ∑ z, prior z * dist (basisPermutation (batchPermutation f) x)
        (basisPermutation (batchPermutation (g z)) x) ≤ 2 * Real.sqrt (k * ε) :=
  coherent_batch_bound prior hp hprior f g x hx ε hcollision

open TwoProverGame in
theorem optimalCompatibleRecords {Q₁ Q₂ A₁ A₂ : Type} {N k : Nat} [Nonempty A₁] [Nonempty A₂]
    (game : TwoProverGame (Fin N) Q₁ Q₂ A₁ A₂) (h : game.OptimalCount k) :
    game.CompatibleRecords k ∧ ∀ l, game.CompatibleRecords l → l ≤ k :=
  TwoProverGame.optimal_records game h

open TwoProverGame in
theorem publicMixValue {Tape Q₁ Q₂ A₁ A₂ : Type} {I : Type} [Fintype Tape] [Fintype I]
    (games : I → TwoProverGame Tape Q₁ Q₂ A₁ A₂)
    (values : I → Nat) (h : ∀ i, (games i).OptimalCount (values i)) :
    (publicMix games).OptimalCount (∑ i, values i) :=
  TwoProverGame.public_mix_count games values h

open TwoProverGame in
theorem dualRailCompatibility {a : Nat} (x y : Transcript a) :
    (∀ j, dualRail x j = true → dualRail y j = true) ↔ x = y :=
  TwoProverGame.dualRail_no_drop_iff x y

theorem activationValueRecurrence {n : Nat} (G : SignedDAG n)
    (g : Transcript n → Bool) :
    ∃ V : System n → Nat,
      (∀ F, IsActivationValue G g F (topSystem n) (V F) ∧
        V F = (activationOptions G g V F).max?.getD 0) ∧
      (∀ k, IsRank G g (topSystem n) k → V (bottomSystem n) = k) :=
  ⟨activationValue G g, fun F => ⟨activationValue_spec F, activationValue_rec F⟩,
    fun _ h => activationValue_bottom h⟩

theorem coherentWitnessSchedule {B : Type} [Fintype B] {labels marks : Nat} {S : Type} (schedule : WitnessSchedule B labels marks)
    {le : S → S → Prop} (hrefl : ∀ F, le F F) {active : S → Fin labels → Prop}
    (hm : ∀ {F H}, le F H → ∀ i, active F i → active H i) (F : S) (hmarks : 0 < marks)
    (stages : Nat) (event : B → Prop) :
    let prior := uniformPrior (Witnesses labels marks)
    let x := runPrefix (schedule.original (active F)) (fun _ => schedule.initial) stages
    let y := runPrefix (schedule.simulate le active F) (fun _ => schedule.initial) stages
    |(∑ z, prior z * eventProbability event (x z)) - (∑ z, prior z * eventProbability event (y z))| ≤
      min 1 (∑ i ∈ Finset.range stages,
        2 * Real.sqrt ((schedule.batch i).width * ((schedule.batch i).budget : ℝ) / marks)) :=
  WitnessSchedule.event_error (le := le) (active := active) schedule hrefl hm F hmarks stages event

theorem coherentScheduleBudget {B : Type} [Fintype B] {labels marks : Nat} (schedule : WitnessSchedule B labels marks)
    (np direct : Finset Nat) (hne : Disjoint np direct) (tests : Nat)
    (hnp : ∀ i ∈ np, (schedule.batch i).budget ≤ tests)
    (hwidth : ∀ i ∈ direct, (schedule.batch i).width ≤ 1)
    (hdirect : ∀ i ∈ direct, (schedule.batch i).budget ≤ 1) :
    (∑ i ∈ np ∪ direct,
        2 * Real.sqrt ((schedule.batch i).width * ((schedule.batch i).budget : ℝ) / marks)) ≤
      2 * Real.sqrt ((np.card : ℝ) * (∑ i ∈ np, ((schedule.batch i).width : ℝ)) * tests / marks) +
        2 * direct.card * Real.sqrt (1 / (marks : ℝ)) :=
  WitnessSchedule.schedule_error_budget schedule np direct hne tests hnp hwidth hdirect

theorem classicalWitnessSimulation {labels marks : Nat} {S Outcome : Type} {le : S → S → Prop} {active : S → Fin labels → Prop} {Tape : Type} [Fintype Tape]
    (prior : Tape → ℝ) (prior_nonneg : ∀ t, 0 ≤ prior t) (prior_total : ∑ t, prior t = 1)
    (hrefl : ∀ F, le F F) (hm : ∀ {F H}, le F H → ∀ i, active F i → active H i)
    (F : S) (hmarks : 0 < marks) (tree : Tape → OracleDecision (WitnessQuestion labels marks) Outcome)
    (event : Outcome → Prop) (budget : Nat)
    (hbudget : ∀ t z,
      (((tree t).trace (fun q => q.answer (active F) z)).map WitnessQuestion.cost).sum ≤ budget) :
    let Ω := Witnesses labels marks
    let actual t (z : Ω) := (tree t).eval (fun q => q.answer (active F) z)
    let simulate t (z : Ω) := (tree t).eval (fun q => q.monotoneAnswer le active F z)
    let measure (run : Tape → Ω → Outcome) :=
      ∑ t, prior t * ∑ z, uniformPrior Ω z *
        (@ite ℝ (event (run t z)) (Classical.propDecidable _) 1 0)
    |measure actual - measure simulate| ≤ min 1 ((budget : ℝ) / marks) :=
  randomized_classical_witness_event (le := le) (active := active) prior prior_nonneg prior_total hrefl hm F hmarks tree event budget hbudget

open GameDAG in
theorem twoProverGameRank {r q₁ q₂ a₁ a₂ : Nat} (game : GameDAG.Game r q₁ q₂ a₁ a₂) {k : Nat} (h : game.OptimalCount k) :
    IsRank (graph r q₁ q₂ a₁ a₂) (output game) (topSystem _) (2 * k) :=
  GameDAG.game_rank_exact game h

open GameDAG in
theorem twoProverGraphSize (r q₁ q₂ a₁ a₂ : Nat) :
    queryCount r q₁ q₂ a₁ a₂ = r + 2 + q₁ + q₂ + 2 * (a₁ + a₂) :=
  GameDAG.query_count r q₁ q₂ a₁ a₂

theorem activationLocalCapacity {n : Nat} {G : SignedDAG n} {g : Transcript n → Bool} {a : Nat} (hr : IsRank G g (topSystem n) a) :
    a ≤ ∑ i : Fin n, 2 ^ Fintype.card (Parent G i) :=
  activation_rank_capacity hr

open CompressionGap in
theorem certificateCompressionGap (d : Nat) :
    SameCertificates (uncompressed (d + 1)) (reduced (d + 1)) ∧
      IsRank (fullGraph (d + 1)) (lastBit d) (uncompressed (d + 1)) (2 ^ (d + 1) - 1) ∧
      IsRank (emptyGraph (d + 1)) (lastBit d) (reduced (d + 1)) 1 :=
  CompressionGap.compression_rank_gap d

open CompressionGap in
theorem controlGraphCompletion (d : Nat) :
    Completion (emptyGraph d) (uncompressed d) = reduced d :=
  CompressionGap.compression_is_completion d

open CompressionGap in
theorem controlGraphNecessarySigns {d : Nat} (G : SignedDAG (d + 1))
    (hG : ContainsSemanticSigns G (uncompressed d)) :
    ∀ i j, (fullGraph d).neg i j → G.neg i j :=
  CompressionGap.full_graph_le_semantic G hG

open OrderedWitness in
theorem orderedWitnessRealization {a marks : Nat} (q : MonotoneTest (Fin (a + 1)) (· ≤ ·)) :
    ∃ query : WitnessQuestion a marks, query.cost ≤ 1 ∧
      ∀ k (z : Witnesses a marks), query.answer (active k) z = q.answer k :=
  OrderedWitness.monotone_query_realization q

theorem realRandomizedMonotoneUpper {n a r m : Nat} {G : SignedDAG n} {g : Transcript n → Bool}
    {T : Type} [Fintype T] (hA : IsRank G g (topSystem n) a)
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (hn : ∑ t, p t = 1)
    (plans : T → SystemBatchPlan G r m)
    (v : ℝ) (hv : ∀ s, v ≤ ∑ t, p t * ((indicator ((plans t).eval s = g (run s.table)) 1 : Nat) : ℝ)) :
    let K := min a (balancedCapacity r m - 1)
    v ≤ (if a = 0 then 1
      else if (a - K) % 2 = 0 then ((a - (a - K) / 2 : Nat) : ℝ) / a
      else ((a + 1 - (a - K + 1) / 2 : Nat) : ℝ) / (a + 1)) :=
  exact_real_monotone_upper hA p hp hn plans v hv

theorem realUniformMonotoneAttainment {n r m draws wins : Nat} {G : SignedDAG n}
    {g : Transcript n → Bool} (h : ExactMonotoneSuccess G g r m draws wins) :
    ∃ plans : Fin draws → SystemBatchPlan G r m, ∀ s,
      (∑ t, uniformPrior (Fin draws) t *
        ((indicator ((plans t).eval s = g (run s.table)) 1 : Nat) : ℝ)) = (wins : ℝ) / draws :=
  uniform_monotone_attainment h

theorem exactOrderedPhaseLower {a : Nat} {B : Type} [Fintype B] (cuts : B → List (ThresholdPhase a)) (m : Nat)
    (hwidth : ∀ b, (cuts b).length ≤ m) (x : EuclideanSpace ℂ B) (hx : ‖x‖ = 1)
    (post : EuclideanSpace ℂ B → EuclideanSpace ℂ B) (hi : Isometry post) (hz : post 0 = 0)
    (event : B → Prop)
    (hc : ∀ i, eventProbability event (post (phaseState (fun b => batchPhaseWord (cuts b) i) x)) =
      if parityLabel i then 1 else 0) :
    (a + 1) / 2 ≤ m :=
  exact_ordered_phase_queries cuts m hwidth x hx post hi hz event hc

theorem boundedOrderedPhaseLower {a : Nat} {B : Type} [Fintype B]
    (cuts : B → List (ThresholdPhase a)) (m : Nat) (hwidth : ∀ b, (cuts b).length ≤ m)
    (x : EuclideanSpace ℂ B) (hx : ‖x‖ = 1) (post : EuclideanSpace ℂ B → EuclideanSpace ℂ B)
    (hi : Isometry post) (hz : post 0 = 0) (event : B → Prop) (ε : ℝ) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hc : ∀ i, let q := eventProbability event (post (phaseState (fun b => batchPhaseWord (cuts b) i) x))
      if parityLabel i then 1 - ε ≤ q else q ≤ ε) :
    ((2 * ((a + 1) / 2) : Nat) : ℝ) * (1 - 2 * Real.sqrt (ε * (1 - ε))) / 2 ≤ m :=
  bounded_error_ordered_phase_queries cuts m hwidth x hx post hi hz event ε hε hhalf hc

theorem orderedPhaseSuccessUpper {a : Nat} {B : Type} [Fintype B] (ha : 0 < a)
    (cuts : B → List (ThresholdPhase a)) (m : Nat) (hwidth : ∀ b, (cuts b).length ≤ m)
    (x : EuclideanSpace ℂ B) (hx : ‖x‖ = 1) (post : EuclideanSpace ℂ B → EuclideanSpace ℂ B)
    (hi : Isometry post) (hz : post 0 = 0) (event : B → Prop) (p : ℝ) (hp : 1 / 2 ≤ p) (hp₁ : p ≤ 1)
    (hc : ∀ i, let q := eventProbability event (post (phaseState (fun b => batchPhaseWord (cuts b) i) x))
      if parityLabel i then p ≤ q else q ≤ 1 - p) :
    let L : ℝ := ((2 * ((a + 1) / 2) : Nat) : ℝ)
    (m : ℝ) ≤ L / 2 → p ≤ 1 / 2 + Real.sqrt ((m / L) * (1 - m / L)) :=
  ordered_phase_success_upper ha cuts m hwidth x hx post hi hz event p hp hp₁ hc

open OrderedAdversary in
theorem orderedPhaseEvenExtension {a : Nat} {B : Type} [Fintype B] {width : Nat → Nat}
    (P : PhasePlan B a width) :
    ∃ Q : PhasePlan B (a + 1) width,
      (∀ t i, Q.state t i.castSucc = P.state t i) ∧
      (∀ t, Q.state t (Fin.last (a + 1)) =
        if (∑ j ∈ Finset.range t, width j) % 2 = 1 then -(P.state t 0) else P.state t 0) :=
  phase_plan_even_extension P

open OrderedAdversary in
theorem orderedPhaseEvenSuccess {a : Nat} {B : Type} [Fintype B] {width : Nat → Nat}
    (hodd : a % 2 = 1) (rounds : Nat) (out : B → Bool) (p : ℝ) :
    (∃ P : PhasePlan B a width, ∀ i,
      p ≤ eventProbability (fun b => out b = parityLabel i) (P.state rounds i)) ↔
    (∃ Q : PhasePlan B (a + 1) width, ∀ i,
      p ≤ eventProbability (fun b => out b = parityLabel i) (Q.state rounds i)) :=
  phase_plan_even_success_iff hodd rounds out p

open QuantumQuery in
theorem bitBatchResponseConjugacy {Q B : Type} {m : Nat} [Fintype B] (batch : Batch Q B m) :
    ∃ U : EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B,
      ∀ (answer : Q → Bool) (x : EuclideanSpace ℂ B),
        U (batch.bitState answer x) = phaseState (batch.responsePhase answer) (U x) :=
  batch.response_conjugacy

open QuantumQuery OrderedAdversary in
theorem orderedBitPlanPhaseForm {a : Nat} {B : Type} [Fintype B] {width : Nat → Nat}
    (P : Plan (Fin (a + 2)) B width) (rounds : Nat)
    (post : Nat → (EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B))
    (hpost : ∀ t < rounds, ∀ x, post t x = P.post t x) :
    ∃ Q : PhasePlan B a width, ∀ i, Q.state rounds i = P.state rounds (thresholdAnswer i) :=
  ordered_bit_plan_phase_form P rounds post hpost

open PhaseGram in
theorem orderedBitBatchGram {a m : Nat} (G : Fin (a + 1) → Fin (a + 1) → ℂ) :
    BitBatchGram m G ↔
      ∃ weight : LegalWord a m → ℝ,
        (∀ w, 0 ≤ weight w) ∧ (∑ w, weight w) = 1 ∧ G = convexGram weight :=
  bit_batch_gram_iff G

open QuantumQuery in
theorem boundedOrderedBitLower {a : Nat} {B : Type} [Fintype B] {width : Nat → Nat}
    (P : Plan (Fin (a + 2)) B width) (ε : ℝ) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hc : ∀ i, 1 - ε ≤ eventProbability (fun b => P.output b = parityLabel i)
      (P.state 1 (thresholdAnswer i))) :
    ((2 * ((a + 1) / 2) : Nat) : ℝ) * (1 - 2 * Real.sqrt (ε * (1 - ε))) / 2 ≤ width 0 :=
  bounded_error_ordered_bit_queries P ε hε hhalf hc

open OrderedGramSDP in
theorem orderedGramSDP {a r : Nat} {width : Nat → Nat} {p : ℝ} :
    Nonempty (FeasiblePoint a width r p) ↔ PhaseAchieves a width r p :=
  gram_sdp_iff_phase_achieves

open OrderedGramSDP in
theorem orderedGramSDPOptimum {a r : Nat} {width : Nat → Nat} :
    ∃ best : ℝ, Nonempty (FeasiblePoint a width r best) ∧
      ∀ q, Nonempty (FeasiblePoint a width r q) ↔ q ≤ best :=
  gram_sdp_attains

open OrderedGramSDP in
theorem orderedGramSDPBestSchedule (a r budget : Nat) :
    ∃ (width : Nat → Nat) (best : ℝ), (∑ t : Fin r, width t) ≤ budget ∧
      Nonempty (FeasiblePoint a width r best) ∧ ∀ p,
        (∃ other : Nat → Nat, (∑ t : Fin r, other t) ≤ budget ∧
          Nonempty (FeasiblePoint a other r p)) ↔ p ≤ best :=
  gram_sdp_best_schedule a r budget

open QuantumQuery in
theorem orderedParityExactBitBatch (a m : Nat) :
    Achieves (thresholdAnswer (a := a)) parityLabel (fun _ => m) 1 1 ↔ (a + 1) / 2 ≤ m :=
  ordered_parity_exact_bit_batch_iff a m

open OrderedGramSDP in
theorem orderedGramSDPBit {a r : Nat} {width : Nat → Nat} {p : ℝ} :
    Nonempty (FeasiblePoint a width r p) ↔ LinearBitAchieves a width r p :=
  gram_sdp_iff_linear_bit

open scoped ComplexOrder in
theorem binaryDensityHelstrom {I : Type} [Fintype I] [DecidableEq I]
    (ρ₀ ρ₁ : Matrix I I ℂ) (h₀ : ρ₀.PosSemidef) (h₁ : ρ₁.PosSemidef)
    (ht₀ : (Matrix.trace ρ₀).re = 1) (ht₁ : (Matrix.trace ρ₁).re = 1) :
    let hΔ := h₀.isHermitian.sub h₁.isHermitian
    let best : ℝ := 1 / 2 + (∑ i, |hΔ.eigenvalues i|) / 4
    ∃ E : Matrix I I ℂ, IsBinaryEffect E ∧ binaryDensitySuccess ρ₀ ρ₁ E = best ∧
      ∀ F, IsBinaryEffect F → binaryDensitySuccess ρ₀ ρ₁ F ≤ best :=
  helstrom_density_optimum ρ₀ ρ₁ h₀ h₁ ht₀ ht₁

open PhaseGram in
theorem twistedPhaseGramClosure {a m : Nat} {G : Fin (a + 1) → Fin (a + 1) → ℂ}
    (h : PureBatchGram m G) : PureBatchGram m (twistedConjugate m G) :=
  twisted_gram_feasible h

open PhaseGram in
theorem twistedPhaseGramPeriod {a : Nat} (m : Nat) (G : Fin (a + 1) → Fin (a + 1) → ℂ) :
    (twistedConjugate m)^[a + 1] G = G :=
  twisted_gram_period m G

open PhaseGram in
theorem twistedPhaseGramAveraging {a m : Nat} {G : Fin (a + 1) → Fin (a + 1) → ℂ}
    (h : PureBatchGram m G) :
    PureBatchGram m (twistedAverage m G) ∧ twistedConjugate m (twistedAverage m G) = twistedAverage m G :=
  ⟨twisted_average_feasible h, twisted_average_invariant m G⟩

open PhaseGram in
theorem twistedFourierBasis {a : Nat} (m : Nat) :
    ∃ b : OrthonormalBasis (Fin (a + 1)) ℂ (EuclideanSpace ℂ (Fin (a + 1))),
      ∀ j, b j = fourierVector m j :=
  exists_fourier_basis m

open PhaseGram in
theorem twistedFourierEntries {a : Nat} (m : Nat) (j k : Fin (a + 1))
    (G : Fin (a + 1) → Fin (a + 1) → ℂ) :
    fourierEntry m j k G = inner ℂ (fourierVector m j)
      (WithLp.toLp 2 fun i => ∑ l, G i l * fourierVector m k l) :=
  fourier_entry_inner m j k G

open PhaseGram in
theorem twistedFourierDiagonal {a : Nat} (m : Nat) (j k : Fin (a + 1)) (hne : j ≠ k)
    (G : Fin (a + 1) → Fin (a + 1) → ℂ) (hG : twistedConjugate m G = G) :
    fourierEntry m j k G = 0 :=
  fourier_entry_off_diagonal m j k hne G hG

open PhaseGram in
theorem twistedFourierWordSpectrum {a : Nat} (m : Nat) (w : Fin (a + 1) → Bool) (j : Fin (a + 1)) :
    wordSpectrum m w j =
      ‖∑ k, (sign (w k) : ℂ) * Complex.exp (-(twistedAngle m j : ℂ) * Complex.I * k.val)‖ ^ 2 / (a + 1) :=
  word_spectrum_exp m w j

open PhaseGram in
theorem twistedFourierConvexHull {a : Nat} (m : Nat) (spectrum : Fin (a + 1) → ℝ) :
    (∃ G : Fin (a + 1) → Fin (a + 1) → ℂ,
      PureBatchGram m G ∧ twistedConjugate m G = G ∧ ∀ j, (fourierEntry m j j G).re = spectrum j) ↔
    ∃ p : LegalWord a m → ℝ, (∀ w, 0 ≤ p w) ∧ (∑ w, p w) = 1 ∧
      ∀ j, (∑ w, p w * wordSpectrum m w.val j) = spectrum j :=
  twisted_spectrum_convex m spectrum

open scoped ComplexOrder in
open PhaseGram OrderedGramSDP in
theorem twistedUniformReadout {a m : Nat} {G : RankMatrix a} (hG : PureBatchGram m G)
    (hodd : a % 2 = 1) (P : Bool → RankMatrix a) (hP : ∀ c, (P c).PosSemidef)
    (hSum : P false + P true = G) :
    PhaseAchieves a (fun _ => m) 1
      ((∑ j : Fin (a + 1), (P (parityLabel j) j j).re) / (a + 1 : ℝ)) :=
  phase_achieves_uniform_readout hG hodd P hP hSum

open PhaseGram in
theorem twistedFourierSpectrumMass {a : Nat} (m : Nat) (p : LegalWord a m → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hmass : ∑ w, p w = 1) :
    (∀ j, 0 ≤ ∑ w : LegalWord a m, p w * wordSpectrum m w.val j) ∧
    (∑ j, ∑ w : LegalWord a m, p w * wordSpectrum m w.val j) = (a + 1 : ℝ) :=
  convex_spectrum_normalized m p hp hmass

open PhaseGram in
theorem twistedFourierOppositeFrequency {a : Nat} (heven : (a + 1) % 2 = 0) :
    Function.Involutive (oppositeFrequency : Fin (a + 1) → Fin (a + 1)) :=
  opposite_frequency_involutive heven

open PhaseGram in
theorem twistedFourierParityPair {a : Nat} (m : Nat) (j : Fin (a + 1)) (heven : (a + 1) % 2 = 0) :
    fourierVector m (oppositeFrequency j) =
      WithLp.toLp 2 (fun i => (sign (parityLabel i) : ℂ) * fourierVector m j i) :=
  parity_fourier_pair m j heven

open QuantumQuery in
theorem posetOrderedQuantumEquivalence {P : Type} [PartialOrder P] [OrderBot P] [Fintype P]
    (g : P → Bool) (width : Nat → Nat) (stages : Nat) (p : ℝ) :
    Achieves (fun (s : P) (q : PosetMonotoneQuestion P) => q.val s) g width stages p ↔
    Achieves (thresholdAnswer (a := posetAlternationDegree g))
      (fun i => i.val % 2 == 1) width stages p :=
  poset_ordered_quantum_equivalence g width stages p

open QuantumQuery in
theorem posetRankChainExact {P : Type} [PartialOrder P] [OrderBot P] [Fintype P]
    (g : P → Bool) (x : P) :
    (∃ (k : Nat) (v : Fin (k + 1) → P), v 0 = ⊥ ∧ v (Fin.last k) = x ∧ StrictMono v ∧
      posetChainFlips g v = posetAlternationRank g x) ∧
    ∀ k (v : Fin (k + 1) → P), v 0 = ⊥ → v (Fin.last k) = x → Monotone v →
      posetChainFlips g v ≤ posetAlternationRank g x :=
  poset_rank_chain_exact g x

open QuantumQuery in
theorem posetRankDegreeExact {P : Type} [PartialOrder P] [OrderBot P] [Fintype P] (g : P → Bool) :
    (∃ x, posetAlternationRank g x = posetAlternationDegree g) ∧
    ∀ x, posetAlternationRank g x ≤ posetAlternationDegree g :=
  poset_alternation_degree_exact g

open QuantumQuery OrderedGramSDP in
theorem orderedClassicalScheduleUpper {a r : Nat} {width : Nat → Nat}
    (hc : a + 1 ≤ ∏ t : Fin r, (width t.val + 1)) :
    LinearBitAchieves a width r 1 :=
  ordered_classical_schedule_upper hc

open QuantumQuery OrderedGramSDP in
theorem orderedClassicalBalancedUpper {a r m : Nat} (hb : a + 1 ≤ balancedCapacity r m) :
    ∃ width : Nat → Nat, (∑ t : Fin r, width t.val) ≤ m ∧ LinearBitAchieves a width r 1 :=
  ordered_classical_balanced_upper hb

open QuantumQuery OrderedGramSDP in
theorem orderedClassicalRootUpper {a r : Nat} (hr : 0 < r) :
    LinearBitAchieves a (fun _ => ⌈(a + 1 : ℝ) ^ (1 / (r : ℝ))⌉₊ - 1) r 1 :=
  ordered_classical_root_upper hr

open QuantumQuery OrderedGramSDP in
theorem orderedFixedRoundRate {r : Nat} {γ : ℝ} (hr : 0 < r) (hγ : 0 < γ)
    (hγmax : γ ≤ 1 / 2) :
    ∃ cutoff lower upper : ℝ, 0 < cutoff ∧ 0 < lower ∧ 0 < upper ∧
      ∀ a : Nat, cutoff ≤ (a + 1 : ℝ) →
        (∀ width : Nat → Nat, LinearBitAchieves a width r (1 / 2 + γ) →
          lower * (a + 1 : ℝ) ^ (1 / (r : ℝ)) ≤ ∑ t ∈ Finset.range r, (width t : ℝ)) ∧
        ∃ width : Nat → Nat, LinearBitAchieves a width r (1 / 2 + γ) ∧
          (∑ t ∈ Finset.range r, (width t : ℝ)) ≤ upper * (a + 1 : ℝ) ^ (1 / (r : ℝ)) :=
  ordered_fixed_round_rate hr hγ hγmax

open QuantumQuery OrderedAdversary in
theorem orderedVariableScheduleMixtureLower {Ω : Type} [Fintype Ω] {B : Ω → Type} [∀ z, Fintype (B z)] {a : Nat} (r : Ω → Nat) (width : Ω → Nat → Nat)
    (P : ∀ z, Plan (Fin (a + 2)) (B z) (width z)) (prior : Ω → ℝ) (hp : ∀ z, 0 ≤ prior z)
    (hprior : ∑ z, prior z = 1) (ε : ℝ) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hs : ∀ i, 1 - ε ≤ ∑ z, prior z *
      eventProbability (fun b => (P z).output b = parityLabel i) ((P z).state (r z) (thresholdAnswer i))) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * initialWeight a / (2 * (Real.pi + 1)) ≤
      ∑ z, prior z * ∑ t ∈ Finset.range (r z), (Nat.clog 2 (width z t + 1) : ℝ) :=
  bit_mixture_variable_schedule_lower r width P prior hp hprior ε hε hhalf hs

open QuantumQuery OrderedAdversary in
theorem deferInstrumentMeasurements {E B : Type} [Fintype E] [Fintype B] {a : Nat} {width : Nat → Nat} (P : InstrumentPhasePlan E B a width) (r : Nat) :
    ∃ (D : Type) (finite : Fintype D),
      letI := finite
      ∃ (Q : PhasePlan D a width) (readout : D → Option ((Fin r → E) × B)),
        ∀ (i : Fin (a + 1)) (event : (Fin r → E) → B → Prop),
          eventProbability (fun d => ∃ z, readout d = some z ∧ event z.1 z.2) (Q.state r i) =
            P.historyProbability r i event :=
  InstrumentPhasePlan.defer_measurements P r

open QuantumQuery OrderedAdversary in
theorem deferInstrumentMeasurementsBitPlan {E B : Type} [Fintype E] [Fintype B] {a : Nat} {width : Nat → Nat} (P : InstrumentPhasePlan E B a width) (r : Nat) :
    ∃ (D : Type) (finite : Fintype D),
      letI := finite
      ∃ Q : Plan (Fin (a + 2)) D (stoppedWidth width r),
        (∃ gates : Nat → (EuclideanSpace ℂ D →ₗᵢ[ℂ] EuclideanSpace ℂ D),
          ∀ t x, gates t x = Q.post t x) ∧
        ∀ (i : Fin (a + 1)) (c : Bool),
          eventProbability (fun d => Q.output d = c) (Q.state r (thresholdAnswer i)) =
            P.historyProbability r i (fun h b => P.output r h b = c) :=
  InstrumentPhasePlan.defer_measurements_bit_plan P r

open QuantumQuery OrderedGramSDP in
theorem linearBitAchievesCompressEmpty {a r : Nat} {width : Nat → Nat} {p : ℝ} :
    LinearBitAchieves a width r p ↔
      LinearBitAchieves a (widthFromList (positiveWidths width r)) (positiveWidths width r).length p :=
  linear_bit_achieves_compress_empty

open QuantumQuery OrderedAdversary in
theorem deferBitMeasurementsToPhase {E B : Type} [Fintype E] [Fintype B] {a : Nat} {width : Nat → Nat} (P : InstrumentBitPlan E B a width) (r : Nat) :
    ∃ (D : Type) (finite : Fintype D),
      letI := finite
      ∃ (Q : OrderedAdversary.PhasePlan D a width) (readout : D → Option ((Fin r → E) × B)),
        ∀ (i : Fin (a + 1)) (event : (Fin r → E) → B → Prop),
          eventProbability (fun d => ∃ z, readout d = some z ∧ event z.1 z.2) (Q.state r i) =
            P.historyProbability r i event :=
  InstrumentBitPlan.defer_bit_measurements_to_phase P r

open QuantumQuery OrderedAdversary in
theorem deferBitMeasurements {E B : Type} [Fintype E] [Fintype B] {a : Nat} {width : Nat → Nat} (P : InstrumentBitPlan E B a width) (r : Nat) :
    ∃ (D : Type) (finite : Fintype D),
      letI := finite
      ∃ Q : Plan (Fin (a + 2)) D (stoppedWidth width r),
        (∃ gates : Nat → (EuclideanSpace ℂ D →ₗᵢ[ℂ] EuclideanSpace ℂ D),
          ∀ t x, gates t x = Q.post t x) ∧
        ∀ (i : Fin (a + 1)) (c : Bool),
          eventProbability (fun d => Q.output d = c) (Q.state r (thresholdAnswer i)) =
            P.historyProbability r i (fun h b => P.output r h b = c) :=
  InstrumentBitPlan.defer_bit_measurements P r

open QuantumQuery OrderedGramSDP OrderedAdversary in
theorem purifyFiniteBitSchedules {Ω : Type} {B : Ω → Type} [Fintype Ω] [∀ ω, Fintype (B ω)]
    {a R : Nat} {width : Nat → Nat} (r : Ω → Nat) (w : Ω → Nat → Nat)
    (hrounds : ∀ ω, r ω ≤ R) (hwidth : ∀ ω t, t < r ω → w ω t ≤ width t)
    (P : (ω : Ω) → Plan (Fin (a + 2)) (B ω) (w ω))
    (gates : (ω : Ω) → Nat → (EuclideanSpace ℂ (B ω) →ₗᵢ[ℂ] EuclideanSpace ℂ (B ω)))
    (hgates : ∀ ω t, t < r ω → ∀ x, gates ω t x = (P ω).post t x)
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω) (hmass : ∑ ω, weight ω = 1) :
    ∃ (D : Type) (finite : Fintype D),
      letI := finite
      ∃ Q : Plan (Fin (a + 2)) D (stoppedWidth width R),
        (∃ post : Nat → (EuclideanSpace ℂ D →ₗᵢ[ℂ] EuclideanSpace ℂ D),
          ∀ t x, post t x = Q.post t x) ∧
        ∀ (i : Fin (a + 1)) (c : Bool),
          eventProbability (fun d => Q.output d = c) (Q.state R (thresholdAnswer i)) =
            ∑ ω, weight ω *
              eventProbability (fun b => (P ω).output b = c) ((P ω).state (r ω) (thresholdAnswer i)) :=
  purify_finite_bit_schedules r w hrounds hwidth P gates hgates weight hw hmass

open QuantumQuery OrderedGramSDP OrderedAdversary in
theorem finiteScheduleMixturePadded {Ω : Type} {B : Ω → Type} [Fintype Ω] [∀ ω, Fintype (B ω)]
    {a R budget : Nat} {p : ℝ} (r : Ω → Nat) (w : Ω → Nat → Nat)
    (hrounds : ∀ ω, r ω ≤ R) (hbudget : ∀ ω, (∑ t : Fin (r ω), w ω t.val) ≤ budget)
    (P : (ω : Ω) → Plan (Fin (a + 2)) (B ω) (w ω))
    (gates : (ω : Ω) → Nat → (EuclideanSpace ℂ (B ω) →ₗᵢ[ℂ] EuclideanSpace ℂ (B ω)))
    (hgates : ∀ ω t, t < r ω → ∀ x, gates ω t x = (P ω).post t x)
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω) (hmass : ∑ ω, weight ω = 1)
    (hs : ∀ i : Fin (a + 1), p ≤ ∑ ω, weight ω *
      eventProbability (fun b => (P ω).output b = parityLabel i) ((P ω).state (r ω) (thresholdAnswer i))) :
    LinearBitAchieves a (fun _ => budget) R p :=
  linear_bit_achieves_of_finite_schedule_mixture r w hrounds hbudget P gates hgates weight hw hmass hs

open PhaseGram in
theorem orderedRetainedEvenLength {a : Nat} (ha : 0 < a) :
    retainedRank a + 1 = 2 * ((a + 1) / 2) :=
  retainedRank_length ha

open PhaseGram OrderedGramSDP in
theorem orderedSingleBatchSpectralFeasibility {a m : Nat} {p : ℝ} (ha : 0 < a) :
    LinearBitAchieves a (fun _ => m) 1 p ↔
      ∃ w : LegalWord (retainedRank a) m → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧
        p ≤ spectrumParityScore (mixedSpectrum w) :=
  linear_bit_achieves_iff_spectrum ha

open PhaseGram OrderedGramSDP in
theorem orderedSingleBatchSpectralOptimum {a m : Nat} (ha : 0 < a) :
    ∃ w : LegalWord (retainedRank a) m → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧
      (∀ v : LegalWord (retainedRank a) m → ℝ, (∀ u, 0 ≤ v u) → (∑ u, v u) = 1 →
        spectrumParityScore (mixedSpectrum v) ≤ spectrumParityScore (mixedSpectrum w)) ∧
      ∀ p, LinearBitAchieves a (fun _ => m) 1 p ↔ p ≤ spectrumParityScore (mixedSpectrum w) :=
  linear_bit_spectrum_attains ha

open OrderedGramSDP in
theorem orderedSingleBatchZeroRank {m : Nat} {p : ℝ} :
    LinearBitAchieves 0 (fun _ => m) 1 p ↔ p ≤ 1 :=
  PhaseGram.linear_bit_zero_rank

open PhaseGram in
theorem orderedOneQueryWordSpectrum {a : Nat} (w : LegalWord a 1) (j : Fin (a + 1)) :
    wordSpectrum 1 w.val j = 1 / ((a + 1 : ℝ) * Real.sin (twistedAngle 1 j / 2) ^ 2) :=
  (one_query_spectrum_singleton w j).trans (one_query_spectrum_closed j)

open PhaseGram OrderedGramSDP in
theorem orderedOneQueryCosecantOptimum {a : Nat} {p : ℝ} (ha : 0 < a) :
    LinearBitAchieves a (fun _ => 1) 1 p ↔ p ≤ oneQueryCosecantScore (retainedRank a) :=
  linear_bit_one_query_cosecant ha

open PhaseGram in
theorem orderedOneQueryLogError {a : Nat} (ha : 0 < a) :
    let L : ℝ := (retainedRank a : ℝ) + 1
    |oneQueryCosecantScore (retainedRank a) - 1 / 2 - (2 / Real.pi) * Real.log L / L| ≤
      (Real.pi / 6 + 10 / Real.pi) / L :=
  linear_bit_one_query_log_error ha

open PhaseGram OrderedGramSDP in
theorem orderedSingleBatchSpectrumCone {a m : Nat} {p : ℝ} (ha : 0 < a) :
    LinearBitAchieves a (fun _ => m) 1 p ↔ SpectrumConeFeasible (a := retainedRank a) (m := m) p :=
  PhaseGram.linear_bit_achieves_iff_spectrum_cone ha

open PhaseGram in
theorem orderedNormalizedPhaseWordCount (a m : Nat) :
    Fintype.card (NormalizedWord a m) ≤ ∑ k ∈ Finset.range (min m a + 1), Nat.choose a k :=
  PhaseGram.normalized_word_card_bound a m

theorem deutschPairExact :
    ∃ init : EuclideanSpace ℂ Bool, ∃ post : EuclideanSpace ℂ Bool → EuclideanSpace ℂ Bool,
      ‖init‖ = 1 ∧ Isometry post ∧ ∀ s : Bool → Bool,
        eventProbability (fun b : Bool => b = true) (post (phaseState s init)) =
          if Bool.xor (s false) (s true) then 1 else 0 :=
  deutsch_pair_exact

theorem optimalCertificateRankExists {n : Nat} (F : System n) (g : Transcript n → Bool) :
    ∃ k, IsOptimalCertifiedRank F g k :=
  optimal_certified_rank_exists F g

theorem optimalCertificateRankInvariant {n : Nat} {F H : System n} {g : Transcript n → Bool} (he : SameCertificates F H) {k : Nat} :
    IsOptimalCertifiedRank F g k ↔ IsOptimalCertifiedRank H g k :=
  optimal_rank_depends_on_certificates he

theorem optimalCertificateRankParity {n : Nat} {F : System n} {g : Transcript n → Bool} {k : Nat} (hk : IsOptimalCertifiedRank F g k) :
    g (run F) = Bool.xor (g (zeroTranscript n)) (k % 2 == 1) :=
  optimal_rank_output hk

open CompressionGap in
theorem controlGraphOptimalRank (d : Nat) :
    IsOptimalCertifiedRank (uncompressed (d + 1)) (lastBit d) 1 :=
  CompressionGap.compression_optimal_rank d

theorem coherentAddressLookup {Addr Work : Type} {k q : Nat} (key : Addr → Transcript q) :
    ∃ L : Equiv.Perm (LookupBasis Addr Work k q), (∀ b, L b = lookupLoad key b) ∧
      (∀ b, L (L b) = b) ∧
      ∀ f : Transcript q → Bool, ∃ O : Equiv.Perm (LookupBasis Addr Work k q),
        (∀ b, O b = lookupFlip f b) ∧
        ∀ x : EuclideanSpace ℂ (BatchBasis Addr Work k),
          basisPermutation (L.trans (O.trans L)) (withScratch x) =
            withScratch (basisPermutation (batchPermutation (f ∘ key)) x) :=
  coherent_address_lookup key

theorem coherentScratchIsometry {Addr Work : Type} {k q : Nat} [Fintype (BatchBasis Addr Work k)] [Fintype (LookupBasis Addr Work k q)] :
    Isometry (withScratch (Addr := Addr) (Work := Work) (k := k) (q := q)) :=
  withScratch_isometry

theorem riseFallBalance {k : Nat} (w : Fin (k + 1) → Bool) :
    upCount w + bitValue (w 0) = downCount w + bitValue (w (Fin.last k)) :=
  rise_fall_balance w

theorem downflipParentCharge {n k : Nat} {G : SignedDAG n} (v : Fin (k + 1) → Transcript n) (hchain : TranscriptChain G v)
    (i : Fin n) :
    downCount (vertexWord v i) ≤
      ∑ j : Fin i.val,
        (indicator (G.pos i j) (downCount (vertexWord v ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)) +
          indicator (G.neg i j) (upCount (vertexWord v ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩))) :=
  downflip_parent_charge v hchain i

open SignedTree in
theorem inTreeAlternation {n : Nat} {G : SignedDAG n} (root : Fin n)
    (h : SingleSignedForest (ancestorGraph G root)) :
    IsRank G (fun x => x root) (topSystem n) (2 * (negativeEdges G root).card + 1) :=
  SignedTree.in_tree_alt_eq_twice_negative_add_one root h

open ComponentLayout in
theorem disjointComponentGrid {I : Type} {n : I → Nat} {N : Nat} (L : ComponentLayout I n N) (G : ∀ i, SignedDAG (n i)) [Fintype I] [DecidableEq I]
    (vertex : ∀ i, Fin (n i)) (g : (I → Bool) → Bool) (budget : I → Nat)
    (hbudget : ∀ i, IsRank (G i) (fun x => x (vertex i)) (topSystem (n i)) (budget i)) (k : Nat) :
    IsRank (L.graph G) (L.output vertex g) (topSystem N) k ↔ ComponentGrid.IsGridValue g budget k :=
  L.disjoint_graph_grid_formula G vertex g budget hbudget k

open ComponentGrid in
theorem componentGridRecurrence {I : Type} [Fintype I] [DecidableEq I] (g : (I → Bool) → Bool) :
    ∃ value : Point I → Nat, value (fun _ => 0) = 0 ∧
      (∀ c, value c = Finset.univ.sup fun i => if 0 < c i then
        let p := Function.update c i (c i - 1)
        value p + bitChange (parity g p) (parity g c)
        else 0) ∧
      ∀ c, IsGridValue g c (value c) :=
  ComponentGrid.grid_recurrence_exists g

open ComponentGrid in
theorem componentGridSize {I : Type} [Fintype I] [DecidableEq I] (cap : Point I) :
    Fintype.card (∀ i, Fin (cap i + 1)) = ∏ i, (cap i + 1) :=
  ComponentGrid.grid_state_count cap

open GridTiling in
theorem tilingGraphSize (w d : Nat) : queryCount w d = 10 * w + 6 + d + 4 * d ^ 2 :=
  GridTiling.query_count w d

open GridTiling in
theorem tilingRank {w d : Nat} (T : GridTiling.Instance w d) {k : Nat} (h : MaxPartialCount T k) :
    IsRank (graph w d) (output T) (topSystem (queryCount w d)) (2 * k) :=
  GridTiling.tiling_rank_exact T h

open GridTiling in
theorem tilingLastBitRank {w d : Nat} (T : GridTiling.Instance w d) {k : Nat} (h : MaxPartialCount T k) :
    IsRank (FinalOutput.graph (graph w d)) FinalOutput.out (FinalOutput.actual (output T)) (2 * k) :=
  GridTiling.tiling_last_output_rank T h

open GridTiling in
theorem fullTilingRankThresholds {w d : Nat} (T : GridTiling.Instance w d) :
    (RankAtLeast (graph w d) (output T) (topSystem (queryCount w d)) (2 * (T.side * T.side)) ↔
      FullTiling T) ∧
    (RankAtLeast (FinalOutput.graph (graph w d)) FinalOutput.out (FinalOutput.actual (output T))
      (2 * (T.side * T.side)) ↔ FullTiling T) :=
  GridTiling.full_tiling_thresholds T

open FairSampling in
theorem boundedFairBlocks (d : Nat) (hd : 0 < d) :
    ∃ bits reject, Nonempty (Transcript bits ≃ Fin d ⊕ Fin reject) ∧
      d + reject = 2 ^ bits ∧ 2 * reject ≤ 2 ^ bits :=
  FairSampling.bounded_fair_blocks d hd

open FairSampling in
theorem fairAcceptedUniform {d reject blocks : Nat} (a b : Fin d) :
    Nat.card {t : Tape d reject blocks // first t = some a} =
      Nat.card {t : Tape d reject blocks // first t = some b} :=
  FairSampling.uniform_among_acceptances (reject := reject) (blocks := blocks) a b

open FairSampling in
theorem boundedFairRejectionError (d reject blocks bits : Nat)
    (h : d + reject = 2 ^ bits) (hhalf : 2 * reject ≤ 2 ^ bits) :
    (Nat.card {t : Tape d reject blocks // first t = none} : ℝ) /
      (Nat.card (Tape d reject blocks) : ℝ) ≤ (1 / 2 : ℝ) ^ blocks :=
  FairSampling.failure_probability_half d reject blocks bits h hhalf

theorem parallelScoreQueryCount (bound width : Nat) :
    Fintype.card (ParallelScore.Address bound width) = (bound + 1) * (width + 1) :=
  ParallelScore.batch_size bound width

open ParallelScore in
theorem parallelScoreRecovery {n m : Nat} (G : SignedDAG n) (F : System n)
    (hF : Respects G F) (w : Fin n → Nat) (hw : WeightEquation G w)
    (out : Transcript n → Transcript m) :
    recover (answer (bound := total w) (Certified F) (score w) out) = out (run F) :=
  ParallelScore.signed_score_batch G F hF w hw out

theorem exclusiveProjectionDifference {T : Type} [DecidableEq T] (correct wrong : Finset T) :
    (correct.card : ℤ) - wrong.card = ((correct \ wrong).card : ℤ) - (wrong \ correct).card :=
  exclusive_count_difference correct wrong

theorem projectionGapComparison {T : Type} [DecidableEq T] (correct wrong : Finset T)
    (estCorrect estWrong ξ δ : ℝ) (hδ : 0 < δ) (hξ : 0 ≤ ξ) (hsmall : ξ ≤ δ / 4)
    (hun : (correct ∪ wrong).Nonempty)
    (hgap : δ * ((correct ∪ wrong).card : ℝ) ≤ (correct.card : ℝ) - wrong.card)
    (h₁ : |estCorrect - (correct.card : ℝ)| ≤ ξ * correct.card)
    (h₂ : |estWrong - (wrong.card : ℝ)| ≤ ξ * wrong.card) :
    estWrong < estCorrect :=
  projection_comparison_survives correct wrong estCorrect estWrong ξ δ hδ hξ hsmall hun hgap h₁ h₂

theorem projectionBucketMoments {Ω : Type} [Fintype Ω] (prior : Ω → ℝ)
    (hprior : ∀ z, 0 ≤ prior z) (hnorm : ∑ z, prior z = 1)
    (load : Ω → Nat) (a : ℝ) (ha : 0 ≤ a)
    (hmean : ∑ z, prior z * load z = a)
    (hsecond : ∑ z, prior z * ((load z : ℝ) ^ 2) ≤ a + a ^ 2) :
    a / (1 + a) ≤ nonemptyBucketMass prior load ∧ nonemptyBucketMass prior load ≤ min 1 a :=
  hash_bucket_moment_bound prior hprior hnorm load a ha hmean hsecond

theorem relativeScoreGeometricSeparator (Splus : Nat) (Sminus : ℤ) (δ : ℝ)
    (hδ : 0 < δ) (hgap : δ * ((Splus : ℝ) + 1) ≤ (Splus : ℝ) - Sminus)
    (bits : Nat) (hbits : Splus + 1 < 2 ^ bits) :
    ∃ j < Nat.ceil (2 / δ) * bits,
      Sminus < (Nat.ceil ((1 + δ / 2) ^ j) : ℤ) - 1 ∧
      (Nat.ceil ((1 + δ / 2) ^ j) : ℤ) - 1 ≤ Splus :=
  geometric_separator Splus Sminus δ hδ hgap bits hbits

open ConflictSearch in
theorem conflictRefinementSound {D : Type} [DecidableEq D] {all known : Finset (Finset D)} {a : Finset D} {steps : Nat}
    (h : Refines all known a steps) (hsub : known ⊆ all) :
    Minimum all a ∧ steps ≤ all.card - known.card :=
  ConflictSearch.refinement_sound h hsub

open SemanticConflict in
theorem minimumSemanticConflictSearch {n : Nat} (F : System n) :
    ∃ chosen : Finset (Label n), ∃ steps : Nat,
      ConflictSearch.Refines (constraints F) ∅ chosen steps ∧
      steps ≤ (constraints F).card ∧ RelativeValid (selectedGraph chosen) F ∧
        ∀ other, RelativeValid (selectedGraph other) F → chosen.card ≤ other.card :=
  SemanticConflict.minimum_signed_conflict_search F

open CertificateVerifier in
theorem executableRankThreshold {n : Nat} {k : Nat} (G : Signs n) (out : Transcript n → Bool) (F : System n)
    (hF : Respects G.graph F) (legal : Transcript n → Bool)
    (hl : ∀ v, legal v = true ↔ Certified F v) :
    (∃ v : Fin (k + 1) → Transcript n, check G out legal v = true) ↔ RankAtLeast G.graph out F k :=
  CertificateVerifier.executable_threshold G out F hF legal hl

theorem recursiveDownflipBound {n k : Nat} {G : SignedDAG n}
    (v : Fin (k + 1) → Transcript n) (hchain : TranscriptChain G v) (i : Fin n) :
    downCount (vertexWord v i) ≤ downBudget G i :=
  downflip_recursive_bound v hchain i

theorem directionalRankBound {n k : Nat} {G : SignedDAG n} {g : Transcript n → Bool} {F : System n}
    (hF : Respects G F) (support : Finset (Fin n))
    (hs : ∀ x y, (∀ i ∈ support, x i = y i) → g x = g y)
    (hr : RankAtLeast G g F k) :
    k ≤ ∑ i ∈ support, (2 * downBudget G i + 1) :=
  rank_le_directional_budget hF support hs hr

theorem vertexDirectionalRankBound {n k : Nat} {G : SignedDAG n} {F : System n}
    (hF : Respects G F) (i : Fin n) (hr : RankAtLeast G (fun x => x i) F k) :
    k ≤ 2 * downBudget G i + 1 :=
  rank_le_vertex_budget hF i hr

theorem rankScoreSpanBound {n k : Nat} {G : SignedDAG n} {g : Transcript n → Bool} {F : System n}
    {w : Fin n → Nat} (hw : WeightEquation G w) (hr : RankAtLeast G g F k) : k ≤ total w :=
  rank_le_score_span hw hr

open QuantumQuery in
theorem thresholdTrueFromDummy {a : Nat} (i : Fin (a + 1)) (cut : Fin (a + 2)) :
    thresholdAnswer i cut =
      Bool.xor (decide (cut = 0))
        (thresholdAnswer i (if cut = 0 then Fin.last (a + 1) else cut)) :=
  QuantumQuery.threshold_zero_from_dummy i cut

open QuantumQuery in
theorem orderedQuantumEquivalence {n a : Nat} (G : SignedDAG n) (g : Transcript n → Bool)
    (hA : IsRank G g (topSystem n) a) (width : Nat → Nat) (stages : Nat) (p : ℝ) :
    Achieves (fun (s : CompatibleSystem G) (q : MonotoneQuestion G) => q.val s)
      (fun s => g (run s.table)) width stages p ↔
    Achieves (thresholdAnswer (a := a)) (fun i => i.val % 2 == 1) width stages p :=
  QuantumQuery.ordered_quantum_equivalence G g hA width stages p

open PhaseGram in
theorem phaseWordNormalForm {a m : Nat} (w : LegalWord a m) :
    ∃ cuts : Finset (Fin a), cuts.card ≤ m ∧
      ∀ i, w.val i = Bool.xor (w.val 0) (subsetWord cuts i) :=
  PhaseGram.legal_word_up_to_sign w

open PhaseGram in
theorem phaseWordRealization {a m : Nat} (cuts : Finset (Fin a)) (h : cuts.card ≤ m) :
    ∃ w : LegalWord a m, w.val = subsetWord cuts :=
  PhaseGram.subset_word_realized cuts h

open PhaseGram in
theorem purePhaseGramNormalForm {a m : Nat} (G : Fin (a + 1) → Fin (a + 1) → ℂ) :
    PureBatchGram m G ↔
    ∃ weight : LegalWord a m → ℝ,
      (∀ w, 0 ≤ weight w) ∧ (∑ w, weight w) = 1 ∧ G = convexGram weight :=
  PhaseGram.pure_batch_gram_iff G

theorem blockConflictIndependentSets {n : Nat} {G : SignedDAG n} {g : Transcript n → Bool} {H : System n}
    (k : Nat) :
    IndependentBlocks G g H k ↔ ∃ s, BlockIndependentSet G g H s ∧ s.card = k :=
  independent_blocks_iff_set k

theorem blockConflictRankFormula {n k : Nat} {G : SignedDAG n} {g : Transcript n → Bool} {H : System n}
    (hH : Respects G H) (hr : IsRank G g H k) :
    ∃ s, IsBlockConflictNumber G g H s ∧
      k = 2 * s + (if g (zeroTranscript n) = g (run H) then 0 else 1) :=
  rank_eq_twice_block_conflict_number hH hr

open Occupancy in
theorem traceHitOccupationBound {Ω Q : Type} [Fintype Ω]
    {q : Nat} (trace : Ω → Fin q → Option Q) (bad : Q → Prop)
    (prior : Ω → ℝ) (hp : ∀ x, 0 ≤ prior x) :
    mean prior (Occupancy.indicator (fun x => ∃ i z, trace x i = some z ∧ bad z)) ≤
    mean prior (hitCount trace bad) :=
  Occupancy.hit_mass_le_occupation trace bad prior hp

open Occupancy in
theorem traceOccupationSum {Ω Q : Type} [Fintype Ω] {q : Nat}
    (trace : Ω → Fin q → Option Q) (bad : Q → Prop) (prior : Ω → ℝ) :
    mean prior (hitCount trace bad) =
      ∑ i, mean prior (Occupancy.indicator (fun x => ∃ z, trace x i = some z ∧ bad z)) :=
  Occupancy.occupation_sum trace bad prior

open Occupancy in
theorem centeredDensityTransport {Ω : Type} [Fintype Ω]
    (prior density e : Ω → ℝ) (hp : ∀ x, 0 ≤ prior x)
    (htotal : (∑ x, prior x) = 1) (hmean : mean prior density = 1) :
    mean prior (fun x => density x * e x) ≤
      mean prior e + Real.sqrt ((secondMoment prior density - 1) * variance prior e) :=
  Occupancy.centered_density_transport prior density e hp htotal hmean

open Occupancy in
theorem boundedObservationVariance {Ω : Type} [Fintype Ω]
    (prior e : Ω → ℝ) (hp : ∀ x, 0 ≤ prior x)
    (htotal : (∑ x, prior x) = 1) (he : ∀ x, 0 ≤ e x ∧ e x ≤ 1) :
    variance prior e ≤ mean prior e * (1 - mean prior e) :=
  Occupancy.bounded_variance prior e hp htotal he

open Occupancy in
theorem boundedDensityTransport {Ω : Type} [Fintype Ω]
    (prior density e : Ω → ℝ) (hp : ∀ x, 0 ≤ prior x)
    (htotal : (∑ x, prior x) = 1) (hmean : mean prior density = 1)
    (he : ∀ x, 0 ≤ e x ∧ e x ≤ 1) :
    let β := mean prior e
    mean prior (fun x => density x * e x) ≤
      β + Real.sqrt ((secondMoment prior density - 1) * (β * (1 - β))) :=
  Occupancy.bounded_density_transport prior density e hp htotal hmean he

open Occupancy in
theorem sharpEventDensity {Ω : Type} [Fintype Ω]
    (prior : Ω → ℝ) (htotal : (∑ x, prior x) = 1)
    (event : Ω → Prop) (β v : ℝ) (hβ : mean prior (Occupancy.indicator event) = β)
    (hlo : 0 < β) (hhi : β < 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    ∃ density : Ω → ℝ, (∀ x, 0 ≤ density x) ∧ mean prior density = 1 ∧
      mean prior (fun x => density x * Occupancy.indicator event x) = v ∧
      secondMoment prior density = 1 + (v - β) ^ 2 / (β * (1 - β)) :=
  Occupancy.sharp_event_density prior htotal event β v hβ hlo hhi hv

open QuantumQuery in
theorem quantumIntervalHybrid {a r : Nat} {width parts : Nat → Nat} {γ : ℝ}
    (hγ : 0 < γ) (hr : 0 < r)
    (hpart : ∀ t < r, 0 < parts t)
    (herror : ∀ t < r, 2 * Real.sqrt ((width t : ℝ) / parts t) ≤ γ / (2 * r))
    (h : Achieves (thresholdAnswer (a := a)) parityLabel width r (1 / 2 + γ)) :
    a + 1 < 2 * (∏ t ∈ Finset.range r, parts t) :=
  QuantumQuery.interval_hybrid_bound hγ hr hpart herror h

open QuantumQuery in
theorem quantumFixedRoundLower {a r : Nat} {width : Nat → Nat} {γ : ℝ}
    (hγ : 0 < γ) (hr : 0 < r)
    (h : Achieves (thresholdAnswer (a := a)) parityLabel width r (1 / 2 + γ)) :
    a + 1 < 2 * (∏ t ∈ Finset.range r, intervalParts r (width t) γ) :=
  QuantumQuery.fixed_round_interval_lower hγ hr h

open OracleDiagonal in
theorem layerAddressEncoding (q : Nat) (label : Transcript q) (mark : Transcript (4 * q)) :
    layer (address q label mark) = q ∧ (address q label mark).length = 6 * q + 1 :=
  ⟨OracleDiagonal.layer_address q label mark, OracleDiagonal.address_length q label mark⟩

open OracleDiagonal in
theorem layerAddressInjective (q : Nat) {x y : Transcript q} {u v : Transcript (4 * q)}
    (h : address q x u = address q y v) : x = y ∧ u = v :=
  OracleDiagonal.address_injective q h

open OracleDiagonal in
theorem freshLayerPreservesPrefix {q floor : Nat} (h : floor < q) (bg payload : OracleDiagonal.Oracle) :
    AgreesThrough floor bg (install q bg payload) :=
  OracleDiagonal.install_preserves_prefix h bg payload

open OracleDiagonal in
theorem oracleTreeLengthLocality {Output : Type} (bound : Nat) (program : OracleDecision Word Output)
    (h : ∀ (O : OracleDiagonal.Oracle) w, w ∈ program.trace O → w.length ≤ bound) :
    LengthLocal bound (fun O => program.eval O) :=
  OracleDiagonal.run_tree_local bound program h

open OracleDiagonal in
theorem freshLayerDiagonalization {family : TrialFamily} {target : ℝ}
    (bad : FailuresOnFreshLayers family target) :
    ∃ O : OracleDiagonal.Oracle, ∀ m floor, ∃ q ≥ floor, family.score m q O < target :=
  OracleDiagonal.length_local_diagonal bad

open WitnessBatchPlan in
theorem hiddenWitnessBatchMinimax {labels marks a r m : Nat} {Tape : Type} [Fintype Tape]
    (prior : Tape → ℝ) (hp : ∀ t, 0 ≤ prior t) (hn : ∑ t, prior t = 1)
    (hmarks : 0 < marks) (active : Fin (a + 1) → Fin labels → Prop)
    (hm : ∀ {i j}, i ≤ j → ∀ e, active i e → active j e)
    (htop : ∀ e, active (Fin.last a) e)
    (plans : Tape → WitnessBatchPlan labels marks r m) (budget : Nat)
    (hbudget : ∀ i t z, (((plans t).tree.trace (fun q => q.answer (active i) z)).map
      WitnessQuestion.cost).sum ≤ budget)
    (p : ℝ)
    (hsucc : ∀ i, p ≤ ∑ t, prior t * ∑ z, uniformPrior _ z * correctness active (plans t) z i) :
    let δ := min 1 ((a : ℝ) * budget / marks)
    let K := min a (balancedCapacity r m - 1)
    p ≤ (1 - δ) * minimax a K + δ :=
  WitnessBatchPlan.hidden_batch_minimax prior hp hn hmarks active hm htop plans budget hbudget p hsucc

theorem oracleOutputExistsForall {n : Nat} {W : Fin n → Type} [∀ i, Nonempty (W i)]
    (check : (i : Fin n) → History i → W i → Prop) (g : Transcript n → Bool) (bit : Bool) :
    g (run (fun i p => ∃ w, check i p w)) = bit ↔
      ∃ x : Transcript n, ∃ yes : ∀ i, W i, g x = bit ∧
        (∀ i, x i = true → check i (history x i) (yes i)) ∧
        ∀ i w, check i (history x i) w → x i = true :=
  oracle_output_exists_forall check g bit

theorem oracleOutputForallExists {n : Nat} {W : Fin n → Type} [∀ i, Nonempty (W i)]
    (check : (i : Fin n) → History i → W i → Prop) (g : Transcript n → Bool) (bit : Bool) :
    g (run (fun i p => ∃ w, check i p w)) = bit ↔
      ∀ x : Transcript n, ∀ yes : ∀ i, W i, ∃ refute : Option (Σ i, W i),
        g x = bit ∨ (¬ ∀ i, x i = true → check i (history x i) (yes i)) ∨
          match refute with
          | none => False
          | some ⟨i, w⟩ => x i = false ∧ check i (history x i) w :=
  oracle_output_forall_exists check g bit

theorem oracleIndependentMajorityFailure {Ω : Type} [Fintype Ω] (bad : Ω → Prop)
    (k : Nat) (h : 3 * eventCount Ω bad ≤ Fintype.card Ω) :
    (eventCount (Fin (2 * k) → Ω) (fun tapes => k ≤ repetitionErrors bad tapes) : ℝ) ≤
      (8 / 9 : ℝ) ^ k * (Fintype.card Ω : ℝ) ^ (2 * k) :=
  independent_majority_failure bad k h

theorem amplifiedOracleThreeBlocks {G : Type} [Group G] [Fintype G] {n : Nat}
    {W : Fin n → Type} [∀ i, Nonempty (W i)] (d : Nat) (hsize : Fintype.card G ≤ 2 ^ d) :
    ∃ k₀ : Nat, ∀ (check : G → (i : Fin n) → History i → W i → Prop)
      (out : G → Transcript n → Bool) (answer : Bool),
      3 * eventCount G (fun tape => out tape (run (fun i p => ∃ w, check tape i p w)) ≠ answer) ≤
        Fintype.card G →
      let k := max k₀ (d + 1)
      let t := 2 * k * d + 1
      let R := Fin (2 * k) → G
      let V (i : Fin (2 * k * n)) := W (finProdFinEquiv.symm i).2
      let verify (tapes : R) (i : Fin (2 * k * n)) (past : History i) (w : V i) :=
        check (tapes (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2 (repeatedHistory i past) w
      let report (tapes : R) (x : Transcript (2 * k * n)) : Bool :=
        decide (k < ∑ copy : Fin (2 * k), indicator (out (tapes copy)
          (repeatedTranscript x copy) = true) 1)
      (∃ shifts : Fin t → R, ∀ r (x : Fin t → Transcript (2 * k * n)) (yes : Fin t → ∀ i, V i),
        ∃ j : Fin t, ∃ refute : Option (Σ i, V i),
          report (r * shifts j) (x j) = true ∨
          (¬ ∀ i, x j i = true → verify (r * shifts j) i (history (x j) i) (yes j i)) ∨
          match refute with
          | none => False
          | some ⟨i, w⟩ => x j i = false ∧ verify (r * shifts j) i (history (x j) i) w) ↔ answer = true :=
  amplified_oracle_three_blocks d hsize

theorem repeatedOracleMajority {G : Type} [Fintype G] {n : Nat}
    {W : Fin n → Type} (check : G → (i : Fin n) → History i → W i → Prop)
    (out : G → Transcript n → Bool) (k : Nat) (tapes : Fin (2 * k) → G) :
    let checkBlock (i : Fin (2 * k * n)) (past : History i) (w : W (finProdFinEquiv.symm i).2) :=
      check (tapes (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2 (repeatedHistory i past) w
    let tapeDecision (t : G) := out t (run (fun i p => ∃ w, check t i p w))
    tapes ∈ majorityAccept tapeDecision k ↔
      k < ∑ copy : Fin (2 * k), indicator (out (tapes copy)
        (repeatedTranscript (run (fun i p => ∃ w, checkBlock i p w)) copy) = true) 1 :=
  repeated_oracle_majority check out k tapes

theorem oracleMajorityShiftCover {G : Type} [Group G] [Fintype G] (d : Nat)
    (hsize : Fintype.card G ≤ 2 ^ d) :
    ∃ k₀ : Nat, ∀ (f : G → Bool) (answer : Bool),
      3 * eventCount G (fun t => f t ≠ answer) ≤ Fintype.card G →
      let k := max k₀ (d + 1)
      CoversByShifts (majorityAccept f k) (2 * k * d + 1) ↔ answer = true :=
  majority_shift_cover d hsize

theorem oracleShiftCoverQuantifiers {R : Type} {n : Nat} {W : Fin n → Type}
    [∀ i, Nonempty (W i)] (shift : R → R → R)
    (check : R → (i : Fin n) → History i → W i → Prop) (g : R → Transcript n → Bool) (t : Nat) :
    (∃ shifts : Fin t → R, ∀ r, ∃ j, g (shift r (shifts j))
      (run (fun i p => ∃ w, check (shift r (shifts j)) i p w)) = true) ↔
      ∃ shifts : Fin t → R, ∀ r (x : Fin t → Transcript n) (yes : Fin t → ∀ i, W i),
        ∃ j : Fin t, ∃ refute : Option (Σ i, W i),
          g (shift r (shifts j)) (x j) = true ∨
          (¬ ∀ i, x j i = true → check (shift r (shifts j)) i (history (x j) i) (yes j i)) ∨
          match refute with
          | none => False
          | some ⟨i, w⟩ => x j i = false ∧ check (shift r (shifts j)) i (history (x j) i) w :=
  oracle_shift_cover_quantifiers shift check g t

theorem adaptiveFullAnswerSimulation {Ω Address Answer State : Type} [Fintype Ω]
    (initial : State) (query : Nat → State → Address) (next : Nat → State → Answer → State)
    (exactAnswer : Address → Answer) (simulate : Nat → Ω → Address → Answer) (rounds scale : Nat)
    (cost : Fin rounds → Nat)
    (bound : ∀ t : Fin rounds, ∀ a,
      scale * eventCount Ω (fun z => simulate t z a ≠ exactAnswer a) ≤ cost t * Fintype.card Ω) :
    scale * eventCount Ω (fun z =>
      runPrefix (fun t z s => next t s (simulate t z (query t s))) (fun _ => initial) rounds z ≠
        runPrefix (fun t (_ : Unit) s => next t s (exactAnswer (query t s)))
          (fun _ => initial) rounds ()) ≤ ((List.finRange rounds).map cost).sum * Fintype.card Ω :=
  adaptive_full_answer_coupling initial query next exactAnswer simulate rounds scale cost bound

theorem lautemannAcceptingShifts {G : Type} [Group G] [Fintype G] (A : Finset G) (t : Nat)
    (h : Fintype.card G * (Fintype.card G - A.card) ^ t < Fintype.card G ^ t) :
    CoversByShifts A t :=
  loud_acceptance_has_cover A t h

theorem lautemannRejectingShifts {G : Type} [Group G] [Fintype G] (A : Finset G) (t : Nat)
    (h : t * A.card < Fintype.card G) : ¬ CoversByShifts A t :=
  small_acceptance_has_no_cover A t h

open RankCircuit in
theorem rankVerifierCircuitSize {n k : Nat} (G : CertificateVerifier.Signs n)
    (out legal : BoolFormula (Fin n)) :
    (verifier (k := k) G out legal).size ≤ verifierSizeBound n k out.size legal.size :=
  RankCircuit.verifier_size G out legal

open RankCircuit in
theorem rankVerifierCircuitCorrect {n k : Nat} (G : CertificateVerifier.Signs n) (F : System n)
    (hF : Respects G.graph F) (out legal : BoolFormula (Fin n))
    (hc : ∀ x, legal.eval x = true ↔ Certified F x) :
    (∃ cert : CertificateWire n k → Bool, (verifier G out legal).eval cert = true) ↔
      RankAtLeast G.graph (fun x => out.eval x) F k :=
  RankCircuit.verifier_satisfiable G F hF out legal hc

open RankCircuit in
theorem binaryThresholdCircuitResources {n k : Nat} (G : CertificateVerifier.Signs n) (F : System n)
    (hF : Respects G.graph F) (out legal : BoolFormula (Fin n))
    (hc : ∀ x, legal.eval x = true ↔ Certified F x) :
    (RankAtLeast G.graph (fun x => out.eval x) F k →
      k < 2 ^ n ∧ ∃ cert : CertificateWire n k → Bool, (verifier G out legal).eval cert = true) ∧
    (k < 2 ^ n →
      Fintype.card (CertificateWire n k) ≤ n * 2 ^ n ∧
      (verifier (k := k) G out legal).size ≤ 2 ^ (2 * n) *
        (16 * n ^ 2 + 11 * n + 15 + 2 * out.size + legal.size)) :=
  RankCircuit.binary_threshold_resource G F hF out legal hc

open BatchAdvice in
theorem missingYesBudget {t q : Nat} (actual claim : Fin t → Fin q → Bool) (h : truthful actual claim)
    (out : Fin t → (Fin q → Bool) → Bool) (label : Bool) :
    correctCount out actual label + BatchAdvice.yesCount claim ≤
      correctCount out claim label + BatchAdvice.yesCount actual :=
  BatchAdvice.missing_yes_budget actual claim h out label

open BatchAdvice in
theorem adviceMajority {t q : Nat} (actual claim : Fin t → Fin q → Bool)
    (h : truthful actual claim) (out : Fin t → (Fin q → Bool) → Bool) (label : Bool)
    (threshold missing : Nat) (ht : 4 ≤ t)
    (hn : 9 * t ≤ 10 * correctCount out actual label)
    (hthreshold : threshold ≤ BatchAdvice.yesCount claim)
    (htrue : BatchAdvice.yesCount actual ≤ threshold + missing)
    (hmissing : 10 * missing ≤ t + 10) :
    t < 2 * correctCount out claim label :=
  BatchAdvice.advice_preserves_majority actual claim h out label threshold missing ht hn hthreshold htrue hmissing

open SumCheck in
theorem sumCheckCompleteness {F : Type} [Field F] [DecidableEq F]
    (f : List F → F) (D total : Nat) (truthPoly : List F → Nat → F[X])
    (hdegree : ∀ h r, (truthPoly h r).natDegree ≤ D)
    (hpoly : ∀ h r z, (truthPoly h r).eval z = partialSum f (h ++ [z]) r)
    (history : List F) {rounds : Nat} (tape : Fin rounds → F)
    (hlen : history.length + rounds = total) :
    passes f (fun h => truthPoly h (total - (h.length + 1))) D history tape
      (partialSum f history rounds) = true :=
  SumCheck.honest_sum_check f D total truthPoly hdegree hpoly history tape hlen

open SumCheck in
theorem sumCheckSoundness {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (f : List F → F) (prover : List F → F[X])
    (D : Nat) (truthPoly : List F → Nat → F[X])
    (hdegree : ∀ h r, (truthPoly h r).natDegree ≤ D)
    (hpoly : ∀ h r z, (truthPoly h r).eval z = partialSum f (h ++ [z]) r)
    (history : List F) (rounds : Nat) (claim : F) (hwrong : claim ≠ partialSum f history rounds) :
    (∑ tape : Fin rounds → F, uniformPrior _ tape *
      ((indicator (passes f prover D history tape claim = true) 1 : Nat) : ℝ)) ≤
      (rounds : ℝ) * D / Fintype.card F :=
  SumCheck.adaptive_sum_check_sound f prover D truthPoly hdegree hpoly history rounds claim hwrong

open HilbertBound in
theorem hilbertSchurRowBound (a n : Nat) :
    ∑ b ∈ Finset.range n, entry a b * weight b ≤ (Real.pi + 1) * weight a :=
  HilbertBound.hilbert_schur_weight_sum a n

open HilbertBound in
theorem orderedCutQuadraticBound (S : Finset Nat) (K : Nat → Nat → ℝ) (x : Nat → ℝ) (N : Nat)
    (hK : ∀ i j, K i j = K j i)
    (hentry : ∀ i j, i < j → 0 ≤ K i j ∧ K i j ≤ 1 / ((j - i : Nat) : ℝ))
    (hzero : ∀ i j, (¬ ∃ p ∈ S, min i j < p ∧ p ≤ max i j) → K i j = 0) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, K i j * x i * x j) ≤
      (Real.pi + 1) * Nat.clog 2 (S.card + 1) * ∑ i ∈ Finset.range N, x i ^ 2 :=
  HilbertBound.logarithmic_cut_quadratic S K x N hK hentry hzero

open OrderedAdversary in
theorem adversaryInitialOddSum (a : Nat) :
    initialWeight a = (2 / (a + 1 : ℝ)) *
      ∑ j ∈ Finset.range (a + 1), ((a : ℝ) - j) * oddReciprocal (j + 1) :=
  OrderedAdversary.initial_weight_odd_sum a

open OrderedAdversary in
theorem adversaryBatchProgress {B : Type} [Fintype B] {a : Nat} {width : Nat → Nat}
    (P : PhasePlan B a width) (t : Nat) :
    P.progress t - P.progress (t + 1) ≤ 2 * (Real.pi + 1) * Nat.clog 2 (width t + 1) :=
  OrderedAdversary.adversary_batch_progress P t

open OrderedAdversary in
theorem orderedPhaseAdversaryLower {B : Type} [Fintype B] {a : Nat} {width : Nat → Nat}
    (P : PhasePlan B a width) (r : Nat) (ε : ℝ)
    (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2) (out : B → Bool)
    (hs : ∀ i, 1 - ε ≤ eventProbability (fun b => out b = parityLabel i) (P.state r i)) :
    (∑ t ∈ Finset.range r, (Nat.clog 2 (width t + 1) : ℝ)) ≥
      (1 - 2 * Real.sqrt (ε * (1 - ε))) * initialWeight a / (2 * (Real.pi + 1)) :=
  OrderedAdversary.phase_adversary_lower P r ε hε hhalf out hs

open OracleDiagonal in
theorem witnessLayerMembership {labels marks : Nat} (q : Nat)
    (hlabels : labels ≤ 2 ^ q) (hmarks : marks ≤ 2 ^ (4 * q))
    (active : Fin labels → Prop) (z : Witnesses labels marks) (bg : OracleDiagonal.Oracle)
    (i : Fin labels) (j : Fin marks) :
    install q bg (witnessPayload q active z)
        (address q (binaryTranscript q i.val) (binaryTranscript (4 * q) j.val)) = true ↔
      Marked active z (i, j) :=
  OracleDiagonal.witnessPayload_answer q hlabels hmarks active z bg i j

open OracleDiagonal in
theorem oracleBranchesLengthLocality (bound : Nat) (branches : List (Word × Bool) → Prop)
    (hbound : ∀ br, branches br → ∀ pair ∈ br, pair.1.length ≤ bound) :
    LengthLocal bound (fun O => ∃ br, branches br ∧ ∀ pair ∈ br, O pair.1 = pair.2) :=
  OracleDiagonal.branch_check_length_local bound branches hbound

theorem hiddenBatchRootOfCapacity {r m : Nat} {capacity : ℝ} (hr : 0 < r)
    (hcapacity : 0 ≤ capacity) (h : capacity ≤ balancedCapacity r m) :
    (r : ℝ) * (capacity ^ (1 / (r : ℝ)) - 1) ≤ m :=
  hidden_batch_root_of_capacity hr hcapacity h

open WitnessBatchPlan Filter in
theorem orderedClassicalCapacityEventually {Tape : Type} [Fintype Tape]
    (prior : Tape → ℝ) (hprior : ∀ t, 0 ≤ prior t) (hmass : ∑ t, prior t = 1)
    (r m budget : Nat → Nat) (d : Nat)
    (plans : (q : Nat) → Tape → WitnessBatchPlan (2 ^ q - 1) (2 ^ (4 * q)) (r q) (m q))
    (hcost : ∀ᶠ q : Nat in atTop, m q ≤ 2 ^ q ∧
      (budget q : ℝ) ≤ (2 * (m q : ℝ) + 1) * ((q : ℝ) + 1) ^ d)
    (hbudget : ∀ q i t z,
      (((plans q t).tree.trace (fun w => w.answer (OrderedWitness.active i) z)).map
        WitnessQuestion.cost).sum ≤ budget q)
    (hsucc : ∀ q i, (2 / 3 : ℝ) ≤ ∑ t, prior t * ∑ z, uniformPrior _ z *
      correctness OrderedWitness.active (plans q t) z i) :
    ∀ᶠ q : Nat in atTop, (2 : ℝ) ^ q / 4 ≤ balancedCapacity (r q) (m q) :=
  ordered_classical_capacity_eventually prior hprior hmass r m budget d plans hcost hbudget hsucc

theorem orderedClassicalOneBatchLower {q m : Nat}
    (h : (2 : ℝ) ^ q / 4 ≤ balancedCapacity 1 m) : (2 : ℝ) ^ q / 4 ≤ (m : ℝ) + 1 :=
  ordered_classical_one_batch_lower h

theorem orderedClassicalRoundLower {q r m d : Nat} (hq : 4 ≤ q)
    (hm : m ≤ (q + 1) ^ d) (h : (2 : ℝ) ^ q / 4 ≤ balancedCapacity r m) :
    (Real.log 2 / (2 * ((d : ℝ) + 1))) * (q : ℝ) ≤
      (r : ℝ) * Real.log ((q : ℝ) + 1) :=
  ordered_classical_round_lower hq hm h

open WitnessBatchPlan OrderedWitness in
theorem classicalWitnessSearchRealization {a marks r m : Nat} (P : MonotoneBatchPlan (Fin (a + 1)) (· ≤ ·) r m) :
    ∃ Q : WitnessBatchPlan a marks r m,
      (∀ (i : Fin (a + 1)) (z : Witnesses a marks),
        Q.tree.eval (fun q => q.answer (active i) z) = P.eval i) ∧
      ∀ answer : WitnessQuestion a marks → Bool,
        ((Q.tree.trace answer).map WitnessQuestion.cost).sum ≤ m :=
  classical_search_realization P

open WitnessBatchPlan OrderedWitness in
theorem binaryClassicalWitnessUpper (q r marks : Nat) (hr : 0 < r) :
    let b := (2 : Nat) ^ ((q + r - 1) / r) - 1
    ∃ Q : WitnessBatchPlan (2 ^ q - 1) marks r (r * b),
      (∀ (i : Fin ((2 : Nat) ^ q - 1 + 1)) (z : Witnesses (2 ^ q - 1) marks),
        Q.tree.eval (fun w => w.answer (active i) z) = parityLabel i) ∧
      ∀ answer : WitnessQuestion (2 ^ q - 1) marks → Bool,
        ((Q.tree.trace answer).map WitnessQuestion.cost).sum ≤ r * b :=
  binary_classical_witness_upper q r marks hr

open WitnessBatchPlan in
theorem classicalHiddenRandomizedAttains (a marks r m : Nat) :
    let K := min a (balancedCapacity r m - 1)
    ∃ draws : Nat, 0 < draws ∧ ∃ plans : Fin draws → WitnessBatchPlan a marks r m,
      (∀ (i : Fin (a + 1)) (z : Witnesses a marks),
        (∑ d, uniformPrior _ d * correctness OrderedWitness.active (plans d) z i) = minimax a K) ∧
      ∀ d answer, (((plans d).tree.trace answer).map WitnessQuestion.cost).sum ≤ m :=
  classical_hidden_randomized_attains a marks r m

open WitnessBatchPlan in
theorem classicalHiddenOptimumCompare {a marks r m budget : Nat}
    (hmarks : 0 < marks) (hbudget : m ≤ budget) :
    let K := min a (balancedCapacity r m - 1)
    let δ := min 1 ((a : ℝ) * budget / marks)
    minimax a K ≤ classicalHiddenOptimum a marks r m budget ∧
      classicalHiddenOptimum a marks r m budget ≤ (1 - δ) * minimax a K + δ :=
  classical_hidden_optimum_compare hmarks hbudget

open OracleDiagonal in
theorem classicalHiddenLayerDiagonalization (family : TrialFamily) {Tape : Type} [Fintype Tape] (prior : Tape → ℝ)
    (hp : ∀ t, 0 ≤ prior t) (hn : ∑ t, prior t = 1)
    (rounds queries budget : Nat → Nat → Nat)
    (plans : ∀ m q, OracleDiagonal.Oracle → Tape →
      WitnessBatchPlan (2 ^ q - 1) (2 ^ (4 * q)) (rounds m q) (queries m q))
    (hbudget : ∀ m q bg i t z,
      (((plans m q bg t).tree.trace (fun question => question.answer (OrderedWitness.active i) z)).map
        WitnessQuestion.cost).sum ≤ budget m q)
    (hfaithful : ∀ m q bg i z,
      family.score m q (install q bg (witnessPayload q (OrderedWitness.active i) z)) =
        ∑ t, prior t * WitnessBatchPlan.correctness OrderedWitness.active (plans m q bg t) z i)
    (target : ℝ)
    (hsmall : ∀ m floor, ∃ q > floor,
      let a : Nat := 2 ^ q - 1
      let δ := min 1 ((a : ℝ) * budget m q / (2 ^ (4 * q) : Nat))
      let K := min a (balancedCapacity (rounds m q) (queries m q) - 1)
      (1 - δ) * WitnessBatchPlan.minimax a K + δ < target) :
    ∃ O : OracleDiagonal.Oracle, ∀ m floor, ∃ q ≥ floor, family.score m q O < target :=
  OracleDiagonal.classical_hidden_layer_diagonal family prior hp hn rounds queries budget plans hbudget hfaithful target hsmall

open WitnessBatchPlan in
theorem witnessMinimaxPositionBound (a k : Nat) (hk : k ≤ a) :
    minimax a k ≤ 1 / 2 + ((k + 1 : Nat) : ℝ) / (2 * (a + 1)) :=
  WitnessBatchPlan.minimax_le_position a k hk

open WitnessBatchPlan in
theorem hiddenWitnessBatchCapacity {labels marks a r m : Nat} {Tape : Type} [Fintype Tape]
    (prior : Tape → ℝ) (hp : ∀ t, 0 ≤ prior t) (hn : ∑ t, prior t = 1)
    (hmarks : 0 < marks) (active : Fin (a + 1) → Fin labels → Prop)
    (hm : ∀ {i j}, i ≤ j → ∀ e, active i e → active j e)
    (htop : ∀ e, active (Fin.last a) e)
    (plans : Tape → WitnessBatchPlan labels marks r m) (budget : Nat)
    (hbudget : ∀ i t z, (((plans t).tree.trace (fun q => q.answer (active i) z)).map
      WitnessQuestion.cost).sum ≤ budget)
    (p : ℝ)
    (hsucc : ∀ i, p ≤ ∑ t, prior t * ∑ z, uniformPrior _ z * correctness active (plans t) z i) :
    let δ := min 1 ((a : ℝ) * budget / marks)
    (2 * p - 1 - 2 * δ) * (a + 1) ≤ balancedCapacity r m :=
  WitnessBatchPlan.hidden_batch_capacity prior hp hn hmarks active hm htop plans budget hbudget p hsucc

theorem affineLineSampleCount {F I : Type} [Field F] [Fintype F] [Fintype I] [DecidableEq I]
    (x : I → F) (t : F) (ht : t ≠ 0) (event : (I → F) → Prop) :
    eventCount (I → F) (fun v => event (fun i => x i + t * v i)) =
      eventCount (I → F) event :=
  AffineSamples.line_sample_count x t ht event

theorem affineHashPairFiber {F : Type} [Field F] [Fintype F] (x y u v : F) (hxy : x ≠ y) :
    eventCount (F × F) (fun p => p.1 * x + p.2 = u ∧ p.1 * y + p.2 = v) = 1 :=
  AffineSamples.affine_pair_fiber x y u v hxy

theorem executableTilingIncidence {w d : Nat} (T : GridTiling.Instance w d)
    (m : GridTiling.Matching) (c : GridTiling.Cell w) :
    GridTiling.incidentAt T m c = GridTiling.incident T m c :=
  GridTiling.incidentAt_eq_incident T m c

theorem executableTilingKey {w d : Nat} (T : GridTiling.Instance w d)
    (m : GridTiling.Matching) (c : GridTiling.Cell w) :
    GridTiling.matchingKeyAt T m c = GridTiling.matchingKey T m c :=
  GridTiling.matchingKeyAt_eq_matchingKey T m c

theorem executableTilingOutput {w d : Nat} (T : GridTiling.Instance w d)
    (v : GridTiling.RecordBits w d) :
    GridTiling.outputAt T (Fintype.equivFin (GridTiling.Feature w)).symm
      (Fintype.equivFin (GridTiling.Check d)).symm v = GridTiling.output T v :=
  GridTiling.outputAt_eq T v

theorem compiledTilingSigns {w d : Nat} (layout : GridTiling.Layout w d) :
    (GridTiling.compileSigns layout).graph = GridTiling.graphIn layout :=
  GridTiling.compileSigns_graph layout

theorem compiledTilingRankThresholds {w d : Nat} (T : GridTiling.Instance w d) :
    let G := (GridTiling.compileSigns (GridTiling.standardLayout w d)).graph
    let out := GridTiling.compiledOutput T
    let k := 2 * (T.side * T.side)
    (RankAtLeast G out (topSystem (GridTiling.queryCount w d)) k ↔ GridTiling.FullTiling T) ∧
    (RankAtLeast (FinalOutput.graph G) FinalOutput.out (FinalOutput.actual out) k ↔ GridTiling.FullTiling T) :=
  GridTiling.compiled_thresholds T

theorem compiledTilingCertificateVerifier {w d : Nat} (T : GridTiling.Instance w d) :
    let k := 2 * (T.side * T.side)
    ((∃ v : Fin (k + 1) → GridTiling.RecordBits w d, GridTiling.checkStructural T v = true) ↔
      GridTiling.FullTiling T) ∧
    ((∃ v : Fin (k + 1) → Transcript (GridTiling.queryCount w d + 1), GridTiling.checkLastBit T v = true) ↔
      GridTiling.FullTiling T) :=
  GridTiling.compiled_verifier_thresholds T

theorem tilingLegalCircuit {w d : Nat} (T : GridTiling.Instance w d) (tile : Fin d) :
    (∀ v, (GridTiling.legalFormula T tile).eval v =
      GridTiling.legalAt T ⟨GridTiling.clockCell (ClockedLayout.clock v), tile⟩) ∧
    (GridTiling.legalFormula T tile).size ≤ 16 + 18 * w :=
  ⟨GridTiling.legalFormula_correct T tile, GridTiling.legalFormula_size T tile⟩

theorem compiledTilingOutputCircuit {w d : Nat} (T : GridTiling.Instance w d) :
    (∀ v, (GridTiling.outputFormula T).eval v = GridTiling.compiledOutput T v) ∧
    (GridTiling.outputFormula T).size ≤ 1 + d * (24 + 18 * w + GridTiling.queryCount w d * (35 + 25 * w)) ∧
    2 * (T.side * T.side) < 2 ^ (w + w + 2) :=
  ⟨GridTiling.outputFormula_correct T, GridTiling.outputFormula_size T, GridTiling.tilingThreshold_fits T⟩

theorem compiledTilingThresholdCircuit {w d : Nat} (T : GridTiling.Instance w d) :
    let k := 2 * (T.side * T.side)
    ((∃ v, (GridTiling.structuralRankFormula T (k := k)).eval v = true) ↔ GridTiling.FullTiling T) ∧
    ((∃ v, (GridTiling.lastBitRankFormula T (k := k)).eval v = true) ↔ GridTiling.FullTiling T) :=
  GridTiling.circuit_rank_thresholds T

theorem tilingConstantDepthOutput {w d : Nat} (T : GridTiling.Instance w d) :
    (∀ v, (GridTiling.Shallow.outputFormula T).eval v = GridTiling.compiledOutput T v) ∧
    (GridTiling.Shallow.outputFormula T).size ≤ GridTiling.Shallow.outputSizeBound w d ∧
    (GridTiling.Shallow.outputFormula T).depth ≤ 18 :=
  ⟨GridTiling.Shallow.output_correct T, GridTiling.Shallow.output_bounds T⟩

theorem tilingConstantDepthThresholds {w d : Nat} (T : GridTiling.Instance w d) :
    let G := (GridTiling.compileSigns (GridTiling.standardLayout w d)).graph
    let out := fun v => (GridTiling.Shallow.outputFormula T).eval v
    let k := 2 * (T.side * T.side)
    (RankAtLeast G out (topSystem (GridTiling.queryCount w d)) k ↔ GridTiling.FullTiling T) ∧
    (RankAtLeast (FinalOutput.graph G) FinalOutput.out (FinalOutput.actual out) k ↔ GridTiling.FullTiling T) :=
  GridTiling.Shallow.output_rank_thresholds T

theorem rankThresholdEncodingRoundTrip (I : ThresholdEncoding.Instance) :
    ThresholdEncoding.readInstance (ThresholdEncoding.encodeInstance I) = some I ∧
    (ThresholdEncoding.encodeInstance I).length ≤
      I.queries + 2 + 2 * (I.queries * I.queries) + (5 + I.queries) * I.formula.size + I.threshold.size :=
  ⟨ThresholdEncoding.readInstance_encode I, ThresholdEncoding.instance_length I⟩

theorem tilingBinaryReduction {w d : Nat} (T : GridTiling.Instance w d) (lastBit : Bool) :
    let q := GridTiling.queryCount w d
    (ThresholdEncoding.Language (GridTiling.encodedTiling T lastBit) ↔ GridTiling.FullTiling T) ∧
    (GridTiling.encodedTiling T lastBit).length ≤
      q + 2 + 2 * (q * q) + (5 + q) * GridTiling.Shallow.outputSizeBound w d + (w + w + 2) :=
  ⟨GridTiling.encodedTiling_correct T lastBit, GridTiling.encodedTiling_length T lastBit⟩

theorem encodedRankVerifier (input : List Bool) :
    (∃ witness, witness.length ≤ input.length * 2 ^ input.length ∧
      ThresholdEncoding.checkEncoding input witness = true) ↔ ThresholdEncoding.Language input :=
  ThresholdEncoding.checkEncoding_iff input

theorem tilingInputEncodingRoundTrip (I : GridTiling.TilingInput) :
    GridTiling.readTilingInput (GridTiling.encodeTilingInput I) = some I :=
  GridTiling.readTilingInput_encode I

theorem tilingEncodedLanguageReduction (lastBit : Bool) (bits : List Bool) :
    (ThresholdEncoding.Language (GridTiling.reduceTiling lastBit bits) ↔ GridTiling.TilingLanguage bits) ∧
    (GridTiling.reduceTiling lastBit bits).length ≤ GridTiling.encodedTilingSizeBound bits.length bits.length :=
  GridTiling.reduceTiling_correct lastBit bits

theorem booleanCircuitEvaluation {n : Nat} (C : BooleanCircuit n) (x : Transcript n) :
    C.Runs x (C.values x C.gateCount (Nat.le_refl _)) ∧
    ∀ v, C.Runs x v → v C.output = C.eval x := by
  refine ⟨C.values_run x, ?_⟩
  intro v hv
  exact congrFun (C.runs_unique x hv (C.values_run x)) C.output

theorem actualRankEncodingRoundTrip (I : ActualRankEncoding.Instance) :
    ActualRankEncoding.readInstance (ActualRankEncoding.encodeInstance I) = some I :=
  ActualRankEncoding.readInstance_encode I

theorem actualRankSystemTests (I : ActualRankEncoding.Instance) :
    (ActualRankEncoding.respectsBit I = true ↔ Respects I.signs.graph I.system) ∧
    (∀ v, ActualRankEncoding.certifiedBit I v = true ↔ Certified I.system v) :=
  ⟨ActualRankEncoding.respectsBit_correct I, ActualRankEncoding.certifiedBit_correct I⟩

theorem encodedActualRankVerifier (input : List Bool) :
    (∃ witness, witness.length ≤ input.length * 2 ^ input.length ∧
      ActualRankEncoding.checkEncoding input witness = true) ↔ ActualRankEncoding.Language input :=
  ActualRankEncoding.checkEncoding_iff input

theorem tilingActualRankEncodingReduction (bits : List Bool) :
    (ActualRankEncoding.Language (GridTiling.reduceTilingActual bits) ↔ GridTiling.TilingLanguage bits) ∧
    (GridTiling.reduceTilingActual bits).length ≤ 6 * GridTiling.encodedTilingSizeBound bits.length bits.length :=
  GridTiling.reduceTilingActual_correct bits

theorem rankFormulaParserConsumes {n fuel : Nat} {bits suffix : List Bool} {p : UnboundedFormula (Fin n)}
    (h : ThresholdEncoding.readFormula n fuel bits = some (p, suffix)) :
    bits = ThresholdEncoding.encodeFormula p ++ suffix ∧ p.size + suffix.length < bits.length :=
  ⟨ThresholdEncoding.readFormula_prefix h, ThresholdEncoding.readFormula_size h⟩

theorem actualRankDecodedCircuitNodes {bits : List Bool} {I : ActualRankEncoding.Instance}
    (h : ActualRankEncoding.readInstance bits = some I) :
    I.queries + I.outputCircuit.formulaNodes +
      ((List.finRange I.queries).map fun i => (I.localCircuit i).formulaNodes).sum ≤ bits.length :=
  ActualRankEncoding.readInstance_nodes h

theorem booleanCircuitEvaluationWork {n : Nat} (C : BooleanCircuit n) (x : Transcript n) :
    (C.evalWithWork x).1 = C.eval x ∧ (C.evalWithWork x).2 ≤ 3 * C.formulaNodes :=
  ⟨C.evalWithWork_correct x, C.evalWithWork_bound x⟩

theorem encodedActualRankWorkBound (input witness : List Bool) :
    (ActualRankEncoding.checkEncodingWithWork input witness).1 = ActualRankEncoding.checkEncoding input witness ∧
    (ActualRankEncoding.checkEncodingWithWork input witness).2 ≤
      20 * (input.length + 1) ^ 2 * 2 ^ (input.length + input.length) :=
  ⟨ActualRankEncoding.checkEncodingWithWork_result input witness,
    (ActualRankEncoding.checkEncodingWithWork_bound input witness).trans
      (ActualRankEncoding.verifierBudget_exponential input.length)⟩

theorem wordSuccessorCircuit {α : Type} {n : Nat} (a b : Fin n → BoolFormula α) (cost : Nat)
    (ha : ∀ i, (a i).size ≤ cost) (hb : ∀ i, (b i).size ≤ cost) :
    (∀ x, (BoolFormula.wordSuccessor a b).eval x = true ↔
      binaryValue (fun i => (a i).eval x) + 1 = binaryValue (fun i => (b i).eval x)) ∧
    (BoolFormula.wordSuccessor a b).size ≤ 1 + n * (10 + 4 * cost + 2 * n * (cost + 2)) :=
  ⟨BoolFormula.wordSuccessor_correct a b, BoolFormula.wordSuccessor_size a b cost ha hb⟩

open QuantumQuery in
theorem quantumFixedRoundTotalLower {a r : Nat} {width : Nat → Nat} {γ : ℝ}
    (hγ : 0 < γ) (hr : 0 < r)
    (h : Achieves (thresholdAnswer (a := a)) parityLabel width r (1 / 2 + γ)) :
    (r : ℝ) * ((((a : ℝ) + 1) / 2) ^ (1 / (r : ℝ)) /
      (16 * (r : ℝ) ^ 2 / γ ^ 2 + 1) - 1) <
      ∑ t ∈ Finset.range r, (width t : ℝ) :=
  QuantumQuery.fixed_round_budget_lower hγ hr h

open QuantumQuery in
theorem quantumFixedRoundPowerLower {a r : Nat} {width : Nat → Nat} {γ : ℝ}
    (hγ : 0 < γ) (hr : 0 < r)
    (h : Achieves (thresholdAnswer (a := a)) parityLabel width r (1 / 2 + γ))
    (hsize : 2 * (2 * (16 * (r : ℝ) ^ 2 / γ ^ 2 + 1)) ^ r ≤ (a : ℝ) + 1) :
    (r : ℝ) * ((((a : ℝ) + 1) / 2) ^ (1 / (r : ℝ))) /
      (2 * (16 * (r : ℝ) ^ 2 / γ ^ 2 + 1)) < ∑ t ∈ Finset.range r, (width t : ℝ) :=
  QuantumQuery.fixed_round_power_lower hγ hr h hsize

open OrderedAdversary in
theorem orderedPhaseRoundBudgetLower {B : Type} [Fintype B] {a r : Nat} {width : Nat → Nat}
    (P : PhasePlan B a width) (hr : 0 < r) (ε : ℝ)
    (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2) (out : B → Bool)
    (hs : ∀ i, 1 - ε ≤ eventProbability (fun b => out b = parityLabel i) (P.state r i)) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * initialWeight a / (4 * (Real.pi + 1)) ≤
      (r : ℝ) * Real.logb 2 (1 + (∑ t ∈ Finset.range r, (width t : ℝ)) / (r : ℝ)) :=
  OrderedAdversary.phase_round_budget_lower P hr ε hε hhalf out hs

open OrderedAdversary in
theorem orderedAdversaryInitialLogError (a : Nat) :
    |initialWeight a - Real.log ((a : ℝ) + 1)| ≤ 3 :=
  OrderedAdversary.initial_weight_log_error a

open OrderedAdversary in
theorem orderedPhasePolynomialBudgetLower {B : Type} [Fintype B]
    {a r q d : Nat} {width : Nat → Nat} (P : PhasePlan B a width) (hr : 0 < r) (ε : ℝ)
    (hε : 0 ≤ ε) (hhalf : ε < 1 / 2) (out : B → Bool)
    (hs : ∀ i, 1 - ε ≤ eventProbability (fun b => out b = parityLabel i) (P.state r i))
    (hq : 2 ≤ q) (hqlog : 6 ≤ (q : ℝ) * Real.log 2)
    (hsize : 2 ^ q ≤ a + 1) (hm : (∑ t ∈ Finset.range r, width t) ≤ q ^ d) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * ((q : ℝ) * Real.log 2) /
      (8 * (Real.pi + 1) * ((d : ℝ) + 1) * Real.logb 2 q) ≤ (r : ℝ) :=
  OrderedAdversary.phase_polynomial_budget_round_lower P hr ε hε hhalf out hs hq hqlog hsize hm

open QuantumQuery in
theorem quantumFixedRoundMixtureLower {a r : Nat} {width : Nat → Nat} {γ : ℝ}
    {Ω B : Type} [Fintype Ω] [Fintype B]
    (P : Ω → Plan (Fin (a + 2)) B width) (prior : Ω → ℝ)
    (hp : ∀ z, 0 ≤ prior z) (hprior : ∑ z, prior z = 1)
    (hγ : 0 < γ) (hr : 0 < r)
    (success : ∀ i, 1 / 2 + γ ≤ ∑ z, prior z *
      eventProbability (fun b => (P z).output b = parityLabel i) ((P z).state r (thresholdAnswer i))) :
    a + 1 < 2 * (∏ t ∈ Finset.range r, intervalParts r (width t) γ) :=
  QuantumQuery.fixed_round_mixture_lower P prior hp hprior hγ hr success

open QuantumQuery in
theorem hiddenQuantumIntervalLower {B : Type} [Fintype B] {a marks : Nat}
    (schedule : WitnessSchedule B a marks)
    (direct : Nat → Bool) (hdir : schedule.DirectStages direct) (out : B → Bool)
    (r : Nat) (hr : 0 < r) (hmarks : 0 < marks) (γ : ℝ) (hγ : 0 < γ)
    (hs : ∀ i, (1 / 2 + γ) + schedule.replacementLoss r ≤
      ∑ z, uniformPrior _ z * schedule.orderedSuccess r out i z) :
    a + 1 < 2 * (∏ t ∈ Finset.range r, intervalParts r (schedule.paidWidth direct t) γ) :=
  WitnessSchedule.hidden_quantum_interval_lower schedule direct hdir out r hr hmarks γ hγ hs

open OracleDiagonal in
theorem orderedLayerSearchTrace (lo q : Nat) (answer : Nat → Bool) :
    ((rankSearch lo q).trace answer).length = q ∧
      ∀ cut ∈ (rankSearch lo q).trace answer, lo < cut ∧ cut < lo + 2 ^ q :=
  OracleDiagonal.rankSearch_trace lo q answer

open OracleDiagonal in
theorem encodedOrderedLayerLabel (q : Nat) (bg : Oracle) (i : Fin ((2 ^ q - 1) + 1))
    (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))) :
    orderedLayerLabel q (install q bg (witnessPayload q (OrderedWitness.active i) z)) = parityLabel i :=
  OracleDiagonal.orderedLayerLabel_installed q bg i z

open OracleDiagonal in
theorem rawLayerQueryCompiler (q : Nat) (bg : Oracle) :
    ∃ compile : LayerQuery → WitnessQuestion (2 ^ q - 1) (2 ^ (4 * q)),
      (∀ Q, (compile Q).cost ≤ Q.budget) ∧
      (∀ Q (active : Fin (2 ^ q - 1) → Prop) (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))),
        (compile Q).answer active z = Q.answer (install q bg (witnessPayload q active z))) ∧
      (∀ w (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))) (i : Fin ((2 ^ q - 1) + 1)),
        (compile (.member w)).monotoneAnswer (· ≤ ·) OrderedWitness.active i z =
        (compile (.member w)).monotoneAnswer (· ≤ ·) OrderedWitness.active 0 z) :=
  ⟨LayerQuery.compile q bg, LayerQuery.compile_cost q bg, LayerQuery.compile_answer q bg,
    LayerQuery.compile_member_independent q bg⟩

open OracleDiagonal in
theorem quantumLayerScoreLocality {B : Type} [Fintype B] (trial : LayerTrial B) (q : Nat) :
    LengthLocal (max trial.clock (6 * q + 1)) (trial.score q) :=
  LayerTrial.score_local trial q

open OracleDiagonal QuantumQuery in
theorem clockedQuantumLayerSeparation (Basis : Nat → Nat → Type) [∀ m q, Fintype (Basis m q)]
    (trials : ∀ m q, LayerTrial (Basis m q)) (target γ : ℝ) (hγ : 0 < γ)
    (hsmall : ∀ m floor, ∃ q > floor,
      0 < (trials m q).stages ∧ (1 / 2 + γ) + (trials m q).replacementLoss q ≤ target ∧
      2 * (∏ t ∈ Finset.range (trials m q).stages,
        intervalParts (trials m q).stages ((trials m q).paidWidth t) γ) ≤ 2 ^ q) :
    ∃ O : Oracle, ∀ m floor, ∃ q ≥ floor, (trials m q).score q O < target :=
  OracleDiagonal.clocked_quantum_layer_separation Basis trials target γ hγ hsmall

open OracleDiagonal in
theorem polynomialSingleBatchLayerSeparation (Basis : Nat → Nat → Type) [∀ m q, Fintype (Basis m q)]
    (trials : ∀ m q, LayerTrial (Basis m q))
    (hbudget : ∀ m, ∃ d : Nat, ∃ threshold : Nat, ∀ q ≥ threshold,
      (trials m q).stages ≤ (q + 1) ^ d ∧
      (∀ t < (trials m q).stages,
        ((trials m q).batch t).width ≤ (q + 1) ^ d ∧ ((trials m q).batch t).budget ≤ (q + 1) ^ d))
    (hsingle : ∀ m q, ∃ pos < (trials m q).stages,
      ∀ t < (trials m q).stages, t ≠ pos → (trials m q).paidWidth t = 0) :
    ∃ O : Oracle, ∀ m floor, ∃ q ≥ floor, (trials m q).score q O < 2 / 3 :=
  OracleDiagonal.polynomial_single_batch_layer_separation Basis trials hbudget hsingle

open QuantumQuery OrderedAdversary in
theorem orderedBitBatchProgress {a : Nat} {width : Nat → Nat} {B : Type} [Fintype B]
    (P : Plan (Fin (a + 2)) B width) (t : Nat) :
    progressOf (fun i => P.state t (thresholdAnswer i)) -
      progressOf (fun i => P.state (t + 1) (thresholdAnswer i)) ≤
        2 * (Real.pi + 1) * Nat.clog 2 (width t + 1) :=
  OrderedAdversary.bit_batch_progress P t

open QuantumQuery OrderedAdversary in
theorem orderedBitMixtureAdversaryLower {Ω B : Type} [Fintype Ω] [Fintype B]
    {a r : Nat} {width : Nat → Nat}
    (P : Ω → Plan (Fin (a + 2)) B width) (prior : Ω → ℝ) (hp : ∀ z, 0 ≤ prior z)
    (hprior : ∑ z, prior z = 1) (ε : ℝ) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hs : ∀ i, 1 - ε ≤ ∑ z, prior z *
      eventProbability (fun b => (P z).output b = parityLabel i) ((P z).state r (thresholdAnswer i))) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * initialWeight a / (2 * (Real.pi + 1)) ≤
      ∑ t ∈ Finset.range r, (Nat.clog 2 (width t + 1) : ℝ) :=
  OrderedAdversary.bit_mixture_adversary_lower P prior hp hprior ε hε hhalf hs

open QuantumQuery OrderedAdversary in
theorem orderedBitMixtureRoundBudgetLower {Ω B : Type} [Fintype Ω] [Fintype B]
    {a r : Nat} {width : Nat → Nat} (P : Ω → Plan (Fin (a + 2)) B width) (hr : 0 < r)
    (prior : Ω → ℝ) (hp : ∀ z, 0 ≤ prior z) (hprior : ∑ z, prior z = 1)
    (ε : ℝ) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hs : ∀ i, 1 - ε ≤ ∑ z, prior z *
      eventProbability (fun b => (P z).output b = parityLabel i) ((P z).state r (thresholdAnswer i))) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * initialWeight a / (4 * (Real.pi + 1)) ≤
      (r : ℝ) * Real.logb 2 (1 + (∑ t ∈ Finset.range r, (width t : ℝ)) / (r : ℝ)) :=
  OrderedAdversary.bit_mixture_round_budget_lower P hr prior hp hprior ε hε hhalf hs

theorem conditionalWeightedWitnessMismatch {labels marks : Nat} {S : Type}
    {le : S → S → Prop} (hrefl : ∀ F, le F F) {active : S → Fin labels → Prop}
    (hm : ∀ {F H}, le F H → ∀ i, active F i → active H i)
    (F : S) (z₀ : Witnesses labels marks)
    (prior : ObservedWitnesses (active F) z₀ → ℝ) (hp : ∀ z, 0 ≤ prior z)
    (collision : ℝ) (hn : 0 ≤ collision)
    (hcollision : ∀ a, weightedEventMass prior (fun z => NewlyMarked (active F) z.val a) ≤ collision)
    (q : WitnessQuestion labels marks) :
    weightedEventMass prior (fun z => q.answer (active F) z₀ ≠ q.monotoneAnswer le active F z.val) ≤
      (q.cost : ℝ) * collision :=
  witness_mismatch_weighted hrefl hm F z₀ prior hp collision hn hcollision q

theorem conditionalWeightedWitnessBatch {labels marks k : Nat} {S Addr Work : Type}
    [Fintype (BatchBasis Addr Work k)]
    {le : S → S → Prop} (hrefl : ∀ F, le F F) {active : S → Fin labels → Prop}
    (hm : ∀ {F H}, le F H → ∀ j, active F j → active H j) (F : S)
    (z₀ : Witnesses labels marks)
    (prior : ObservedWitnesses (active F) z₀ → ℝ) (hp : ∀ z, 0 ≤ prior z)
    (hmass : ∑ z, prior z = 1) (collision : ℝ) (hc : 0 ≤ collision)
    (hcollision : ∀ a, weightedEventMass prior (fun z => NewlyMarked (active F) z.val a) ≤ collision)
    (question : Addr → WitnessQuestion labels marks) (budget : Nat) (hbudget : ∀ a, (question a).cost ≤ budget)
    (x : EuclideanSpace ℂ (BatchBasis Addr Work k)) (hx : ‖x‖ = 1) :
    let original := fun a => (question a).answer (active F) z₀
    let simulate := fun (z : ObservedWitnesses (active F) z₀) a => (question a).monotoneAnswer le active F z.val
    ∑ z, prior z * dist (basisPermutation (batchPermutation original) x)
        (basisPermutation (batchPermutation (simulate z)) x) ≤ 2 * Real.sqrt (k * (budget : ℝ) * collision) :=
  observed_witness_batch_dist_weighted hrefl hm F z₀ prior hp hmass collision hc hcollision question budget hbudget x hx

open WitnessSchedule in
theorem conditionalWeightedQuantumEvent {B S : Type} [Fintype B] {labels marks : Nat} (schedule : WitnessSchedule B labels marks)
    {le : S → S → Prop} (hrefl : ∀ F, le F F) {active : S → Fin labels → Prop}
    (hm : ∀ {F H}, le F H → ∀ j, active F j → active H j) (F : S) (hmarks : 0 < marks)
    (prior : Witnesses labels marks → ℝ) (hp : ∀ z, 0 ≤ prior z) (hmass : ∑ z, prior z = 1)
    (collision : ℝ) (hc : 0 ≤ collision) (hcollision : ObservationCollisionBound prior (active F) collision)
    (r : Nat) (event : B → Prop) :
    let x := runPrefix (schedule.original (active F)) (fun _ => schedule.initial) r
    let y := runPrefix (schedule.simulate le active F) (fun _ => schedule.initial) r
    |(∑ z, prior z * eventProbability event (x z)) - (∑ z, prior z * eventProbability event (y z))| ≤
      min 1 (∑ i ∈ Finset.range r, 2 * Real.sqrt
        ((schedule.batch i).width * ((schedule.batch i).budget : ℝ) * collision)) :=
  event_error_of_collision schedule hrefl hm F hmarks prior hp hmass collision hc hcollision r event

open WitnessBatchPlan in
theorem classicalHiddenOneQueryError {q budget : Nat} (hq : 0 < q) (hb : 1 ≤ budget) :
    let a := (2 : Nat) ^ q - 1
    let score := classicalHiddenOptimum a (2 ^ (4 * q)) 1 1 budget
    1 / (2 * (a : ℝ)) ≤ score - 1 / 2 ∧
      score - 1 / 2 ≤ 1 / (2 * (a : ℝ)) + (budget : ℝ) / ((2 : ℝ) ^ q) ^ 3 :=
  classical_hidden_one_query_error hq hb

open Filter WitnessBatchPlan in
theorem classicalHiddenOneQueryAdvantage (budget : Nat → Nat)
    (hb : ∀ q, 1 ≤ budget q)
    (hbudget : ∃ d : Nat, ∀ᶠ q : Nat in atTop, (budget q : ℝ) ≤ ((q : ℝ) + 1) ^ d) :
    ∀ᶠ q : Nat in atTop,
      let score := classicalHiddenOptimum (2 ^ q - 1) (2 ^ (4 * q)) 1 1 (budget q)
      (1 / 2 : ℝ) / (2 : ℝ) ^ q ≤ score - 1 / 2 ∧ score - 1 / 2 ≤ 2 / (2 : ℝ) ^ q :=
  classical_hidden_one_query_advantage budget hb hbudget

open Filter WitnessBatchPlan in
theorem hiddenOneQueryAdvantageRatio (width : Nat → Nat → Nat)
    (r tests directBudget budget : Nat → Nat)
    (hwidth : ∀ q, QuantumQuery.positiveWidths (width q) (r q) = [1])
    (htests : ∀ q, 1 ≤ tests q) (hbudget : ∀ q, 1 ≤ budget q)
    (hquantum : ∃ d : Nat, ∀ᶠ q : Nat in atTop,
      (tests q : ℝ) ≤ ((q : ℝ) + 1) ^ d ∧ (directBudget q : ℝ) ≤ ((q : ℝ) + 1) ^ d)
    (hclassical : ∃ d : Nat, ∀ᶠ q : Nat in atTop, (budget q : ℝ) ≤ ((q : ℝ) + 1) ^ d) :
    ∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧ ∀ᶠ q : Nat in atTop,
      let qAdv := OrderedWitness.hiddenOptimum (2 ^ q - 1) (2 ^ (4 * q)) (width q)
        (r q) (tests q) (directBudget q) - 1 / 2
      let cAdv := classicalHiddenOptimum (2 ^ q - 1) (2 ^ (4 * q)) 1 1 (budget q) - 1 / 2
      lower * (q : ℝ) ≤ qAdv / cAdv ∧ qAdv / cAdv ≤ upper * (q : ℝ) :=
  hidden_one_query_advantage_ratio width r tests directBudget budget hwidth htests hbudget hquantum hclassical

open OrderedWitness QuantumQuery in
theorem hiddenExactSingleBatchLower {a marks r m tests directBudget : Nat}
    {width : Nat → Nat} (ha : a % 2 = 1) (hmarks : 0 < marks)
    (hwidth : positiveWidths width r = if m = 0 then [] else [m])
    (hloss : hiddenReplacementLoss marks width r tests directBudget < 1 / (4 * (a : ℝ) ^ 2))
    (h : HiddenAchieves a marks width r tests directBudget 1) :
    (a + 1) / 2 ≤ m :=
  hidden_exact_single_batch_lower ha hmarks hwidth hloss h

open Filter OrderedWitness QuantumQuery in
theorem binaryHiddenExactSingleBatchEventually (d : Nat) :
    ∀ᶠ q : Nat in atTop, ∀ (r m tests directBudget : Nat) (width : Nat → Nat),
      positiveWidths width r = (if m = 0 then [] else [m]) →
      (tests : ℝ) ≤ ((q : ℝ) + 1) ^ d →
      (directBudget : ℝ) ≤ ((m : ℝ) + 1) * ((q : ℝ) + 1) ^ d →
      HiddenAchieves (2 ^ q - 1) (2 ^ (8 * q)) width r tests directBudget 1 →
      2 ^ (q - 1) ≤ m :=
  binary_hidden_exact_single_batch_eventually d

open WitnessSchedule OrderedGramSDP in
theorem orderedWitnessMinimaxTransfer {B : Type} [Fintype B] {a marks : Nat} (schedule : WitnessSchedule B a marks)
    (direct : Nat → Bool) (hdir : schedule.DirectStages direct) (out : B → Bool)
    (r : Nat) (hmarks : 0 < marks) (p : ℝ)
    (post : Nat → (EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B))
    (hpost : ∀ t x, post t x = schedule.post t x)
    (hs : ∀ i : Fin (a + 1), p ≤ ∑ z, uniformPrior _ z * schedule.orderedSuccess r out i z) :
    LinearBitAchieves a (schedule.paidWidth direct) r (p - schedule.replacementLoss r) :=
  WitnessSchedule.ordered_minimax_transfer schedule direct hdir out r hmarks p post hpost hs

open OrderedWitness OrderedGramSDP in
theorem hiddenAchievesOfLinearBit {a marks r tests directBudget : Nat} {width : Nat → Nat} {p : ℝ} (htests : 1 ≤ tests)
    (h : LinearBitAchieves a width r p) : HiddenAchieves a marks width r tests directBudget p :=
  OrderedWitness.hidden_achieves_of_linear_bit htests h

open OrderedWitness OrderedGramSDP in
theorem linearBitAchievesOfHidden {a marks r tests directBudget : Nat} {width : Nat → Nat} {p : ℝ} (hmarks : 0 < marks)
    (h : HiddenAchieves a marks width r tests directBudget p) :
    LinearBitAchieves a width r (p - hiddenReplacementLoss marks width r tests directBudget) :=
  OrderedWitness.linear_bit_achieves_of_hidden hmarks h

open QuantumQuery WitnessSchedule OrderedGramSDP in
theorem posetWitnessMinimaxTransfer {B S : Type} [Fintype B] [PartialOrder S] {labels marks : Nat} [Fintype S] [OrderBot S]
    (g : S → Bool) (active : S → Fin labels → Prop)
    (hm : ∀ ⦃F H⦄, F ≤ H → ∀ i, active F i → active H i)
    (schedule : WitnessSchedule B labels marks) (direct : Nat → Bool) (out : B → Bool)
    (r : Nat) (hmarks : 0 < marks) (p : ℝ)
    (hdir : ∀ t < r, direct t = true → ∀ u,
      ∃ addr, (schedule.batch t).question u = WitnessQuestion.member addr)
    (post : Nat → (EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B))
    (hpost : ∀ t x, post t x = schedule.post t x)
    (hs : ∀ F : S, p ≤ ∑ z, uniformPrior _ z *
      eventProbability (fun b => out b = g F)
        (runPrefix (schedule.original (active F)) (fun _ => schedule.initial) r z)) :
    LinearBitAchieves (posetAlternationDegree g) (schedule.paidWidth direct) r
      (p - schedule.replacementLoss r) :=
  WitnessSchedule.poset_minimax_transfer g active hm schedule direct out r hmarks p hdir post hpost hs

open OrderedWitness QuantumQuery PhaseGram in
theorem hiddenOneQueryCosecantError {q r tests directBudget : Nat} {width : Nat → Nat}
    (hq : 0 < q) (hwidth : positiveWidths width r = [1]) (htests : 1 ≤ tests) :
    let a := (2 : Nat) ^ q - 1
    let best := hiddenOptimum a (2 ^ (4 * q)) width r tests directBudget
    0 ≤ best - oneQueryCosecantScore a ∧
      best - oneQueryCosecantScore a ≤ 2 * (Real.sqrt tests + directBudget) / ((2 : ℝ) ^ q) ^ 2 :=
  hidden_one_query_cosecant_error hq hwidth htests

open OrderedWitness QuantumQuery in
theorem hiddenOneQueryLogError {q r tests directBudget : Nat} {width : Nat → Nat}
    (hq : 0 < q) (hwidth : positiveWidths width r = [1]) (htests : 1 ≤ tests) :
    let a := (2 : Nat) ^ q - 1
    let L := (2 : ℝ) ^ q
    let best := hiddenOptimum a (2 ^ (4 * q)) width r tests directBudget
    |best - 1 / 2 - (2 / Real.pi * Real.log 2) * ((q : ℝ) / L)| ≤
      (Real.pi / 6 + 10 / Real.pi) / L + 2 * (Real.sqrt tests + directBudget) / L ^ 2 :=
  hidden_one_query_log_error hq hwidth htests

open Filter OrderedWitness QuantumQuery in
theorem hiddenOneQueryWeakAdvantage (width : Nat → Nat → Nat)
    (r tests directBudget : Nat → Nat)
    (hwidth : ∀ q, positiveWidths (width q) (r q) = [1]) (htests : ∀ q, 1 ≤ tests q)
    (hpoly : ∃ d : Nat, ∀ᶠ q : Nat in atTop,
      (tests q : ℝ) ≤ ((q : ℝ) + 1) ^ d ∧ (directBudget q : ℝ) ≤ ((q : ℝ) + 1) ^ d) :
    ∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧ ∀ᶠ q : Nat in atTop,
      let best := hiddenOptimum (2 ^ q - 1) (2 ^ (4 * q)) (width q) (r q) (tests q) (directBudget q)
      lower * ((q : ℝ) / (2 : ℝ) ^ q) ≤ best - 1 / 2 ∧
        best - 1 / 2 ≤ upper * ((q : ℝ) / (2 : ℝ) ^ q) :=
  hidden_one_query_weak_advantage width r tests directBudget hwidth htests hpoly

open QuantumQuery OrderedWitness OrderedGramSDP in
theorem hiddenWitnessOptimumCompareCompact {a marks r tests directBudget : Nat}
    {width : Nat → Nat} (hmarks : 0 < marks) (htests : 1 ≤ tests) :
    ∃ abstractBest : ℝ,
      (∀ q, LinearBitAchieves a (widthFromList (positiveWidths width r))
        (positiveWidths width r).length q ↔ q ≤ abstractBest) ∧
      abstractBest ≤ hiddenOptimum a marks width r tests directBudget ∧
      hiddenOptimum a marks width r tests directBudget ≤
        min 1 (abstractBest + hiddenReplacementLoss marks width r tests directBudget) :=
  hidden_optimum_compare_compact hmarks htests

open OrderedWitness OrderedGramSDP in
theorem hiddenWitnessOptimumCompare {a marks r tests directBudget : Nat} {width : Nat → Nat}
    (hmarks : 0 < marks) (htests : 1 ≤ tests) :
    ∃ abstractBest : ℝ, (∀ q, LinearBitAchieves a width r q ↔ q ≤ abstractBest) ∧
      abstractBest ≤ hiddenOptimum a marks width r tests directBudget ∧
      hiddenOptimum a marks width r tests directBudget ≤
        min 1 (abstractBest + hiddenReplacementLoss marks width r tests directBudget) :=
  OrderedWitness.hidden_optimum_compare hmarks htests

open WitnessSchedule in
theorem hiddenQuantumAdversaryLower {B : Type} [Fintype B] {a marks : Nat}
    (schedule : WitnessSchedule B a marks)
    (direct : Nat → Bool) (hdir : schedule.DirectStages direct) (out : B → Bool)
    (r : Nat) (hmarks : 0 < marks) (ε : ℝ) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hs : ∀ i, (1 - ε) + schedule.replacementLoss r ≤
      ∑ z, uniformPrior _ z * schedule.orderedSuccess r out i z) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * OrderedAdversary.initialWeight a / (2 * (Real.pi + 1)) ≤
      ∑ t ∈ Finset.range r, (Nat.clog 2 (schedule.paidWidth direct t + 1) : ℝ) :=
  WitnessSchedule.hidden_quantum_adversary_lower schedule direct hdir out r hmarks ε hε hhalf hs

open OracleDiagonal in
theorem clockedQuantumAdversarySeparation
    (Basis : Nat → Nat → Type) [∀ m q, Fintype (Basis m q)]
    (trials : ∀ m q, LayerTrial (Basis m q)) (target ε : ℝ) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hsmall : ∀ m floor, ∃ q > floor,
      (1 - ε) + (trials m q).replacementLoss q ≤ target ∧
      (∑ t ∈ Finset.range (trials m q).stages, (Nat.clog 2 ((trials m q).paidWidth t + 1) : ℝ)) <
        (1 - 2 * Real.sqrt (ε * (1 - ε))) * OrderedAdversary.initialWeight (2 ^ q - 1) /
          (2 * (Real.pi + 1))) :
    ∃ O : Oracle, ∀ m floor, ∃ q ≥ floor, (trials m q).score q O < target :=
  OracleDiagonal.clocked_quantum_adversary_separation Basis trials target ε hε hhalf hsmall

open OracleDiagonal in
theorem growingRoundRandomizedLayerSeparation
    (Seed : Nat → Nat → Type) [∀ m q, Fintype (Seed m q)]
    (Basis : ∀ m q, Seed m q → Type) [∀ m q s, Fintype (Basis m q s)]
    (trials : ∀ m q s, LayerTrial (Basis m q s)) (prior : ∀ m q, Seed m q → ℝ)
    (hp : ∀ m q s, 0 ≤ prior m q s) (hprior : ∀ m q, ∑ s, prior m q s = 1)
    (hbudget : ∀ m, ∃ d : Nat, ∃ threshold : Nat, ∀ q ≥ threshold,
      ∀ s, (trials m q s).stages ≤ (q + 1) ^ d ∧
      ∀ t < (trials m q s).stages,
        ((trials m q s).batch t).width ≤ (q + 1) ^ d ∧ ((trials m q s).batch t).budget ≤ (q + 1) ^ d)
    (hrounds : ∀ m (δ : ℝ), 0 < δ → ∃ threshold : Nat, ∀ q ≥ threshold,
      (∑ s, prior m q s * ((trials m q s).paidRounds : ℝ)) * Real.log ((q : ℝ) + 1) ≤ δ * (q : ℝ)) :
    ∃ O : Oracle, ∀ m floor, ∃ q ≥ floor, mixedTrialScore (prior m q) (trials m q) q O < 2 / 3 :=
  growing_round_randomized_layer_separation Seed Basis trials prior hp hprior hbudget hrounds

open OracleDiagonal in
theorem growingRoundLayerSeparation (Basis : Nat → Nat → Type) [∀ m q, Fintype (Basis m q)]
    (trials : ∀ m q, LayerTrial (Basis m q))
    (hbudget : ∀ m, ∃ d : Nat, ∃ threshold : Nat, ∀ q ≥ threshold,
      (trials m q).stages ≤ (q + 1) ^ d ∧
      (∀ t < (trials m q).stages,
        ((trials m q).batch t).width ≤ (q + 1) ^ d ∧ ((trials m q).batch t).budget ≤ (q + 1) ^ d))
    (hrounds : ∀ m (δ : ℝ), 0 < δ → ∃ threshold : Nat, ∀ q ≥ threshold,
      ((trials m q).paidRounds : ℝ) * Real.log ((q : ℝ) + 1) ≤ δ * (q : ℝ)) :
    ∃ O : Oracle, ∀ m floor, ∃ q ≥ floor, (trials m q).score q O < 2 / 3 :=
  OracleDiagonal.growing_round_layer_separation Basis trials hbudget hrounds

open OracleDiagonal in
theorem orderedLayerThresholdVerifier (q cut : Nat) (O : Oracle) :
    (layerThresholdQuery q cut).budget = 1 ∧ (layerThresholdQuery q cut).clock = 6 * q + 1 ∧
      (layerThresholdQuery q cut).answer O = layerThreshold q cut O :=
  ⟨rfl, rfl, OracleDiagonal.layerThresholdQuery_correct q cut O⟩

open ThresholdEncoding in
theorem rankUnaryParserWork (bits : List Bool) :
    (readUnaryWithWork bits).1 = readUnary bits ∧
    (readUnaryWithWork bits).2 + ((readUnaryWithWork bits).1.map (·.2.length)).getD 0 = bits.length :=
  ThresholdEncoding.unary_parser_work bits

open ThresholdEncoding in
theorem rankFormulaParserWork (n fuel : Nat) (bits : List Bool) :
    (readFormulaWithWork n fuel bits).1 = readFormula n fuel bits ∧
    (readFormulaWithWork n fuel bits).2 ≤ 2 * bits.length + 4 :=
  ThresholdEncoding.formula_parser_work n fuel bits

open ThresholdEncoding in
theorem rankBinaryFieldHorner (bits : List Bool) : readNatStream bits = readNat bits :=
  ThresholdEncoding.readNatStream_correct bits

open ActualRankEncoding in
theorem rankCircuitParserWork (n : Nat) (bits : List Bool) :
    (readCircuitWithWork n bits).1 = readCircuit n bits ∧
    (readCircuitWithWork n bits).2 ≤ 8 * (bits.length + 1) ^ 2 :=
  ActualRankEncoding.circuit_parser_work n bits

open ActualRankEncoding in
theorem actualRankInstanceParserWork (bits : List Bool) :
    (readInstanceWithWork bits).1 = readInstance bits ∧
    (readInstanceWithWork bits).2 ≤ 24 * (bits.length + 1) ^ 3 :=
  ActualRankEncoding.instance_parser_work bits

open ActualRankEncoding in
theorem actualRankParserAndVerifierWork (input witness : List Bool) :
    (checkEncodingWithParserWork input witness).1 = checkEncoding input witness ∧
    (checkEncodingWithParserWork input witness).2 ≤
      24 * (input.length + 1) ^ 3 + 20 * (input.length + 1) ^ 2 * 2 ^ (input.length + input.length) :=
  ActualRankEncoding.encoded_parser_and_verifier_work input witness

open ActualRankEncoding in
theorem encodedActualRankCertificateWithParserWork (input : List Bool) :
    (∃ witness, witness.length ≤ input.length * 2 ^ input.length ∧
      (checkEncodingWithParserWork input witness).1 = true ∧
      (checkEncodingWithParserWork input witness).2 ≤ 2 ^ (4 * input.length + 6)) ↔ Language input :=
  ActualRankEncoding.encoded_certificate_with_parser_work input

open ThresholdEncoding Turing StateTransition in
theorem rankUnaryParserTM (bits : List Bool) :
    Nonempty (EvalsToInTime unaryParserTM.step (initList unaryParserTM bits)
      (some (unaryParserFinal bits 0)) (bits.length + 1)) ∧
    unaryParserTM.step (unaryParserFinal bits 0) = none ∧
    unaryParserResult (unaryParserFinal bits 0) = readUnary bits :=
  ThresholdEncoding.unary_parser_finishes bits

open ThresholdEncoding Turing StateTransition in
theorem rankBitLookupTM (bits : List Bool) (index : Nat) (token : Option Bool) :
    Nonempty (EvalsToInTime bitLookupTM.step
      (unaryParserConfig (some ()) token bits (List.replicate index true))
      (some (bitLookupFinal bits index)) (index + 1)) :=
  ThresholdEncoding.bit_lookup_run bits index token

open CircuitEvalTM Turing StateTransition in
theorem compiledCircuitPreservesGateValues {n : Nat} (C : BooleanCircuit n) (x : Transcript n) :
    Nonempty (EvalsToInTime machine.step (circuitStart C x) (some (circuitFinal C x))
      (circuitTime C)) ∧ machine.step (circuitFinal C x) = none :=
  CircuitEvalTM.run_circuit C x

open CircuitEvalTM Turing in
theorem compiledCircuitTMOutput {n : Nat} (C : BooleanCircuit n) (x : Transcript n) :
    Nonempty (TM2OutputsInTime machine (encodedCircuit C x) (some [C.eval x])
      (2 * n + circuitTime C + (n + C.gateCount))) :=
  CircuitEvalTM.circuit_machine_outputs C x

open CircuitEvalTM in
theorem compiledCircuitTokenLength {n : Nat} (C : BooleanCircuit n) (x : Transcript n) :
    (encodedCircuit C x).length ≤ 2 * n + (n + C.gateCount + 2) * (3 * C.formulaNodes + 1) +
      C.gateCount + (n + C.gateCount) :=
  CircuitEvalTM.encoded_circuit_length C x

open CircuitEvalTM Turing in
theorem compiledCircuitTMQuadratic {n : Nat} (C : BooleanCircuit n) (x : Transcript n) :
    Nonempty (TM2OutputsInTime machine (encodedCircuit C x) (some [C.eval x])
      (16 * ((encodedCircuit C x).length + 1) ^ 2)) :=
  CircuitEvalTM.circuit_machine_quadratic C x

open CircuitEvalTM StateTransition in
theorem compiledCircuitTMFragment {n : Nat} (C : BooleanCircuit n) (x : Transcript n)
    (program : List Token) (results : List Bool) :
    Nonempty (EvalsToInTime machine.step (ready (encodedCircuit C x ++ program) [] results)
      (some (ready program [] (C.eval x :: results))) (2 * n + (circuitTime C - 1) + (n + C.gateCount))) :=
  CircuitEvalTM.execute_encoded_circuit C x program results

open CircuitEvalTM Turing in
theorem compiledCircuitTMBatch (jobs : List Invocation) :
    Nonempty (TM2OutputsInTime machine (jobs.flatMap Invocation.code)
      (some (jobs.map Invocation.value).reverse) ((jobs.map Invocation.time).sum + 1)) :=
  CircuitEvalTM.circuit_machine_batch jobs

open FormulaCompilerTM Turing StateTransition in
theorem rawRankFormulaCompilerTM {n : Nat} (p : UnboundedFormula (Fin n)) (suffix : List Bool) :
    Nonempty (EvalsToInTime machine.step (initList machine (formulaInput p suffix))
      (some (formulaFinal p suffix)) (n + 1 + (2 * n + 4) * (ThresholdEncoding.encodeFormula p).length + 1)) ∧
    machine.step (formulaFinal p suffix) = none :=
  FormulaCompilerTM.compile_formula_from_input p suffix

open FormulaCompilerTM StateTransition in
theorem decodedRankFormulaCompilerTM {n fuel : Nat} {bits suffix : List Bool} {p : UnboundedFormula (Fin n)}
    (h : ThresholdEncoding.readFormula n fuel bits = some (p, suffix)) :
    Nonempty (EvalsToInTime machine.step (formulaStart (n := n) bits)
      (some (formulaFinal p suffix)) ((2 * n + 4) * bits.length + 1)) ∧
    machine.step (formulaFinal p suffix) = none :=
  FormulaCompilerTM.compile_decoded_formula h

open FormulaCompilerTM StateTransition in
theorem rawRankCircuitCompilerTM {n : Nat} (C : BooleanCircuit n) (suffix : List Bool) :
    Nonempty (EvalsToInTime machine.step (circuitStart n (ActualRankEncoding.encodeCircuit C ++ suffix))
      (some (circuitFinal C suffix)) (circuitCompileBudget n (ActualRankEncoding.encodeCircuit C).length)) ∧
    machine.step (circuitFinal C suffix) = none :=
  FormulaCompilerTM.compile_circuit_prefix C suffix

open FormulaCompilerTM StateTransition in
theorem decodedRankCircuitCompilerTM {n : Nat} {bits suffix : List Bool} {C : BooleanCircuit n}
    (h : ActualRankEncoding.readCircuit n bits = some (C, suffix)) :
    Nonempty (EvalsToInTime machine.step (circuitStart n bits)
      (some (circuitFinal C suffix)) (circuitCompileBudget n bits.length)) ∧
    machine.step (circuitFinal C suffix) = none :=
  FormulaCompilerTM.compile_decoded_circuit h

open FormulaCompilerTM StateTransition in
theorem compiledRankCircuitPipeline {n : Nat} {bits suffix : List Bool} {C : BooleanCircuit n}
    (h : ActualRankEncoding.readCircuit n bits = some (C, suffix)) (x : Transcript n) :
    ∃ compiled : Cfg,
      Nonempty (EvalsToInTime machine.step (circuitStart n bits) (some compiled)
        (circuitCompileBudget n bits.length)) ∧
      machine.step compiled = none ∧ compiled.stk .source = suffix ∧
      Nonempty (EvalsToInTime CircuitEvalTM.machine.step
        (CircuitEvalTM.ready (compiled.stk .program) (CircuitEvalTM.wireStore x) [])
        (some (CircuitEvalTM.circuitFinal C x)) (CircuitEvalTM.circuitTime C)) :=
  FormulaCompilerTM.compiled_circuit_pipeline h x

open RawCircuitTM Turing StateTransition in
theorem decodedRankCircuitSingleMachine {n : Nat} {bits suffix : List Bool} {C : BooleanCircuit n}
    (h : ActualRankEncoding.readCircuit n bits = some (C, suffix)) (x : Transcript n) :
    Nonempty (EvalsToInTime machine.step (initList machine (input x bits))
      (some (result suffix (C.eval x))) (timeBound C bits.length)) ∧
    machine.step (result suffix (C.eval x)) = none :=
  RawCircuitTM.decode_and_evaluate h x

open RawCircuitTM Turing in
theorem rawRankCircuitSingleMachine {n : Nat} (C : BooleanCircuit n) (x : Transcript n) :
    Nonempty (TM2OutputsInTime machine (input x (ActualRankEncoding.encodeCircuit C))
      (some [C.eval x]) (timeBound C (ActualRankEncoding.encodeCircuit C).length)) :=
  RawCircuitTM.raw_circuit_outputs C x

open RawCircuitTM Turing StateTransition in
theorem decodedRankCircuitSingleMachineQuadratic {n : Nat} {bits suffix : List Bool} {C : BooleanCircuit n}
    (h : ActualRankEncoding.readCircuit n bits = some (C, suffix)) (x : Transcript n) :
    Nonempty (EvalsToInTime machine.step (initList machine (input x bits))
      (some (result suffix (C.eval x))) (32 * ((input x bits).length + 1) ^ 2)) ∧
    machine.step (result suffix (C.eval x)) = none :=
  RawCircuitTM.decode_and_evaluate_quadratic h x

open RawCircuitTM Turing in
theorem rawRankCircuitSingleMachineQuadratic {n : Nat} (C : BooleanCircuit n) (x : Transcript n) :
    Nonempty (TM2OutputsInTime machine (input x (ActualRankEncoding.encodeCircuit C))
      (some [C.eval x]) (32 * ((input x (ActualRankEncoding.encodeCircuit C)).length + 1) ^ 2)) :=
  RawCircuitTM.raw_circuit_quadratic C x

open RankHeaderTM Turing StateTransition in
theorem rankHeaderPrefixTM {bits : List Bool} {h : Header} (hr : readHeader bits = some h) :
    Nonempty (EvalsToInTime machine.step (initList machine bits) (some (headerFinal h)) (headerTime h.queries)) ∧
    h.queries + 1 + 2 * (h.queries * h.queries) ≤ bits.length :=
  RankHeaderTM.read_header_success hr

open RankHeaderTM Turing StateTransition in
theorem rankHeaderRejectTM {bits : List Bool} (hr : readHeader bits = none) :
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine bits) (some c) (7 * (bits.length + 1))) ∧
      machine.step c = none ∧ result c = none :=
  RankHeaderTM.read_header_reject hr

open RankHeaderTM Turing StateTransition in
theorem rankHeaderReadTM (bits : List Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine bits) (some c) (7 * (bits.length + 1))) ∧
      machine.step c = none ∧ result c = readHeader bits :=
  RankHeaderTM.read_header_tm bits

open RankHeaderTM in
theorem rankHeaderDecoder (bits : List Bool) :
    readWithHeader bits = ActualRankEncoding.readInstance bits :=
  RankHeaderTM.read_with_header_eq bits

open RankInstanceTM Turing StateTransition in
theorem rankInstanceHeaderBodyCompilation (bits : List Bool) (I : ActualRankEncoding.Instance) (signs thresholdBits : List Bool)
    (h : RankHeaderTM.readHeader bits = some ⟨I.queries, signs,
      ActualRankEncoding.encodeFields (fun i => ActualRankEncoding.encodeCircuit (I.localCircuit i)) ++
        ActualRankEncoding.encodeCircuit I.outputCircuit ++ thresholdBits⟩) :
    Nonempty (EvalsToInTime machine.step (initList machine bits)
      (some (final I signs thresholdBits)) (instanceTime I)) ∧ machine.step (final I signs thresholdBits) = none :=
  RankInstanceTM.compile_header_body bits I signs thresholdBits h

open RankInstanceTM Turing StateTransition in
theorem rankInstanceCompile {bits : List Bool} {I : ActualRankEncoding.Instance}
    (h : ActualRankEncoding.readInstance bits = some I) :
    ∃ signs thresholdBits,
      ThresholdEncoding.readSigns I.queries signs = I.signs ∧
      ThresholdEncoding.readNat thresholdBits = I.threshold ∧
      Nonempty (EvalsToInTime machine.step (initList machine bits)
        (some (final I signs thresholdBits)) (instanceTime I)) ∧
      machine.step (final I signs thresholdBits) = none :=
  RankInstanceTM.compile_decoded_instance h

open RankInstanceTM Turing StateTransition in
theorem rankInstanceCompileCubic {bits : List Bool} {I : ActualRankEncoding.Instance}
    (h : ActualRankEncoding.readInstance bits = some I) :
    ∃ signs thresholdBits,
      ThresholdEncoding.readSigns I.queries signs = I.signs ∧
      ThresholdEncoding.readNat thresholdBits = I.threshold ∧
      Nonempty (EvalsToInTime machine.step (initList machine bits)
        (some (final I signs thresholdBits)) (80 * (bits.length + 1) ^ 3)) ∧
      machine.step (final I signs thresholdBits) = none :=
  RankInstanceTM.compile_decoded_instance_cubic h

open RankInstanceTM Turing StateTransition in
theorem rankInstanceRejectBadHeader {bits : List Bool} (h : RankHeaderTM.readHeader bits = none) :
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine bits) (some c) (7 * (bits.length + 1) + 1)) ∧
      machine.step c = none ∧ (show Register from c.var).accepted = false :=
  RankInstanceTM.reject_bad_header h

open RankWitnessLengthTM StateTransition in
theorem rankWitnessLengthTM (n : Nat) (threshold witness : List Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start n threshold witness) (some c)
        (timeBound n threshold.length witness.length)) ∧
      machine.step c = none ∧ accepted c = decide (fits n threshold witness) ∧
      (accepted c = true → witnessTape c = witness) :=
  RankWitnessLengthTM.witness_length_tm n threshold witness

open RankWitnessLengthTM StateTransition in
theorem rankWitnessGuardTM {n : Nat} (threshold witness : List Bool) (G : CertificateVerifier.Signs n) (out legal : Transcript n → Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start n threshold witness) (some c)
        (timeBound n threshold.length witness.length)) ∧
      machine.step c = none ∧
      ThresholdEncoding.checkWitness (ThresholdEncoding.readNat threshold) G out legal witness =
        (accepted c && CertificateVerifier.check (k := ThresholdEncoding.readNat threshold) G out legal
          (ThresholdEncoding.readTable witness)) ∧
      (accepted c = true → witnessTape c = witness) :=
  RankWitnessLengthTM.witness_guard_tm threshold witness G out legal

open RankWitnessLengthTM in
theorem rankWitnessLengthClockExp {n t w L : Nat} (hn : n ≤ L) (ht : t ≤ L) (hw : w ≤ L * 2 ^ L) :
    timeBound n t w ≤ 2 ^ (3 * L + 4) :=
  RankWitnessLengthTM.witness_clock_exp hn ht hw

open RankPairTM StateTransition in
theorem rankCertificatePairTM {n : Nat} (bits : List Bool) (h : 2 * (n * n) ≤ bits.length) (x y : Transcript n) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start bits x y) (some c) (timeBound n)) ∧
      machine.step c = none ∧
      accepted c = CertificateVerifier.pairTest (ThresholdEncoding.readSigns n bits) x y ∧
      signTape c = bits.drop (2 * (n * n)) :=
  RankPairTM.run_raw_pair bits h x y

open FormulaCompilerTM StateTransition in
theorem rawRankCircuitRejectTM {n : Nat} {bits : List Bool} (h : ActualRankEncoding.readCircuit n bits = none) :
    ∃ s : Stacks, Nonempty (EvalsToInTime machine.step (circuitStart n bits)
      (some (config none clear s)) (circuitParseBudget n bits.length)) :=
  FormulaCompilerTM.reject_decoded_circuit h

open RankInstanceTM Turing StateTransition in
theorem rankInstanceTotalTM (bits : List Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine bits) (some c) (80 * (bits.length + 1) ^ 3)) ∧
      machine.step c = none ∧ (show Register from c.var).accepted = (ActualRankEncoding.readInstance bits).isSome :=
  RankInstanceTM.compile_instance_total bits

open RankRowTM StateTransition in
theorem rankCertificateRowTM (I : ActualRankEncoding.Instance) (x : Transcript I.queries) :
    Nonempty (EvalsToInTime machine.step
      (start (RankInstanceTM.instanceCode I) (List.ofFn x))
      (some (final (RankInstanceTM.instanceCode I) (List.ofFn x) (ActualRankEncoding.certifiedBit I x)
        (I.outputCircuit.eval x))) (timeBound I)) ∧
    machine.step (final (RankInstanceTM.instanceCode I) (List.ofFn x) (ActualRankEncoding.certifiedBit I x)
      (I.outputCircuit.eval x)) = none ∧
    timeBound I ≤ 18 * (I.queries + (RankInstanceTM.instanceCode I).length + 1) ^ 2 :=
  ⟨(RankRowTM.run_row I x).1, (RankRowTM.run_row I x).2, RankRowTM.timeBound_quadratic I⟩

open RankRowTM Turing StateTransition in
theorem decodedRankCertificateRowTM {bits : List Bool} {I : ActualRankEncoding.Instance}
    (hd : ActualRankEncoding.readInstance bits = some I) (x : Transcript I.queries) :
    ∃ signs threshold,
      Nonempty (EvalsToInTime RankInstanceTM.machine.step (initList RankInstanceTM.machine bits)
        (some (RankInstanceTM.final I signs threshold)) (80 * (bits.length + 1) ^ 3)) ∧
      Nonempty (EvalsToInTime machine.step
        (start ((RankInstanceTM.final I signs threshold).stk .output) (List.ofFn x))
        (some (final ((RankInstanceTM.final I signs threshold).stk .output) (List.ofFn x)
          (ActualRankEncoding.certifiedBit I x) (I.outputCircuit.eval x)))
        (18 * (81 * (bits.length + 1) ^ 3) ^ 2)) :=
  RankRowTM.run_decoded_row hd x

open RankRowsTM StateTransition in
theorem rankCertificateRowsTM (I : ActualRankEncoding.Instance) (k : Nat) (bits : List Bool)
    (hk : k < 2 ^ I.queries) (hlen : bits.length = (k + 1) * I.queries) :
    ∃ c, Nonempty (EvalsToInTime machine.step
      (start I.queries (RankInstanceTM.instanceCode I) bits) (some c) (timeBound I (k + 1))) ∧
      machine.step c = none ∧
      accepted c = rowTest I.outputCircuit.eval (ActualRankEncoding.certifiedBit I) (k := k)
        (ThresholdEncoding.readTable bits) ∧
      witnessTape c = bits ∧ programTape c = RankInstanceTM.instanceCode I :=
  RankRowsTM.run_raw_rows I k bits hk hlen

open RankRowsTM in
theorem rankCertificateRowsClock {input : List Bool} {I : ActualRankEncoding.Instance}
    (hd : ActualRankEncoding.readInstance input = some I) {k : Nat} (hk : k < 2 ^ I.queries) :
    timeBound I (k + 1) ≤ 2 ^ (7 * input.length + 18) :=
  RankRowsTM.decoded_rows_clock hd hk

theorem rankCertificateCheckSplit {n k : Nat} (G : CertificateVerifier.Signs n) (out legal : Transcript n → Bool)
    (v : Fin (k + 1) → Transcript n) :
    CertificateVerifier.check G out legal v =
      (RankRowsTM.rowTest out legal v && (List.finRange (k + 1)).all fun i => (List.finRange (k + 1)).all fun j =>
        CertificateVerifier.implies (decide (i < j)) (CertificateVerifier.pairTest G (v i) (v j))) :=
  RankRowsTM.check_split G out legal v

open RankPairsTM StateTransition in
theorem rankCertificatePairsTM {n : Nat} (k : Nat) (signs bits : List Bool)
    (hSigns : signs.length = 2 * (n * n)) (hk : k < 2 ^ n) (hbits : bits.length = (k + 1) * n) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start n signs bits) (some c) (timeBound n (k + 1))) ∧
      machine.step c = none ∧
      accepted c = chronologicalTest (ThresholdEncoding.readSigns n signs)
        (ThresholdEncoding.readTable (rows := k + 1) bits) ∧
      witnessTape c = bits ∧ signTape c = signs :=
  RankPairsTM.run_raw_pairs k signs bits hSigns hk hbits

open RankPairsTM in
theorem rankCertificatePairsClock {input : List Bool} {I : ActualRankEncoding.Instance}
    (hd : ActualRankEncoding.readInstance input = some I) {k : Nat} (hk : k < 2 ^ I.queries) :
    timeBound I.queries (k + 1) ≤ 2 ^ (4 * input.length + 7) :=
  RankPairsTM.decoded_pairs_clock hd hk

open RankPairsTM StateTransition in
theorem rankCertificateContentsTM (I : ActualRankEncoding.Instance) (signs bits : List Bool)
    (hSigns : signs.length = 2 * (I.queries * I.queries))
    (hs : ThresholdEncoding.readSigns I.queries signs = I.signs)
    (hk : I.threshold < 2 ^ I.queries) (hlen : bits.length = (I.threshold + 1) * I.queries) :
    ∃ rows pairs,
      Nonempty (EvalsToInTime RankRowsTM.machine.step
        (RankRowsTM.start I.queries (RankInstanceTM.instanceCode I) bits) (some rows)
        (RankRowsTM.timeBound I (I.threshold + 1))) ∧
      RankRowsTM.machine.step rows = none ∧
      Nonempty (EvalsToInTime machine.step (start I.queries signs (RankRowsTM.witnessTape rows))
        (some pairs) (timeBound I.queries (I.threshold + 1))) ∧
      machine.step pairs = none ∧
      (RankRowsTM.accepted rows && accepted pairs) =
        ThresholdEncoding.checkWitness I.threshold I.signs I.outputCircuit.eval
          (ActualRankEncoding.certifiedBit I) bits ∧
      witnessTape pairs = bits ∧ signTape pairs = signs :=
  RankPairsTM.run_certificate_contents I signs bits hSigns hs hk hlen

theorem rankCoordinateSignEquivalence (I : ActualRankEncoding.Instance) :
    RankSign.allCoordinates I = ActualRankEncoding.respectsBit I :=
  RankSign.allCoordinates_eq I

open RankCoordinateTM StateTransition in
theorem rankCoordinateSignTM {n : Nat} (C : BooleanCircuit n) (j : Fin n) (positive negative : Bool) :
    ∃ c, Nonempty (EvalsToInTime (machine positive negative).step
      (start (RankInstanceTM.fieldCode C) positive negative (assignment (zeroTranscript n) j)) (some c)
        (2 ^ (n - 1) * iterationTime C)) ∧
      (machine positive negative).step c = none ∧
      accepted c = RankSign.scanCoordinate C j positive negative ∧
      assignmentTape c = assignment (zeroTranscript n) j ∧ fieldTape c = RankInstanceTM.fieldCode C :=
  RankCoordinateTM.run_coordinate C j positive negative

open RankSignRowTM StateTransition in
theorem rankLocalSignRowTM (I : ActualRankEncoding.Instance) (i : Fin I.queries) (positive negative : List Bool)
    (hp : positive.length = I.queries * I.queries) (hq : negative.length = I.queries * I.queries)
    (hs : ThresholdEncoding.readSigns I.queries (positive ++ negative) = I.signs) :
    let C := I.localCircuit i
    let field := RankInstanceTM.fieldCode C
    let offset := i.val * I.queries
    let verdict := (List.finRange i.val).all fun j =>
      RankSign.scanCoordinate C j (I.signs.positive i j) (I.signs.negative i j)
    Nonempty (EvalsToInTime machine.step
      (start i.val field (positive.drop offset) (negative.drop offset))
      (some (final i.val field (positive.drop (offset + i.val)) (negative.drop (offset + i.val)) verdict))
      (rowTime C)) :=
  RankSignRowTM.run_raw_row I i positive negative hp hq hs

theorem rankLocalSignClocks {input : List Bool} {I : ActualRankEncoding.Instance}
    (hd : ActualRankEncoding.readInstance input = some I) :
    ((List.finRange I.queries).map (fun i => RankSignRowTM.rowTime (I.localCircuit i))).sum ≤
      2 ^ (10 * input.length + 25) :=
  RankSignRowTM.decoded_row_clocks hd

open RankSignInstanceTM StateTransition in
theorem rankInstanceSignTM (I : ActualRankEncoding.Instance) (signs : List Bool)
    (length : signs.length = 2 * (I.queries * I.queries))
    (hSigns : ThresholdEncoding.readSigns I.queries signs = I.signs) :
    Nonempty (EvalsToInTime machine.step (start I.queries (RankInstanceTM.instanceCode I) signs)
      (some (final I (ActualRankEncoding.respectsBit I))) (timeBound I)) :=
  RankSignInstanceTM.run_instance I signs length hSigns

open RankSignInstanceTM StateTransition Turing in
theorem rankDecodedSignsTM {input : List Bool} {I : ActualRankEncoding.Instance}
    (hd : ActualRankEncoding.readInstance input = some I) :
    ∃ signs threshold,
      Nonempty (EvalsToInTime RankInstanceTM.machine.step (initList RankInstanceTM.machine input)
        (some (RankInstanceTM.final I signs threshold)) (80 * (input.length + 1) ^ 3)) ∧
      Nonempty (EvalsToInTime machine.step
        (start I.queries ((RankInstanceTM.final I signs threshold).stk .output)
          ((RankInstanceTM.final I signs threshold).stk (.header .signs)))
        (some (final I (ActualRankEncoding.respectsBit I))) (2 ^ (10 * input.length + 26))) :=
  RankSignInstanceTM.run_decoded_signs hd

open RankVerifierTM StateTransition Turing in
theorem rankSingleVerifierTM (input witness : List Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine (pack input witness)) (some c)
        (timeBound input.length witness.length)) ∧
      machine.step c = none ∧ accepted c = ActualRankEncoding.checkEncoding input witness :=
  RankVerifierTM.run_verifier input witness

open RankVerifierTM StateTransition Turing in
theorem rankExponentialWitnessTM (input : List Bool) :
    ActualRankEncoding.Language input ↔
      ∃ witness c, witness.length ≤ input.length * 2 ^ input.length ∧
        Nonempty (EvalsToInTime machine.step (initList machine (pack input witness))
          (some c) (2 ^ (10 * input.length + 29))) ∧
        machine.step c = none ∧ accepted c = true :=
  RankVerifierTM.language_witness input

open RankVerifierTape StateTransition Turing in
theorem rankSingleTapeVerifier :
    ∃ C : Nat, ∀ input witness : List Bool, witness.length ≤ input.length * 2 ^ input.length →
      ∃ b, Nonempty (EvalsToInTime (TM1.step program) (initial input witness) (some b)
          (2 ^ (20 * input.length + C))) ∧
        TM1.step program b = none ∧ accepted b = ActualRankEncoding.checkEncoding input witness :=
  RankVerifierTape.single_tape_verifier

open RankVerifierTape StateTransition Turing in
theorem rankSingleTapeExponentialWitness :
    ∃ C : Nat, ∀ input : List Bool, ActualRankEncoding.Language input ↔
      ∃ witness b, witness.length ≤ input.length * 2 ^ input.length ∧
        Nonempty (EvalsToInTime (TM1.step program) (initial input witness) (some b)
          (2 ^ (20 * input.length + C))) ∧
        TM1.step program b = none ∧ accepted b = true :=
  RankVerifierTape.language_single_tape

theorem globalRankExpansionCorrect (input : List Bool) :
    (ActualRankEncoding.Language (GlobalRankEncoding.expand input) ↔ GlobalRankEncoding.Language input) ∧
      (GlobalRankEncoding.expand input).length ≤ GlobalRankEncoding.lengthBound input.length :=
  ⟨GlobalRankEncoding.expand_correct input, GlobalRankEncoding.expand_length input⟩

open GlobalRankExpandTM StateTransition Turing in
theorem globalRankExpansionTM (input : List Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine input) (some c) (timeBound input.length)) ∧
      machine.step c = none ∧ result c = GlobalRankEncoding.expand input ∧
      c.var.accepted = (RankHeaderTM.readHeader input).isSome :=
  GlobalRankExpandTM.run_expand input

open RankVerifierTM StateTransition Turing in
theorem globalRankVerifierTM (input witness : List Bool) :
    ∃ c, Nonempty (EvalsToInTime globalMachine.step (initList globalMachine (pack input witness)) (some c)
        (globalTimeBound input.length (GlobalRankEncoding.expand input).length witness.length)) ∧
      globalMachine.step c = none ∧ accepted c = GlobalRankEncoding.checkEncoding input witness :=
  RankVerifierTM.run_global_verifier input witness

open RankVerifierTM StateTransition Turing in
theorem globalRankExponentialWitnessTM (input : List Bool) :
    GlobalRankEncoding.Language input ↔
      ∃ witness c, witness.length ≤ GlobalRankEncoding.lengthBound input.length *
          2 ^ GlobalRankEncoding.lengthBound input.length ∧
        Nonempty (EvalsToInTime globalMachine.step (initList globalMachine (pack input witness))
          (some c) (2 ^ (50 * input.length + 30))) ∧ globalMachine.step c = none ∧ accepted c = true :=
  RankVerifierTM.global_language_witness input

open RankVerifierTape StateTransition Turing in
theorem globalRankSingleTapeVerifier :
    ∃ C : Nat, ∀ input witness : List Bool,
      witness.length ≤ GlobalRankEncoding.lengthBound input.length * 2 ^ GlobalRankEncoding.lengthBound input.length →
        ∃ b, Nonempty (EvalsToInTime (TM1.step program) (globalInitial input witness) (some b)
            (2 ^ (100 * input.length + C))) ∧
          TM1.step program b = none ∧ accepted b = GlobalRankEncoding.checkEncoding input witness :=
  RankVerifierTape.global_single_tape_verifier

open GlobalRankEncoding StateTransition in
theorem globalRankThresholdMachine {input : List Bool} {I : Instance} (h : readInstance input = some I) :
    let answer (word : List Bool) := @decide (Language word) (Classical.propDecidable _)
    ∃ c, Nonempty (EvalsToInTime (RankBisectionTM.step answer) (RankBisectionTM.start (thresholdWord I 0) I.queries)
      (some c) (12 * (input.length + 1) * (2 * input.length + 2))) ∧
      RankBisectionTM.step answer c = none ∧ (c.stk .output).length = I.queries ∧
      IsRank I.signs.graph I.outputCircuit.eval (topSystem I.queries) (ThresholdEncoding.readNat (c.stk .output)) :=
  GlobalRankEncoding.thresholdMachine_exact h

open ActualRankEncoding StateTransition in
theorem actualRankThresholdMachine {input : List Bool} {I : Instance} (h : readInstance input = some I) :
    let answer (word : List Bool) := @decide (Language word) (Classical.propDecidable _)
    ∃ c, Nonempty (EvalsToInTime (RankBisectionTM.step answer) (RankBisectionTM.start (thresholdWord I 0) I.queries)
      (some c) (12 * (input.length + 1) * (2 * input.length + 2))) ∧
      RankBisectionTM.step answer c = none ∧ (c.stk .output).length = I.queries ∧
      (Respects I.signs.graph I.system →
        IsRank I.signs.graph I.outputCircuit.eval I.system (ThresholdEncoding.readNat (c.stk .output))) ∧
      (¬ Respects I.signs.graph I.system → ThresholdEncoding.readNat (c.stk .output) = 0) :=
  ActualRankEncoding.thresholdMachine_exact h

open GlobalRankEncoding in
theorem globalRankThresholdSearch {input : List Bool} {I : Instance}
    (h : readInstance input = some I) :
    let answer (word : List Bool) := @decide (Language word) (Classical.propDecidable _)
    let P := exactValueProgram input
    IsRank I.signs.graph I.outputCircuit.eval (topSystem I.queries) (P.eval answer) ∧
      (P.eval answer).size ≤ I.queries ∧
      (P.trace answer).length = I.queries ∧ I.queries ≤ input.length ∧
      ∀ word ∈ P.trace answer, word.length ≤ input.length + I.queries :=
  GlobalRankEncoding.exactValueProgram_spec h

open GlobalRankEncoding in
theorem globalRankDecisionFromValue {input : List Bool} {I : Instance} (h : readInstance input = some I) :
    let answer (word : List Bool) := @decide (Language word) (Classical.propDecidable _)
    Language input ↔ I.threshold ≤ (exactValueProgram input).eval answer :=
  GlobalRankEncoding.language_iff_exactValue h

open ActualRankEncoding in
theorem actualRankThresholdSearch {input : List Bool} {I : Instance}
    (h : readInstance input = some I) :
    let answer (word : List Bool) := @decide (Language word) (Classical.propDecidable _)
    let P := exactValueProgram input
    (Respects I.signs.graph I.system → IsRank I.signs.graph I.outputCircuit.eval I.system (P.eval answer)) ∧
      (¬ Respects I.signs.graph I.system → P.eval answer = 0) ∧
      (P.eval answer).size ≤ I.queries ∧
      (P.trace answer).length = I.queries ∧ I.queries ≤ input.length ∧
      ∀ word ∈ P.trace answer, word.length ≤ input.length + I.queries :=
  ActualRankEncoding.exactValueProgram_spec h

open ActualRankEncoding in
theorem actualRankDecisionFromValue {input : List Bool} {I : Instance} (h : readInstance input = some I)
    (valid : Respects I.signs.graph I.system) :
    let answer (word : List Bool) := @decide (Language word) (Classical.propDecidable _)
    Language input ↔ I.threshold ≤ (exactValueProgram input).eval answer :=
  ActualRankEncoding.language_iff_exactValue h valid

open RankVerifierTape StateTransition Turing in
theorem globalRankSingleTapeExponentialWitness :
    ∃ C : Nat, ∀ input : List Bool, GlobalRankEncoding.Language input ↔
      ∃ witness b, witness.length ≤ GlobalRankEncoding.lengthBound input.length * 2 ^ GlobalRankEncoding.lengthBound input.length ∧
        Nonempty (EvalsToInTime (TM1.step program) (globalInitial input witness) (some b) (2 ^ (100 * input.length + C))) ∧
        TM1.step program b = none ∧ accepted b = true :=
  RankVerifierTape.global_language_single_tape

theorem tilingGlobalRankEncodingReduction (bits : List Bool) :
    (GlobalRankEncoding.Language (GridTiling.reduceTilingGlobal bits) ↔ GridTiling.TilingLanguage bits) ∧
      (GridTiling.reduceTilingGlobal bits).length ≤ 2 * GridTiling.encodedTilingSizeBound bits.length bits.length :=
  GridTiling.reduceTilingGlobal_correct bits

theorem tilingGlobalOutputLength (bits : List Bool) :
    (GridTiling.reduceTilingGlobal bits).length ≤ 2500 * (bits.length + 1) ^ 7 :=
  GridTiling.global_output_length_polynomial bits

open GridTiling.TilingInputTM StateTransition Turing in
theorem tilingInputMachine (bits : List Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine bits) (some c) (timeBound bits.length)) ∧
      machine.step c = none ∧ result c = read bits ∧
      (result c).bind Fields.toInput = GridTiling.readTilingInput bits ∧
      ∀ f, read bits = some f → c = final f := by
  obtain ⟨c, run, halt, result_eq, final_eq⟩ := run_input bits
  exact ⟨c, run, halt, result_eq, result_eq ▸ read_refines bits, final_eq⟩

open GridTiling.TilingSideTM in
theorem tilingSidePredecessor (bits : List Bool) :
    ThresholdEncoding.readNat (predecessorWord bits) = ThresholdEncoding.readNat bits - 1 ∧
      (predecessorWord bits).length = (ThresholdEncoding.readNat bits).size :=
  NPOracle.GridTiling.TilingSideTM.predecessorWord_spec bits

open GridTiling.TilingSideTM StateTransition Turing in
theorem tilingSideArithmeticMachine (bits : List Bool) :
    Nonempty (EvalsToInTime machine.step (initList machine bits) (some (final bits)) (timeBound bits.length)) ∧
      machine.step (final bits) = none :=
  NPOracle.GridTiling.TilingSideTM.run_arithmetic bits

open GridTiling.TilingSignWord in
theorem tilingRoleBlocks (w d : Nat) :
    roles w d = roleBlocks w d :=
  GridTiling.TilingSignWord.roles_eq_blocks w d

open GridTiling.TilingSignWord in
theorem tilingSignWordEncoding (w d : Nat) :
    planes (roles w d) = ThresholdEncoding.encodeSigns (GridTiling.compileSigns (GridTiling.standardLayout w d)) :=
  GridTiling.TilingSignWord.planes_encode w d

open GridTiling in
theorem tilingGraphStageClock (w d : Nat) :
    TilingRoleTM.timeBound w d + TilingSignTM.timeBound (queryCount w d) ≤ 1050 * (w + d + 1) ^ 4 :=
  TilingSignTM.graph_stage_clock w d

open GridTiling StateTransition Turing in
theorem tilingSignMachinesFromWidths (w d : Nat) :
    let layout := TilingRoleTM.final w d
    Nonempty (EvalsToInTime TilingRoleTM.machine.step (TilingRoleTM.start w d) (some layout)
      (TilingRoleTM.timeBound w d)) ∧ TilingRoleTM.machine.step layout = none ∧
      layout.stk .queries = List.replicate (queryCount w d) () ∧
      ∃ c, Nonempty (EvalsToInTime TilingSignTM.machine.step (initList TilingSignTM.machine (layout.stk .output)) (some c)
        (TilingSignTM.timeBound (queryCount w d))) ∧
        TilingSignTM.machine.step c = none ∧ c.stk .output = ThresholdEncoding.encodeSigns (compileSigns (standardLayout w d)) :=
  TilingSignTM.run_from_widths w d

open FormulaWireBlockTM StateTransition Turing in
theorem formulaWireBlockMaskedTM (mode : MaskMode) (wire cut : Nat) (word : List Bool) (fit : cut ≤ word.length) :
    Nonempty (EvalsToInTime machine.step (startMasked mode wire cut word)
      (some (final wire (buildMask mode cut word))) (maskedTime wire word.length)) ∧
      machine.step (final wire (buildMask mode cut word)) = none :=
  FormulaWireBlockTM.run_masked mode wire cut word fit

open FormulaWireBlockTM StateTransition Turing in
theorem formulaComparisonPrefixTM {q n : Nat} (wire : Nat) (bound : Fin n → Bool) (pivot : Fin n) (fit : wire + n ≤ q) :
    ∃ c, Nonempty (EvalsToInTime machine.step (startMasked .prefix wire pivot.val (List.ofFn bound))
        (some c) (maskedTime wire n)) ∧ machine.step c = none ∧
      c.stk .output = ThresholdEncoding.encodeFormula (UnboundedFormula.all fun j : Fin n =>
        if j < pivot then
          if bound j then UnboundedFormula.input (⟨wire + j.val, by have := j.isLt; omega⟩ : Fin q)
          else .neg (.input ⟨wire + j.val, by have := j.isLt; omega⟩)
        else .literal true) :=
  FormulaWireBlockTM.run_prefix wire bound pivot fit

open FormulaWireBlockTM StateTransition Turing in
theorem formulaCoordinateBorrowTM {q n : Nat} (wire : Nat) (bound : Fin n → Bool) (pivot : Fin n) (fit : wire + n ≤ q) :
    ∃ c, Nonempty (EvalsToInTime machine.step (startMasked .borrow wire (pivot.val + 1) (List.ofFn bound))
        (some c) (maskedTime wire n)) ∧ machine.step c = none ∧
      c.stk .output = ThresholdEncoding.encodeFormula (UnboundedFormula.borrow
        (fun j : Fin n => UnboundedFormula.input (⟨wire + j.val, by have := j.isLt; omega⟩ : Fin q)) pivot) :=
  FormulaWireBlockTM.run_borrow wire bound pivot fit

open GridTiling GridTiling.TilingComparisonTM StateTransition Turing in
theorem tilingCompleteComparisonTM (base : Nat) (bound : List Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start base bound) (some c)
        (timeBound base bound.length)) ∧ machine.step c = none ∧
      c.stk .output = TilingFormulaEncoding.comparison base bound.length (ThresholdEncoding.readNat bound) ∧
      c.stk (.bits .raw) = bound ∧ c.stk (.count .base) = List.replicate base () :=
  TilingComparisonTM.run_encoded_comparison base bound

open GridTiling GridTiling.TilingLegalTM StateTransition Turing in
theorem tilingLegalFormulaTM {w d : Nat} (T : Instance w d) (tile : Fin d) (words : Bound → List Bool)
    (h : ∀ k, (words k).length = w)
    (hs : ThresholdEncoding.readNat (words .side) = T.side)
    (hp : ThresholdEncoding.readNat (words .previous) = T.side - 1)
    (hone : 0 < w → ThresholdEncoding.readNat (words .one) = 1) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start w words (tile == T.cornerTile)) (some c)
        (timeBound w)) ∧ machine.step c = none ∧
      c.stk (.inl .output) = TilingFormulaEncoding.legal T tile ∧
      (∀ k, c.stk (.inl (.word k)) = words k) :=
  TilingLegalTM.run_encoded_legal T tile words h hs hp hone

open GridTiling GridTiling.TilingLegalCompilerTM StateTransition Turing in
theorem tilingLegalCompilerFromRawTM (I : TilingInput) (tile : Fin I.tiles)
    (raw : List Bool) (h : ThresholdEncoding.readNat raw = I.side) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start raw (tile == I.corner)) (some c)
        (timeBound raw.length)) ∧ machine.step c = none ∧
      c.stk (.legal (.inl .output)) = TilingFormulaEncoding.legal I.grid tile ∧
      c.stk (.arithmetic .threshold) = ThresholdEncoding.encodeNat (2 * (I.side * I.side)) :=
  TilingLegalCompilerTM.run_from_raw I tile raw h

open GridTiling GridTiling.TilingEdgeTM StateTransition Turing in
theorem tilingMatchingEdgeFormulaTM {w d : Nat} (T : Instance w d) (e : Edge) (words : TilingLegalTM.Bound → List Bool)
    (h : ∀ k, (words k).length = w)
    (hs : ThresholdEncoding.readNat (words .side) = T.side)
    (hp : ThresholdEncoding.readNat (words .previous) = T.side - 1)
    (hone : 0 < w → ThresholdEncoding.readNat (words .one) = 1) :
    Nonempty (EvalsToInTime machine.step (start e w words) (some (final e w words)) (timeBound w)) ∧
      machine.step (final e w words) = none ∧
      (final e w words).stk (.legal (.inl .output)) =
        (if e.incoming then TilingFormulaEncoding.incoming T e.matching else TilingFormulaEncoding.outgoing T e.matching) ∧
      ∀ k, (final e w words).stk (.legal (.inl (.word k))) = words k := by
  obtain ⟨hrun, hhalt⟩ := TilingEdgeTM.run_edge e w words h
  exact ⟨hrun, hhalt, TilingEdgeTM.result_eq_edge T e words h hs hp hone, fun _ => rfl⟩

open GridTiling GridTiling.TilingRecordFrameTM StateTransition Turing in
theorem tilingRecordFrameAssemblyTM {w d : Nat} (T : Instance w d) :
    ∃ last, Nonempty (EvalsToInTime machine.step
        (start (w+w) (Fintype.card (Feature w)) (Fintype.card (Check d)) (formulaRows T))
        (some last) (8 * ((TilingFormulaEncoding.formula T).length + 1))) ∧
      machine.step last = none ∧ last.stk .output = TilingFormulaEncoding.formula T :=
  TilingRecordFrameTM.run_formula_frames T

open GridTiling GridTiling.TilingMatchingBlockTM StateTransition Turing ThresholdEncoding in
theorem tilingRunMatchingBlockTM {w d : Nat} (T : Instance w d) (m : Matching) (tile : Fin d) (tail : List Bool)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) :
    ∃ last, Nonempty (EvalsToInTime machine.step (start T m tile tail words) (some last) (timeBound w d m)) ∧
      machine.step last = none ∧
      last.stk (.checks (.stream .output)) =
        (List.finRange (d*d)).flatMap (fun j => TilingFormulaEncoding.checkTests T tile
          (TilingCheckStreamTM.pairSlot w d m j)) ∧
      last.stk (.checks (.schedule (.pair .rules))) = tail :=
  TilingMatchingBlockTM.run_matching_block T m tile tail words hlen hs hp hone

open GridTiling GridTiling.TilingIdentityChecksTM StateTransition Turing in
theorem tilingRunIdentityChecksTM {w d : Nat} (T : Instance w d) (tile : Fin d) :
    ∃ last, Nonempty (EvalsToInTime machine.step (start tile.val (d-tile.val-1) (initialWire w))
        (some last) (timeBound d (initialWire w))) ∧ machine.step last = none ∧ last.stk (.stream .output) =
      (List.finRange d).flatMap (fun j => TilingFormulaEncoding.checkTests T tile (identitySlot w d j)) :=
  TilingIdentityChecksTM.run_identity_checks T tile

open GridTiling GridTiling.TilingMatchingChecksTM StateTransition Turing in
theorem tilingRunMatchingChecksTM {w d : Nat} (T : Instance w d) (m : Matching) (tile : Fin d)
    (tail : List Bool) (predicates : Bool → List Bool)
    (incoming : predicates true = TilingFormulaEncoding.incoming T m)
    (outgoing : predicates false = TilingFormulaEncoding.outgoing T m) :
    ∃ last, Nonempty (EvalsToInTime machine.step (start T m tile tail predicates (TilingCheckStreamTM.firstWire w d m))
        (some last) (timeBound d (TilingCheckStreamTM.firstWire w d m) (predicates true).length (predicates false).length)) ∧
      machine.step last = none ∧ last.stk (.stream .output) =
        (List.finRange (d*d)).flatMap (fun j => TilingFormulaEncoding.checkTests T tile
          (TilingCheckStreamTM.pairSlot w d m j)) :=
  TilingMatchingChecksTM.run_matching_checks_exact T m tile tail predicates incoming outgoing

open GridTiling GridTiling.TilingPairScheduleTM StateTransition Turing in
theorem tilingPairScheduleTM {w d : Nat} (T : Instance w d) (m : Matching) (tile : Fin d) (tail : List Bool) :
    ∃ last, Nonempty (EvalsToInTime machine.step (start T m tile tail) (some last) (timeBound d)) ∧
      machine.step last = none ∧ last.stk (.pair .output) = TilingPairRequestsTM.gridRequests T m tile ∧
      last.stk (.pair .rules) = tail ∧
      last.stk (.flags (.count .before)) = List.replicate tile.val () ∧
      last.stk (.flags (.count .after)) = List.replicate (d - tile.val - 1) () :=
  TilingPairScheduleTM.run_schedule T m tile tail

open GridTiling GridTiling.TilingCheckStreamTM StateTransition Turing in
theorem tilingRunCheckStreamTM (predicates : Bool → List Bool) (i : Nat) (ts : List TilingLocalTestTM.Test) :
    Nonempty (EvalsToInTime machine.step (start predicates i ts) (some (final predicates i ts))
      (timeBound predicates i ts)) ∧ machine.step (final predicates i ts) = none :=
  TilingCheckStreamTM.run_check_stream predicates i ts

open GridTiling GridTiling.TilingCheckStreamTM in
theorem tilingCheckStreamTemplate (predicates : Bool → List Bool) (i : Nat) (t : TilingLocalTestTM.Test) :
    (template t).flatMap (Piece.bits predicates i) =
      TilingFormulaEncoding.agree (TilingFormulaEncoding.wire i) (t.result (predicates true) (predicates false)) :=
  TilingCheckStreamTM.template_eq_agree predicates i t

open GridTiling GridTiling.TilingCheckStreamTM in
theorem tilingCheckStreamClock (predicates : Bool → List Bool) (i : Nat) (ts : List TilingLocalTestTM.Test) :
    timeBound predicates i ts ≤
      300*(ts.length+1+80*ts.length*(i + ts.length + (predicates true).length + (predicates false).length + 4)) :=
  TilingCheckStreamTM.timeBound_polynomial predicates i ts

open GridTiling GridTiling.TilingPairRequestsTM StateTransition Turing in
theorem tilingPairRequestsTM {w d : Nat} (T : Instance w d) (m : Matching) (tile : Fin d) (tail : List Bool) :
    ∃ last, Nonempty (EvalsToInTime machine.step (gridStart T m tile tail)
        (some last) (timeBound d d)) ∧ machine.step last = none ∧
      last.stk .output = gridRequests T m tile ∧ last.stk .rules = tail :=
  TilingPairRequestsTM.run_grid_requests T m tile tail

open GridTiling GridTiling.TilingPredecessorTM StateTransition Turing in
theorem tilingPredecessorFormulaTM {w : Nat} (base : Nat) (pos : Fin w) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start base pos) (some c) (timeBound base w)) ∧
      machine.step c = none ∧ c.stk (.splice .output) = TilingFormulaEncoding.predecessor base pos ∧
      c.stk (.atom .output) = TilingFormulaEncoding.wire (base + pos.val) :=
  TilingPredecessorTM.run_predecessor base pos

open GridTiling GridTiling.TilingAgreementTM StateTransition Turing in
theorem tilingSlotAgreementFormulaTM (i : Nat) (body : List Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start i body) (some c) (timeBound i body.length)) ∧
      machine.step c = none ∧ c.stk (.splice .output) = TilingFormulaEncoding.agree (TilingFormulaEncoding.wire i) body ∧
      c.stk .body = body :=
  TilingAgreementTM.run_agreement i body

open GridTiling GridTiling.TilingKeyAddressTM StateTransition Turing in
theorem tilingKeyAddressFormulaTM {w d : Nat} (T : Instance w d) (m : Matching) (column : Bool) (pos : Fin w)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : ThresholdEncoding.readNat (words .side) = T.side)
    (hp : ThresholdEncoding.readNat (words .previous) = T.side - 1)
    (hone : 0 < w → ThresholdEncoding.readNat (words .one) = 1) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start m column pos words) (some c) (timeBound w)) ∧
      machine.step c = none ∧ c.stk (.splice .output) = TilingFormulaEncoding.keyAddress T m (address column pos) := by
  obtain ⟨c, hrun, hhalt, hout⟩ := TilingKeyAddressTM.run_key_address m column pos words hlen
  exact ⟨c, hrun, hhalt, hout.trans (TilingKeyAddressTM.result_eq_key_address T m column pos words hlen hs hp hone)⟩

open GridTiling GridTiling.TilingLocalTestTM StateTransition Turing in
theorem tilingMatchingPresenceFormulaTM {w d : Nat} (T : Instance w d) (m : Matching)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : ThresholdEncoding.readNat (words .side) = T.side)
    (hp : ThresholdEncoding.readNat (words .previous) = T.side - 1)
    (hone : 0 < w → ThresholdEncoding.readNat (words .one) = 1) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start ⟨m, .presence⟩ w words) (some c) (timeBound w)) ∧
      machine.step c = none ∧ c.stk (.splice .output) = TilingFormulaEncoding.feature T (.inr (m, .inl ())) := by
  obtain ⟨c, hrun, hhalt, hout⟩ := TilingLocalTestTM.run_test ⟨m, .presence⟩ w words hlen
  exact ⟨c, hrun, hhalt, hout.trans (TilingLocalTestTM.result_eq_presence T m words hlen hs hp hone)⟩

open GridTiling GridTiling.TilingLocalTestTM StateTransition Turing in
theorem tilingTileCheckFormulaTM {w d : Nat} (T : Instance w d) (tile : Fin d) (k : Check d)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : ThresholdEncoding.readNat (words .side) = T.side)
    (hp : ThresholdEncoding.readNat (words .previous) = T.side - 1)
    (hone : 0 < w → ThresholdEncoding.readNat (words .one) = 1) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start (checkJob T tile k) w words) (some c) (timeBound w)) ∧
      machine.step c = none ∧ c.stk (.splice .output) = TilingFormulaEncoding.check T tile k := by
  obtain ⟨c, hrun, hhalt, hout⟩ := TilingLocalTestTM.run_test (checkJob T tile k) w words hlen
  exact ⟨c, hrun, hhalt, hout.trans (TilingLocalTestTM.result_eq_check T tile k words hlen hs hp hone)⟩

open FormulaSpliceTM StateTransition Turing in
theorem formulaSpliceTemplateTM (args : Field → List Bool) (pattern : List Piece) :
    Nonempty (EvalsToInTime machine.step (start args pattern) (some (final args pattern))
      (timeBound args pattern)) ∧ machine.step (final args pattern) = none ∧
      (final args pattern).stk .output = expand args pattern ∧
      ∀ f, (final args pattern).stk (.argument f) = args f := by
  have h := FormulaSpliceTM.run_splice args pattern
  exact ⟨h.1, h.2, rfl, fun _ => rfl⟩

open GridTiling in
theorem tilingCircuitBytes {w d : Nat} (T : Instance w d) :
    ActualRankEncoding.encodeCircuit (globalTilingInstance T).outputCircuit = TilingFormulaEncoding.circuit T :=
  TilingFormulaEncoding.encode_output_circuit T

open GridTiling in
theorem tilingReductionFields {w d : Nat} (T : Instance w d) :
    encodeGlobalTiling T = ThresholdEncoding.unary (queryCount w d) ++ TilingSignWord.planes (TilingSignWord.roles w d) ++
      TilingFormulaEncoding.circuit T ++ ThresholdEncoding.encodeNat (2 * (T.side * T.side)) :=
  TilingFormulaEncoding.encode_reduction_fields T

open GridTiling GridTiling.TilingOutputTM StateTransition Turing in
theorem tilingOutputAssemblerTM {w d : Nat} (T : Instance w d) :
    let q := queryCount w d
    let signs := TilingSignWord.planes (TilingSignWord.roles w d)
    let formula := TilingFormulaEncoding.formula T
    let threshold := ThresholdEncoding.encodeNat (2 * (T.side * T.side))
    Nonempty (EvalsToInTime machine.step (start q signs formula threshold) (some (final q signs formula threshold))
      (2 * (encodeGlobalTiling T).length + 2)) ∧
      machine.step (final q signs formula threshold) = none ∧
      (final q signs formula threshold).stk .output = encodeGlobalTiling T :=
  TilingOutputTM.run_tiling_output T

open GridTiling GridTiling.TilingAllChecksTM StateTransition Turing ThresholdEncoding in
theorem tilingRunAllChecksTM {w d : Nat} (T : Instance w d) (tile : Fin d)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) :
    ∃ last, Nonempty (EvalsToInTime machine.step (start T tile words) (some last)
      (timeBound w d (checkPayload T tile).length)) ∧ machine.step last = none ∧
      last.stk .output = checkPayload T tile :=
  TilingAllChecksTM.run_all_checks T tile words hlen hs hp hone

open OrderedWitness QuantumQuery in
theorem hiddenExactSingleBatchUpper {a marks r m tests directBudget : Nat}
    {width : Nat → Nat} (htests : 1 ≤ tests)
    (hwidth : positiveWidths width r = if m = 0 then [] else [m])
    (hm : (a + 1) / 2 ≤ m) : HiddenAchieves a marks width r tests directBudget 1 :=
  hidden_exact_single_batch_upper htests hwidth hm

open Filter OrderedWitness QuantumQuery in
theorem binaryHiddenExactSingleBatchIffEventually (d : Nat) :
    ∀ᶠ q : Nat in atTop, ∀ (r m tests directBudget : Nat) (width : Nat → Nat),
      positiveWidths width r = (if m = 0 then [] else [m]) →
      1 ≤ tests →
      (tests : ℝ) ≤ ((q : ℝ) + 1) ^ d →
      (directBudget : ℝ) ≤ ((m : ℝ) + 1) * ((q : ℝ) + 1) ^ d →
      (HiddenAchieves (2 ^ q - 1) (2 ^ (8 * q)) width r tests directBudget 1 ↔
        2 ^ (q - 1) ≤ m) :=
  binary_hidden_exact_single_batch_iff_eventually d

open QuantumQuery OrderedAdversary in
theorem deferVariableBitMeasurements {E B : Type} [Fintype E] [Fintype B] [Nonempty E] {a : Nat}
    (P : VariableInstrumentBitPlan E B a) (r m : Nat)
    (hbudget : ∀ h : Fin r → E, P.pathBudget h ≤ m) :
    ∃ (D : Type) (finite : Fintype D),
      letI := finite
      ∃ Q : Plan (Fin (a + 2)) D (stoppedWidth (fun _ => m) r),
        (∃ gates : Nat → (EuclideanSpace ℂ D →ₗᵢ[ℂ] EuclideanSpace ℂ D),
          ∀ t x, gates t x = Q.post t x) ∧
        ∀ (i : Fin (a + 1)) (c : Bool),
          eventProbability (fun d => Q.output d = c) (Q.state r (thresholdAnswer i)) =
            P.historyProbability r i (fun h b => P.output r h b = c) :=
  VariableInstrumentBitPlan.defer_with_path_budget P r m hbudget

open QuantumQuery OrderedAdversary in
theorem variableInstrumentIntervalLower {E B : Type} [Fintype E] [Fintype B] [Nonempty E] {a : Nat}
    (P : VariableInstrumentBitPlan E B a) {r m : Nat} (hr : 0 < r) {γ : ℝ} (hγ : 0 < γ)
    (hbudget : ∀ h : Fin r → E, P.pathBudget h ≤ m)
    (hs : ∀ i : Fin (a + 1), 1 / 2 + γ ≤ P.historyProbability r i (fun h b => P.output r h b = parityLabel i)) :
    a + 1 < 2 * intervalParts r m γ ^ r :=
  VariableInstrumentBitPlan.interval_lower_of_path_budget P hr hγ hbudget hs

open QuantumQuery OrderedAdversary in
theorem variableInstrumentRoundLower {E B : Type} [Fintype E] [Fintype B] [Nonempty E] {a : Nat}
    (P : VariableInstrumentBitPlan E B a) {r m : Nat} {ε : ℝ} (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hbudget : ∀ h : Fin r → E, P.pathBudget h ≤ m)
    (hs : ∀ i : Fin (a + 1), 1 - ε ≤ P.historyProbability r i (fun h b => P.output r h b = parityLabel i)) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * initialWeight a / (4 * (Real.pi + 1)) ≤
      (r : ℝ) * Real.logb 2 ((m : ℝ) + 1) :=
  VariableInstrumentBitPlan.adversary_round_lower_of_path_budget P hε hhalf hbudget hs

open LocalArithmetization in
theorem arithmetizedPartialSumDegree {F : Type} [Field F] (cs : List Constraint)
    (history : List F) (r : Nat) : (truthPolynomial cs history r).natDegree ≤ degreeBound cs :=
  LocalArithmetization.truth_polynomial_degree cs history r

open LocalArithmetization in
theorem arithmetizedSumCheckComplete {F : Type} [Field F] [DecidableEq F]
    (cs : List Constraint) (history : List F) (r : Nat) (tape : Fin r → F) :
    SumCheck.passes (traceValue cs)
      (fun h => truthPolynomial cs h (history.length + r - (h.length + 1)))
      (degreeBound cs) history tape (SumCheck.partialSum (traceValue cs) history r) = true :=
  LocalArithmetization.arithmetized_sum_check_complete cs history r tape

open LocalArithmetization in
theorem arithmetizedSumCheckSound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (cs : List Constraint) (history : List F) (r : Nat) (prover : List F → Polynomial F) (claim : F)
    (hwrong : claim ≠ SumCheck.partialSum (traceValue cs) history r) :
    (∑ tape : Fin r → F, uniformPrior _ tape *
      ((indicator (SumCheck.passes (traceValue cs) prover (degreeBound cs) history tape claim = true) 1 : Nat) : ℝ)) ≤
      (r : ℝ) * degreeBound cs / Fintype.card F :=
  LocalArithmetization.arithmetized_sum_check_sound cs history r prover claim hwrong

open LocalArithmetization in
theorem gateArithmetizationInternalCount {n : Nat} (C : GateCircuit n) (x : Fin n → Bool) :
    acceptedTailCount C.constraints (List.ofFn x) C.gateCount = bit (C.toCircuit.eval x) :=
  GateCircuit.accepted_internal_count C x

open LocalArithmetization in
theorem gateArithmetizationWitnessCount {n w : Nat} (C : GateCircuit (n + w)) (x : Fin n → Bool) :
    acceptedTailCount C.constraints (List.ofFn x) (w + C.gateCount) =
      ∑ y : Fin w → Bool, bit (C.toCircuit.eval (Fin.append x y)) :=
  GateCircuit.accepted_wire_count C x

open LocalArithmetization in
theorem gateArithmetizationDegree {n : Nat} (C : GateCircuit n) :
    degreeBound C.constraints ≤ 3 * C.gateCount + 1 :=
  GateCircuit.gate_constraint_degree_bound C

open LocalArithmetization in
theorem gateArithmetizationParity {F : Type} [Field F] [CharP F 2] {n w : Nat}
    (C : GateCircuit (n + w)) (x : Fin n → Bool) :
    SumCheck.partialSum (traceValue C.constraints) ((List.ofFn x).map (bit (R := F))) (w + C.gateCount) =
      bit (((∑ y : Fin w → Bool, bit (C.toCircuit.eval (Fin.append x y)) : Nat) % 2) == 1) :=
  GateCircuit.circuit_accepting_parity (F := F) C x

open LocalArithmetization in
theorem arithmetizedCoordinateParity {F : Type} [Field F] (coord : F →+ ZMod 2)
    (cs : List Constraint) (history : List F) (r : Nat) :
    coord (SumCheck.partialSum (traceValue cs) history r) =
      bit (coordinateTailCount coord cs history r % 2 == 1) :=
  LocalArithmetization.coordinate_tail_is_parity coord cs history r

open LocalArithmetization in
theorem arithmetizedSampleInterpolation {F : Type} [Field F] {D : Nat}
    (nodes : Fin (D + 1) → F) (hnodes : Function.Injective nodes)
    (p : Polynomial F) (hp : p.natDegree ≤ D) :
    sampleInterpolation nodes (fun i => p.eval (nodes i)) = p :=
  LocalArithmetization.sample_interpolation_exact nodes hnodes p hp

open LocalArithmetization in
theorem arithmetizedCoordinateCheckerComplete {F I : Type} [Field F] [DecidableEq F]
    [Module (ZMod 2) F] [Fintype I] (cs : List Constraint) (basis : Module.Basis I (ZMod 2) F)
    (nodes : Fin (degreeBound cs + 1) → F) (hnodes : Function.Injective nodes)
    (queryBit : List F → Nat → F → I → Bool)
    (hquery : ∀ h r z i, queryBit h r z i =
      (coordinateTailCount (basis.coord i).toAddMonoidHom cs (h ++ [z]) r % 2 == 1))
    (history : List F) (r : Nat) (tape : Fin r → F) :
    SumCheck.passes (traceValue cs)
      (coordinateProver basis nodes queryBit (history.length + r)) (degreeBound cs)
      history tape (SumCheck.partialSum (traceValue cs) history r) = true :=
  LocalArithmetization.coordinate_checker_complete cs basis nodes hnodes queryBit hquery history r tape

open LocalArithmetization in
theorem arithmetizedCoordinateCheckerSound {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    [Module (ZMod 2) F] [Fintype I] (cs : List Constraint) (basis : Module.Basis I (ZMod 2) F)
    (nodes : Fin (degreeBound cs + 1) → F) (queryBit : List F → Nat → F → I → Bool)
    (history : List F) (r : Nat) (claim : F)
    (hwrong : claim ≠ SumCheck.partialSum (traceValue cs) history r) :
    (∑ tape : Fin r → F, uniformPrior _ tape *
      ((indicator (SumCheck.passes (traceValue cs)
        (coordinateProver basis nodes queryBit (history.length + r)) (degreeBound cs)
        history tape claim = true) 1 : Nat) : ℝ)) ≤ (r : ℝ) * degreeBound cs / Fintype.card F :=
  LocalArithmetization.coordinate_checker_sound cs basis nodes queryBit history r claim hwrong

open LocalArithmetization in
theorem arithmetizedInputLineDegree {F : Type} [Field F] {n : Nat}
    (cs : List Constraint) (witnessSlots : Nat) (x direction : Fin n → F) :
    (inputLinePolynomial cs witnessSlots x direction).natDegree ≤ degreeBound cs :=
  LocalArithmetization.input_line_degree cs witnessSlots x direction

open LocalArithmetization in
theorem arithmetizedInputLineEval {F : Type} [Field F] {n : Nat}
    (cs : List Constraint) (witnessSlots : Nat) (x direction : Fin n → F) (t : F) :
    (inputLinePolynomial cs witnessSlots x direction).eval t =
      inputValue cs witnessSlots (fun i => x i + t * direction i) :=
  LocalArithmetization.input_line_eval cs witnessSlots x direction t

open LocalArithmetization in
theorem arithmetizedAffineReconstruction {F Tape : Type} [Field F] {n : Nat}
    (cs : List Constraint) (witnessSlots : Nat)
    (nodes : Fin (degreeBound cs + 1) → F) (hnodes : Function.Injective nodes)
    (response : Fin (degreeBound cs + 1) → (Fin n → F) → Tape → F)
    (x direction : Fin n → F) (tape : Tape)
    (hsamples : ∀ j, response j (fun i => x i + nodes j * direction i) tape =
      inputValue cs witnessSlots (fun i => x i + nodes j * direction i)) :
    recoverFromLine nodes response x direction tape = inputValue cs witnessSlots x :=
  LocalArithmetization.affine_reconstruction_exact cs witnessSlots nodes hnodes response x direction tape hsamples

open LocalArithmetization in
theorem arithmetizedAffineQueryMarginal {F Tape Q : Type} [Field F] [Fintype F] [Fintype Tape]
    {n : Nat} (x : Fin n → F) (t : F) (ht : t ≠ 0)
    (query : (Fin n → F) → Tape → Q) (event : Q → Prop) :
    eventCount ((Fin n → F) × Tape) (fun sample =>
      event (query (fun i => x i + t * sample.1 i) sample.2)) =
      eventCount ((Fin n → F) × Tape) (fun sample => event (query sample.1 sample.2)) :=
  LocalArithmetization.affine_query_marginal x t ht query event

open LocalArithmetization in
theorem arithmetizedAffineReconstructionError {F Tape : Type} [Field F] [Fintype F] [Fintype Tape]
    {n : Nat} (cs : List Constraint) (witnessSlots : Nat)
    (nodes : Fin (degreeBound cs + 1) → F) (hnodes : Function.Injective nodes)
    (hnonzero : ∀ j, nodes j ≠ 0)
    (response : Fin (degreeBound cs + 1) → (Fin n → F) → Tape → F)
    (errors : Nat)
    (herror : ∀ j u, eventCount Tape (fun tape => response j u tape ≠ inputValue cs witnessSlots u) ≤ errors)
    (x : Fin n → F) :
    eventCount ((Fin n → F) × Tape) (fun sample =>
      recoverFromLine nodes response x sample.1 sample.2 ≠ inputValue cs witnessSlots x) ≤
      (degreeBound cs + 1) * Fintype.card (Fin n → F) * errors :=
  LocalArithmetization.affine_reconstruction_error cs witnessSlots nodes hnodes hnonzero response errors herror x

open GridTiling GridTiling.TilingKeyTestTM StateTransition Turing ThresholdEncoding in
theorem tilingRunEncodedKeyTestTM {w d : Nat} (T : Instance w d) (m : Matching) (col : Bool) (pos : Fin w)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) :
    ∃ last, Nonempty (EvalsToInTime machine.step (start m col pos (slotWire d m col pos) words)
      (some last) (timeBound w (slotWire d m col pos))) ∧ machine.step last = none ∧
        last.stk (.agreement (.splice .output)) = TilingFormulaEncoding.featureTests T (slot d m col pos) :=
  TilingKeyTestTM.run_encoded_key_test T m col pos words hlen hs hp hone

open GridTiling GridTiling.TilingFeatureMarkerTM StateTransition Turing ThresholdEncoding in
theorem tilingRunEncodedFeatureMarkerTM {w d : Nat} (T : Instance w d) (mark : Marker)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) :
    ∃ last, Nonempty (EvalsToInTime machine.step (start mark w (slotWire w d mark) words)
      (some last) (timeBound w (slotWire w d mark))) ∧ machine.step last = none ∧
        last.stk (.agreement (.splice .output)) = TilingFormulaEncoding.featureTests T (slot w d mark) :=
  TilingFeatureMarkerTM.run_encoded_marker T mark words hlen hs hp hone

open ActualRankEncoding Turing StateTransition in
theorem actualRankExactValueMachine (input : List Bool) :
    let answer (word : List Bool) := @decide (Language word) (Classical.propDecidable _)
    ∃ c, Nonempty (EvalsToInTime (RankSearchTM.step answer) (initList RankSearchTM.machine input)
        (some c) (RankSearchTM.timeBound input.length)) ∧
      RankSearchTM.step answer c = none ∧
      (c.stk (.search .output)).length = ((readInstance input).map Instance.queries).getD 0 ∧
      ThresholdEncoding.readNat (c.stk (.search .output)) = (exactValueProgram input).eval answer :=
  ActualRankEncoding.exactValueMachine input

open GridTiling GridTiling.TilingKeyRowTM StateTransition Turing in
theorem tilingRunEncodedKeyRowTM {w d : Nat} (T : Instance w d) (m : Matching) (col : Bool)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : ThresholdEncoding.readNat (words .side) = T.side)
    (hp : ThresholdEncoding.readNat (words .previous) = T.side - 1)
    (hone : 0 < w → ThresholdEncoding.readNat (words .one) = 1) :
    ∃ last, Nonempty (EvalsToInTime (machine m col).step (start w (firstKeyWire w m col) words)
      (some last) (timeBound w (firstKeyWire w m col))) ∧ (machine m col).step last = none ∧
        last.stk .output = (List.finRange w).flatMap (fun pos =>
          TilingFormulaEncoding.featureTests T (TilingKeyTestTM.slot d m col pos)) :=
  TilingKeyRowTM.run_encoded_key_row T m col words hlen hs hp hone

open BatchAdvice FiniteConcentration in
theorem fixedBatchAdviceTapes {Input Tape : Type} [Fintype Input] [Fintype Tape] [Nonempty Tape] (inputBits q : Nat) (hq : 0 < q) (hin : Fintype.card Input ≤ 2 ^ inputBits)
    (label : Input → Bool) (answer : Input → Tape → Fin q → Bool)
    (out : Input → Tape → (Fin q → Bool) → Bool) (expectation : ℝ)
    (hmean : ∀ x, uniformMean (yesScore answer x) = expectation)
    (hcorrect : ∀ x, (99 / 100 : ℝ) ≤ uniformMean (boundedScore label answer out x)) :
    let t := adviceTapeCount inputBits q
    ∃ tapes : Fin t → Tape, ∀ x,
      9 * t ≤ 10 * correctCount (fun i => out x (tapes i)) (fun i => answer x (tapes i)) (label x) ∧
      |(BatchAdvice.yesCount (fun i => answer x (tapes i)) : ℝ) - t * q * expectation| ≤ (t : ℝ) / 20 :=
  BatchAdvice.fixed_advice_tapes inputBits q hq hin label answer out expectation hmean hcorrect

open BatchAdvice FiniteConcentration in
theorem fixedBatchAdviceCertifiesBoth {Input Tape : Type} [Fintype Input] [Fintype Tape] [Nonempty Tape] (inputBits q : Nat) (hq : 0 < q)
    (hin : Fintype.card Input ≤ 2 ^ inputBits)
    (label : Input → Bool) (answer : Input → Tape → Fin q → Bool)
    (out : Input → Tape → (Fin q → Bool) → Bool)
    (hmarginal : ∀ x y j, eventCount Tape (fun tape => answer x tape j = true) =
      eventCount Tape (fun tape => answer y tape j = true))
    (hcorrect : ∀ x, (99 / 100 : ℝ) ≤ uniformMean (boundedScore label answer out x)) :
    let t := adviceTapeCount inputBits q
    ∃ (tapes : Fin t → Tape) (threshold : Nat), ∀ x guess,
      (∃ checked : Fin t → Fin q → Bool,
        truthful (fun i => answer x (tapes i)) checked ∧ threshold ≤ BatchAdvice.yesCount checked ∧
          t < 2 * correctCount (fun i => out x (tapes i)) checked guess) ↔ guess = label x :=
  BatchAdvice.fixed_advice_certifies_both inputBits q hq hin label answer out hmarginal hcorrect

open LocalArithmetization LocalArithmetization.CoordinateCircuit in
theorem coordinateCircuitCertificate {F : Type} [Field F] [DecidableEq F] {h : Nat} {w : Nat} (field : List F) (hfield : ∀ x, x ∈ field)
    (code : F ≃ (Fin h → Bool)) (coord : F →+ ZMod 2) (cs : List Constraint)
    (history : List F) (witness : Fin w → Bool) (cert : Fin ((cs.length + 1) * h) → Bool) :
    (compiledCircuit w field code coord cs history).eval (Fin.append witness cert) = true ↔
      cert = productCertificate code cs history witness ∧
      coord (traceValue cs (history ++ List.ofFn (fun i => bit (witness i)))) = 1 :=
  CoordinateCircuit.compiled_certificate_iff field hfield code coord cs history witness cert

open LocalArithmetization LocalArithmetization.CoordinateCircuit in
theorem coordinateCircuitCount {F : Type} [Field F] [DecidableEq F] {h : Nat} (field : List F) (hfield : ∀ x, x ∈ field)
    (code : F ≃ (Fin h → Bool)) (coord : F →+ ZMod 2) (cs : List Constraint)
    (history : List F) (w : Nat) :
    (∑ v : Wire w cs.length h → Bool,
      indicator ((compiledCircuit w field code coord cs history).eval v = true) 1) =
      coordinateTailCount coord cs history w :=
  CoordinateCircuit.compiled_coordinate_accepting_count field hfield code coord cs history w

open LocalArithmetization LocalArithmetization.CoordinateCircuit in
theorem coordinateCircuitParity {F : Type} [Field F] [DecidableEq F] {h : Nat} (field : List F) (hfield : ∀ x, x ∈ field)
    (code : F ≃ (Fin h → Bool)) (coord : F →+ ZMod 2) (cs : List Constraint)
    (history : List F) (w : Nat) :
    coord (SumCheck.partialSum (traceValue cs) history w) =
      bit (((∑ v : Wire w cs.length h → Bool,
        indicator ((compiledCircuit w field code coord cs history).eval v = true) 1) % 2) == 1) :=
  CoordinateCircuit.compiled_coordinate_query_correct field hfield code coord cs history w

open LocalArithmetization LocalArithmetization.CoordinateCircuit in
theorem compiledCoordinateCheckerComplete {F : Type} [Field F] [DecidableEq F] {h : Nat} [Module (ZMod 2) F] (field : List F)
    (hfield : ∀ x, x ∈ field) (code : F ≃ (Fin h → Bool))
    (basis : Module.Basis (Fin h) (ZMod 2) F) (coords : Fin h → F →+ ZMod 2)
    (hcoords : ∀ i, coords i = (basis.coord i).toAddMonoidHom) (cs : List Constraint)
    (nodes : Fin (degreeBound cs + 1) → F) (hnodes : Function.Injective nodes)
    (candidate : ParityCircuitOracle)
    (honest : ∀ n (C : BooleanCircuit n), candidate n C =
      (((∑ v : Fin n → Bool, indicator (C.eval v = true) 1) % 2) == 1))
    (history : List F) (r : Nat) (tape : Fin r → F) :
    SumCheck.passes (traceValue cs)
      (coordinateProver basis nodes (circuitQueryBit field code coords cs candidate) (history.length + r))
      (degreeBound cs) history tape (SumCheck.partialSum (traceValue cs) history r) = true :=
  CoordinateCircuit.compiled_checker_complete field hfield code basis coords hcoords cs nodes hnodes candidate honest history r tape

open LocalArithmetization LocalArithmetization.CoordinateCircuit in
theorem compiledCoordinateCheckerSound {F : Type} [Field F] [DecidableEq F] {h : Nat} [Fintype F] [Module (ZMod 2) F]
    (field : List F) (code : F ≃ (Fin h → Bool))
    (basis : Module.Basis (Fin h) (ZMod 2) F) (coords : Fin h → F →+ ZMod 2) (cs : List Constraint)
    (nodes : Fin (degreeBound cs + 1) → F) (candidate : ParityCircuitOracle)
    (history : List F) (r : Nat) (claim : F)
    (hwrong : claim ≠ SumCheck.partialSum (traceValue cs) history r) :
    (∑ tape : Fin r → F, uniformPrior _ tape *
      ((indicator (SumCheck.passes (traceValue cs)
        (coordinateProver basis nodes (circuitQueryBit field code coords cs candidate) (history.length + r))
        (degreeBound cs) history tape claim = true) 1 : Nat) : ℝ)) ≤ (r : ℝ) * degreeBound cs / Fintype.card F :=
  CoordinateCircuit.compiled_checker_sound field code basis coords cs nodes candidate history r claim hwrong

open LocalArithmetization LocalArithmetization.CoordinateCircuit in
theorem coordinateCircuitNodeBound {F : Type} [Field F] [DecidableEq F] {h : Nat} (field : List F) (hfield : 0 < field.length)
    (code : F ≃ (Fin h → Bool)) (coord : F →+ ZMod 2) (cs : List Constraint)
    (hlocal : ∀ c ∈ cs, c.arity ≤ 3) (history : List F) (w : Nat) :
    (compiledCircuit w field code coord cs history).formulaNodes ≤
      5 + 2 * h + cs.length * (1 + field.length ^ 4 * (11 + 4 * h)) + field.length * (1 + 2 * h) :=
  CoordinateCircuit.compiled_coordinate_circuit_size field hfield code coord cs hlocal history w

open GridTiling GridTiling.TilingFeatureBlockTM StateTransition Turing ThresholdEncoding in
theorem tilingRunFeatureBlockTM {w d : Nat} (T : Instance w d) (m : Matching) (words : TilingLegalTM.Bound → List Bool)
    (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) :
    ∃ last, Nonempty (EvalsToInTime (machine m).step (start m w d words) (some last)
        (timeBound m w d (matchingPayload T m).length)) ∧ (machine m).step last = none ∧
      last.stk .output = matchingPayload T m :=
  TilingFeatureBlockTM.run_feature_block T m words hlen hs hp hone

open GlobalRankEncoding Turing StateTransition in
theorem globalRankExactValueMachine (input : List Bool) :
    let answer (word : List Bool) := @decide (ActualRankEncoding.Language word) (Classical.propDecidable _)
    ∃ c, Nonempty (EvalsToInTime (GlobalRankSearchTM.step answer) (initList GlobalRankSearchTM.machine input)
        (some c) (GlobalRankSearchTM.timeBound input.length)) ∧
      GlobalRankSearchTM.step answer c = none ∧
      (c.stk (.search (.search .output))).length = ((readInstance input).map Instance.queries).getD 0 ∧
      match readInstance input with
      | none => ThresholdEncoding.readNat (c.stk (.search (.search .output))) = 0
      | some I =>
        IsRank I.signs.graph I.outputCircuit.eval (topSystem I.queries)
          (ThresholdEncoding.readNat (c.stk (.search (.search .output)))) :=
  GlobalRankSearchTM.exactValueMachine input

open LocalArithmetization LocalArithmetization.CoordinateCircuit OracleDecision in
theorem certifiedCoordinateCheckerComplete {F W : Type} [Field F] [DecidableEq F] [Module (ZMod 2) F] {h : Nat} (field : List F) (hfield : ∀ x, x ∈ field)
    (code : F ≃ (Fin h → Bool)) (basis : Module.Basis (Fin h) (ZMod 2) F)
    (coords : Fin h → F →+ ZMod 2) (hcoords : ∀ i, coords i = (basis.coord i).toAddMonoidHom)
    (cs : List Constraint) (nodes : Fin (degreeBound cs + 1) → F) (hnodes : Function.Injective nodes)
    (verify : CircuitQuery → Bool → W → Bool) (answer : CircuitQuery → Bool)
    (hgood : ∀ q, ∃ w, verify q (answer q) w = true)
    (honest : ∀ n (C : BooleanCircuit n), answer ⟨n, C⟩ =
      (((∑ v : Fin n → Bool, indicator (C.eval v = true) 1) % 2) == 1))
    (history : List F) {r : Nat} (tape : Fin r → F) :
    CertifiedOutput verify (checkerDecision field code basis coords cs nodes history tape
      (SumCheck.partialSum (traceValue cs) history r)) true :=
  CoordinateCircuit.certified_coordinate_checker_complete field hfield code basis coords hcoords cs nodes hnodes verify answer hgood honest history tape

open LocalArithmetization LocalArithmetization.CoordinateCircuit OracleDecision in
theorem certifiedCoordinateCheckerSound {F W : Type} [Field F] [DecidableEq F] [Module (ZMod 2) F] {h : Nat} [Fintype F]
    (field : List F) (code : F ≃ (Fin h → Bool)) (basis : Module.Basis (Fin h) (ZMod 2) F)
    (coords : Fin h → F →+ ZMod 2) (cs : List Constraint) (nodes : Fin (degreeBound cs + 1) → F)
    (verify : CircuitQuery → Bool → W → Bool) (hstrong : NoConflictingAnswers verify)
    (history : List F) (r : Nat) (claim : F) (hwrong : claim ≠ SumCheck.partialSum (traceValue cs) history r) :
    (eventCount (Fin r → F) (fun tape => CertifiedOutput verify
      (checkerDecision field code basis coords cs nodes history tape claim) true) : ℝ) /
        Fintype.card (Fin r → F) ≤ (r : ℝ) * degreeBound cs / Fintype.card F :=
  CoordinateCircuit.certified_coordinate_checker_sound field code basis coords cs nodes verify hstrong history r claim hwrong

open LocalArithmetization LocalArithmetization.BinarySumCheckField LocalArithmetization.CoordinateCircuit in
theorem binarySumCheckFieldCardUpper (r D : Nat) : Fintype.card (Carrier r D) ≤ 2 * target r D :=
  BinarySumCheckField.card_upper r D

open LocalArithmetization LocalArithmetization.BinarySumCheckField LocalArithmetization.CoordinateCircuit in
theorem binarySumCheckNodesNonzero (r D : Nat) (j : Fin (D + 1)) : nodes r D j ≠ 0 :=
  BinarySumCheckField.nodes_nonzero r D j

open LocalArithmetization LocalArithmetization.BinarySumCheckField LocalArithmetization.CoordinateCircuit in
theorem binarySumCheckCircuitComplete (cs : List Constraint) (r : Nat)
    (candidate : ParityCircuitOracle)
    (honest : ∀ n (C : BooleanCircuit n), candidate n C =
      (((∑ v : Fin n → Bool, indicator (C.eval v = true) 1) % 2) == 1))
    (history : List (Carrier r (degreeBound cs))) (tape : Fin r → Carrier r (degreeBound cs)) :
    SumCheck.passes (traceValue cs) (circuitProver cs r history.length candidate) (degreeBound cs)
      history tape (SumCheck.partialSum (traceValue cs) history r) = true :=
  BinarySumCheckField.circuitProver_complete cs r candidate honest history tape

open LocalArithmetization LocalArithmetization.BinarySumCheckField LocalArithmetization.CoordinateCircuit in
theorem binarySumCheckCircuitSound (cs : List Constraint) (r : Nat) (candidate : ParityCircuitOracle)
    (history : List (Carrier r (degreeBound cs))) (claim : Carrier r (degreeBound cs))
    (hwrong : claim ≠ SumCheck.partialSum (traceValue cs) history r) :
    (∑ tape : Fin r → Carrier r (degreeBound cs), uniformPrior _ tape *
      ((indicator (SumCheck.passes (traceValue cs) (circuitProver cs r history.length candidate)
        (degreeBound cs) history tape claim = true) 1 : Nat) : ℝ)) ≤ 1 / 4 :=
  BinarySumCheckField.circuitProver_sound cs r candidate history claim hwrong

open OracleDecision in
theorem fixedCheckerTapesRejectWrongAdvice {Advice Address Witness Tape : Type}
    [Fintype Advice] [Fintype Address] [Fintype Tape] [Nonempty Tape]
    (k : Nat) (hsize : Fintype.card (Advice × Address × Bool) < 2 ^ k)
    (verify : Advice → Address → Bool → Witness → Bool) (truth : Address → Bool)
    (checker : Address → Bool → Tape → OracleDecision Address Bool)
    (hsound : ∀ target (candidate : Address → Bool), candidate target ≠ truth target →
      2 * eventCount Tape (fun tape => (checker target (candidate target) tape).eval candidate = true) ≤
        Fintype.card Tape) :
    ∃ tapes : Fin k → Tape, ∀ a target guess,
      NoConflictingAnswers (verify a) → (∃ witness, verify a target guess witness = true) →
      (∀ j, CertifiedOutput (verify a) (checker target guess (tapes j)) true) → guess = truth target :=
  OracleDecision.fixed_tapes_check_advice k hsize verify truth checker hsound

open LocalArithmetization LocalArithmetization.CoordinateCircuit in
theorem coordinateCheckerQueryCount {F : Type} [Field F] [DecidableEq F] [Module (ZMod 2) F] {h : Nat} (field : List F) (code : F ≃ (Fin h → Bool))
    (basis : Module.Basis (Fin h) (ZMod 2) F) (coords : Fin h → F →+ ZMod 2) (cs : List Constraint)
    (nodes : Fin (degreeBound cs + 1) → F) (answer : CircuitQuery → Bool)
    (history : List F) (r : Nat) (tape : Fin r → F) (claim : F) :
    ((checkerDecision field code basis coords cs nodes history tape claim).trace answer).length ≤
      r * ((degreeBound cs + 1) * h) :=
  CoordinateCircuit.checker_decision_query_bound field code basis coords cs nodes answer history r tape claim

open LocalArithmetization LocalArithmetization.CoordinateCircuit in
theorem coordinateCheckerQueryWordLength {F : Type} [Field F] [DecidableEq F] [Module (ZMod 2) F] {h : Nat} (field : List F) (hfield : 0 < field.length)
    (code : F ≃ (Fin h → Bool)) (basis : Module.Basis (Fin h) (ZMod 2) F)
    (coords : Fin h → F →+ ZMod 2) (cs : List Constraint) (hlocal : ∀ c ∈ cs, c.arity ≤ 3)
    (nodes : Fin (degreeBound cs + 1) → F) (answer : CircuitQuery → Bool) (r : Nat)
    (history : List F) (tape : Fin r → F) (claim : F) :
    ∀ q ∈ (checkerDecision field code basis coords cs nodes history tape claim).trace answer,
      (ActualRankEncoding.encodeCircuit q.2).length ≤ queryWordBound r cs.length h field.length :=
  CoordinateCircuit.checker_trace_query_word_bound field hfield code basis coords cs hlocal nodes answer r history tape claim

open LocalArithmetization BatchAdvice FiniteConcentration in
theorem affineBatchAdviceMarginal {F Tape Q : Type} [Field F] [Fintype F] [Fintype Tape] {n d q : Nat} (nodes : Fin (d + 1) → F) (hnonzero : ∀ j, nodes j ≠ 0)
    (queries : Fin (d + 1) → (Fin n → F) → Tape → Fin q → Q)
    (x y : Fin n → F) (slot : Fin ((d + 1) * q)) (event : Q → Prop) :
    eventCount ((Fin n → F) × Tape) (fun sample => event (affineBatchQueries nodes queries x sample slot)) =
      eventCount ((Fin n → F) × Tape) (fun sample => event (affineBatchQueries nodes queries y sample slot)) :=
  LocalArithmetization.affine_batch_slot_marginal nodes hnonzero queries x y slot event

open LocalArithmetization BatchAdvice FiniteConcentration in
theorem affineBatchAdviceCertifiesBoth {F Tape Q : Type} [Field F] [Fintype F] [Fintype Tape] {n : Nat} {Input : Type} [Fintype Input] [Nonempty Tape]
    (inputBits q : Nat) (hq : 0 < q) (hin : Fintype.card Input ≤ 2 ^ inputBits)
    (cs : List Constraint) (witnessSlots : Nat) (embed : Input → (Fin n → F))
    (nodes : Fin (degreeBound cs + 1) → F) (hnodes : Function.Injective nodes)
    (hnonzero : ∀ j, nodes j ≠ 0)
    (queries : Fin (degreeBound cs + 1) → (Fin n → F) → Tape → Fin q → Q)
    (respond : Fin (degreeBound cs + 1) → (Fin n → F) → Tape → (Fin q → Bool) → F)
    (readBit : F → Bool) (answer : Q → Bool) (errors : Nat)
    (herror : ∀ j u, eventCount Tape
      (fun tape => respond j u tape (fun pos => answer (queries j u tape pos)) ≠ inputValue cs witnessSlots u) ≤ errors)
    (hbudget : (100 * (degreeBound cs + 1) * errors) ≤ Fintype.card Tape) :
    let t := adviceTapeCount inputBits ((degreeBound cs + 1) * q)
    ∃ (tapes : Fin t → ((Fin n → F) × Tape)) (threshold : Nat), ∀ x guess,
      (∃ checked : Fin t → Fin ((degreeBound cs + 1) * q) → Bool,
        truthful (fun i slot => answer (affineBatchQueries nodes queries (embed x) (tapes i) slot)) checked ∧
        threshold ≤ BatchAdvice.yesCount checked ∧
        t < 2 * correctCount (fun i => affineBatchOut nodes respond readBit (embed x) (tapes i)) checked guess) ↔
      guess = readBit (inputValue cs witnessSlots (embed x)) :=
  LocalArithmetization.affine_batch_certifies_both inputBits q hq hin cs witnessSlots embed nodes hnodes hnonzero queries respond readBit answer errors herror hbudget

open RankHeaderTM Turing StateTransition in
theorem tilingReadFirstRuleTableTM (n : Nat) (square suffix : List Bool) (hlen : square.length = n*n) :
    Nonempty (EvalsToInTime machine.step
      (ready (.row false) {
        source := square ++ suffix
        width := List.replicate n ()
        positiveRows := List.replicate n () })
      (some (headerFinal ⟨n, square, suffix⟩)) (n*(2*n+3)+n*n+3)) :=
  RankHeaderTM.read_first_square n square suffix hlen

open GridTiling GridTiling.TilingAllFeaturesTM Turing StateTransition ThresholdEncoding in
theorem tilingRunAllFeaturesTM {w d : Nat} (T : Instance w d)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) :
    ∃ last, Nonempty (EvalsToInTime machine.step (start w d words) (some last) (timeBound T)) ∧
      machine.step last = none ∧ last.stk .output = featurePayload T :=
  TilingAllFeaturesTM.run_all_features T words hlen hs hp hone

open GridTiling GridTiling.TilingTilePayloadTM Turing StateTransition ThresholdEncoding in
theorem tilingRunTilePayloadTM {w d : Nat} (T : Instance w d) (tile : Fin d) (words : TilingLegalTM.Bound → List Bool)
    (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) :
    ∃ last, Nonempty (EvalsToInTime machine.step (start T tile words) (some last) (timeBound T tile)) ∧
      machine.step last = none ∧ last.stk .output = (row T tile).marked :=
  TilingTilePayloadTM.run_tile_payload T tile words hlen hs hp hone

open GridTiling GridTiling.TilingTilePayloadTM in
theorem tilingTilePayloadTimePolynomial {w d n : Nat} (T : Instance w d) (tile : Fin d)
    (hw : w ≤ n) (hd : d ≤ n) (hlen : (encodeGlobalTiling T).length ≤ 2500*(n+1)^7) :
    timeBound T tile ≤ (10^11 * (TilingKeyRowTM.bankSlots.length+1) *
      (StackRunSize.machineBound TilingKeyTestTM.machine+1)) * (n+1)^7 :=
  TilingTilePayloadTM.timeBound_polynomial T tile hw hd hlen

open BatchAdvice LocalArithmetization in
theorem fixedBatchSATCertificate {Input Tape : Type} [Fintype Input] [Fintype Tape] [Nonempty Tape]
    {w : Nat} (inputBits q : Nat) (hq : 0 < q) (hin : Fintype.card Input ≤ 2 ^ inputBits)
    (label : Input → Bool) (queries : Input → Tape → Fin q → BooleanCircuit w)
    (out : Input → Tape → (Fin q → Bool) → Bool)
    (hmarginal : ∀ x y j,
      eventCount Tape (fun tape => circuitSATBit (queries x tape j) = true) =
        eventCount Tape (fun tape => circuitSATBit (queries y tape j) = true))
    (hcorrect : ∀ x, (99 / 100 : ℝ) ≤ FiniteConcentration.uniformMean
      (boundedScore label (fun u tape j => circuitSATBit (queries u tape j)) out x)) :
    let t := adviceTapeCount inputBits q
    ∃ (tapes : Fin t → Tape) (threshold : Nat), ∀ x guess,
      (∃ mask assignments, checkSATCertificates (fun i => queries x (tapes i))
        (fun i => out x (tapes i)) threshold guess mask assignments = true) ↔ guess = label x :=
  BatchAdvice.fixed_batch_sat_certificate inputBits q hq hin label queries out hmarginal hcorrect

open BatchAdvice LocalArithmetization in
theorem affineBatchSATCertificate {Input F Tape : Type}
    [Fintype Input] [Field F] [Fintype F] [Fintype Tape] [Nonempty Tape] {n w : Nat}
    (inputBits q : Nat) (hq : 0 < q) (hin : Fintype.card Input ≤ 2 ^ inputBits)
    (cs : List Constraint) (witnessSlots : Nat) (embed : Input → (Fin n → F))
    (nodes : Fin (degreeBound cs + 1) → F) (hnodes : Function.Injective nodes)
    (hnonzero : ∀ j, nodes j ≠ 0)
    (queries : Fin (degreeBound cs + 1) → (Fin n → F) → Tape → Fin q → BooleanCircuit w)
    (respond : Fin (degreeBound cs + 1) → (Fin n → F) → Tape → (Fin q → Bool) → F)
    (readBit : F → Bool) (errors : Nat)
    (herror : ∀ j u, eventCount Tape (fun tape =>
      respond j u tape (fun pos => circuitSATBit (queries j u tape pos)) ≠ inputValue cs witnessSlots u) ≤ errors)
    (hbudget : 100 * (degreeBound cs + 1) * errors ≤ Fintype.card Tape) :
    let t := adviceTapeCount inputBits ((degreeBound cs + 1) * q)
    ∃ (tapes : Fin t → ((Fin n → F) × Tape)) (threshold : Nat), ∀ x guess,
      (∃ mask assignments,
          checkSATCertificates (fun i => affineBatchQueries nodes queries (embed x) (tapes i))
            (fun i => affineBatchOut nodes respond readBit (embed x) (tapes i))
            threshold guess mask assignments = true) ↔ guess = readBit (inputValue cs witnessSlots (embed x)) :=
  BatchAdvice.affine_batch_sat_certificate inputBits q hq hin cs witnessSlots embed nodes hnodes hnonzero queries respond readBit errors herror hbudget

open LocalArithmetization LocalArithmetization.CoordinateCircuit OracleDecision in
theorem certifiedCoordinatePathResources {F W : Type} [Field F] [DecidableEq F] [Module (ZMod 2) F] {h : Nat} (field : List F) (hfield : 0 < field.length)
    (code : F ≃ (Fin h → Bool)) (basis : Module.Basis (Fin h) (ZMod 2) F)
    (coords : Fin h → F →+ ZMod 2) (cs : List Constraint) (hlocal : ∀ c ∈ cs, c.arity ≤ 3)
    (nodes : Fin (degreeBound cs + 1) → F)
    (verify : CircuitQuery → Bool → W → Bool) (hstrong : NoConflictingAnswers verify)
    (history : List F) (r : Nat) (tape : Fin r → F) (claim : F) (reply : Bool)
    (hcert : CertifiedOutput verify (checkerDecision field code basis coords cs nodes history tape claim) reply) :
    let tree := checkerDecision field code basis coords cs nodes history tape claim
    ∃ path, checkTranscript verify tree path = some reply ∧ path.length ≤ r * ((degreeBound cs + 1) * h) ∧
      ∀ q ∈ tree.trace (completedAnswer verify),
        (ActualRankEncoding.encodeCircuit q.2).length ≤ queryWordBound r cs.length h field.length :=
  CoordinateCircuit.certified_coordinate_path_resources field hfield code basis coords cs hlocal nodes verify hstrong history r tape claim reply hcert

open GridTiling GridTiling.FixedTilingInput ThresholdEncoding Turing StateTransition in
theorem fixedTilingWrapLength (rules : TilingInput) (bits : List Bool) :
    (wrap rules bits).length ≤ bits.length + (header rules).length :=
  GridTiling.FixedTilingInput.wrap_length rules bits

open GridTiling GridTiling.FixedTilingInput ThresholdEncoding Turing StateTransition in
theorem fixedTilingGlobalThreshold (rules : TilingInput) (bits : List Bool) :
    GlobalRankEncoding.Language (reduceTilingGlobal (wrap rules bits)) ↔
      0 < readNat bits ∧ FullTiling ({ rules with side := readNat bits } : TilingInput).grid :=
  GridTiling.FixedTilingInput.to_global_threshold rules bits

open GridTiling GridTiling.FixedTilingInput ThresholdEncoding Turing StateTransition in
theorem fixedTilingActualThreshold (rules : TilingInput) (bits : List Bool) :
    ActualRankEncoding.Language (reduceTilingActual (wrap rules bits)) ↔
      0 < readNat bits ∧ FullTiling ({ rules with side := readNat bits } : TilingInput).grid :=
  GridTiling.FixedTilingInput.to_actual_threshold rules bits

open GridTiling GridTiling.FixedTilingInput ThresholdEncoding Turing StateTransition in
theorem fixedTilingWrapMachine (rules : TilingInput) (bits : List Bool) :
    ∃ c, Nonempty (EvalsToInTime (machine rules).step (initList (machine rules) bits) (some c) (2 * (bits.length + 1))) ∧
      (machine rules).step c = none ∧ c.stk .output = wrap rules bits :=
  GridTiling.FixedTilingInput.wrap_machine rules bits

open RankVerifierTape StateTransition Turing in
theorem actualRankExponentialWitnessClock : ∃ C : Nat, ∀ input : List Bool, ActualRankEncoding.Language input ↔
    ∃ witness b, witness.length ≤ 2 ^ (20 * input.length + C) ∧
      Nonempty (EvalsToInTime (TM1.step program) (initial input witness) (some b) (2 ^ (20 * input.length + C))) ∧
      TM1.step program b = none ∧ accepted b = true :=
  RankVerifierTape.language_exponential_clock

open RankVerifierTape StateTransition Turing in
theorem globalRankExponentialWitnessClock : ∃ C : Nat, ∀ input : List Bool, GlobalRankEncoding.Language input ↔
    ∃ witness b, witness.length ≤ 2 ^ (100 * input.length + C) ∧
      Nonempty (EvalsToInTime (TM1.step program) (globalInitial input witness) (some b)
        (2 ^ (100 * input.length + C))) ∧ TM1.step program b = none ∧ accepted b = true :=
  RankVerifierTape.global_language_exponential_clock

open BinaryIrreducible in
theorem binaryMonicCandidateCount (n : Nat) : (candidates n).length = 2 ^ n :=
  BinaryIrreducible.candidates_length n

open BinaryIrreducible in
theorem binaryMonicProductCount (n : Nat) : (candidateProducts n).length = (n - 1) * 2 ^ n :=
  BinaryIrreducible.candidate_products_length n

open BinaryIrreducible in
theorem binaryFindMonicIrreducible (n : Nat) (hn : 0 < n) :
    ∃ v : Fin n → ZMod 2, findMonicIrreducible n = some v ∧ (monicCandidate n v).Monic ∧
      (monicCandidate n v).natDegree = n ∧ Irreducible (monicCandidate n v) :=
  BinaryIrreducible.find_monic_irreducible_spec n hn

open BinaryIrreducible BinaryResidue in
theorem binaryCoefficientReduction {h : Nat} (modulus : Coefficients h) (steps : Nat)
    (p : (ZMod 2)[X]) (hbound : ∀ i, h + steps ≤ i → p.coeff i = 0) :
    polynomialOfVector h (fun i => reduceCoeffs modulus steps p.coeff i) = p %ₘ monicCandidate h modulus :=
  BinaryResidue.reduce_coefficients_remainder modulus steps p hbound

open BinaryIrreducible BinaryResidue in
theorem binaryCoefficientAddition {h : Nat} (a b : Coefficients h) :
    polynomialOfVector h (BinaryResidue.add a b) = polynomialOfVector h a + polynomialOfVector h b :=
  BinaryResidue.evaluate_add a b

open BinaryIrreducible BinaryResidue in
theorem binaryResidueMultiplication {h : Nat} (hh : 0 < h) (modulus a b : Coefficients h) :
    AdjoinRoot.mk (monicCandidate h modulus) (polynomialOfVector h (multiply modulus a b)) =
      AdjoinRoot.mk (monicCandidate h modulus) (polynomialOfVector h a) *
      AdjoinRoot.mk (monicCandidate h modulus) (polynomialOfVector h b) :=
  BinaryResidue.quotient_multiply hh modulus a b

open BinaryIrreducible BinaryResidue in
theorem binaryResidueEncoding {h : Nat} (modulus : Coefficients h) :
    Function.Bijective (quotientValue modulus) :=
  BinaryResidue.quotient_value_bijective modulus

open BinaryIrreducible BinaryResidue in
theorem binaryResidueAddition {h : Nat} (modulus a b : Coefficients h) :
    quotientValue modulus (BinaryResidue.add a b) = quotientValue modulus a + quotientValue modulus b :=
  BinaryResidue.quotient_add modulus a b

open BinaryIrreducible BinaryResidue in
theorem binaryResidueZero {h : Nat} (modulus : Coefficients h) : quotientValue modulus (fun _ => 0) = 0 :=
  BinaryResidue.quotient_zero modulus

open BinaryIrreducible BinaryResidue in
theorem binaryResidueOne {h : Nat} (hh : 0 < h) (modulus : Coefficients h) :
    quotientValue modulus (oneCoeffs h) = 1 :=
  BinaryResidue.quotient_one hh modulus

open BinaryIrreducible BinaryResidue in
theorem binaryResidueInverse {h : Nat} (hh : 0 < h) (modulus a : Coefficients h)
    [hirr : Fact (Irreducible (monicCandidate h modulus))] :
    quotientValue modulus (inverse modulus a) = (quotientValue modulus a)⁻¹ :=
  BinaryResidue.quotient_inverse hh modulus a

open BinaryIrreducible BinaryResidue LocalArithmetization in
theorem binaryResidueInterpolation {h D : Nat} (hh : 0 < h) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))]
    (nodes samples : Fin (D + 1) → Coefficients h) (point : Coefficients h) :
    quotientValue modulus (interpolateValue modulus nodes samples point) =
      (sampleInterpolation (fun i => quotientValue modulus (nodes i)) (fun i => quotientValue modulus (samples i))).eval
        (quotientValue modulus point) :=
  BinaryResidue.quotient_interpolate_value hh modulus nodes samples point

open RankNondeterministic in
theorem actualRankNondeterministicClock (input : List Bool) :
    ActualRankEncoding.Language input ↔ AcceptsWithin false input (2 ^ (10 * input.length + 30)) :=
  RankNondeterministic.actual_language input

open RankNondeterministic in
theorem globalRankNondeterministicClock (input : List Bool) :
    GlobalRankEncoding.Language input ↔ AcceptsWithin true input (2 ^ (50 * input.length + 31)) :=
  RankNondeterministic.global_language input

open GridTiling ThresholdEncoding StateTransition in
theorem tilingParsedFieldBounds {raw : List Bool} {f : TilingInputTM.Fields} (parsed : TilingInputTM.read raw = some f) :
    f.corner < f.tiles ∧ f.rules.length = 2*(f.tiles*f.tiles) ∧ f.tiles ≤ raw.length ∧ f.side.length ≤ raw.length :=
  GridTiling.parsed_fields_bounds parsed

open GridTiling ThresholdEncoding StateTransition in
theorem tilingParsedRulesExact {raw : List Bool} {f : TilingInputTM.Fields} (parsed : TilingInputTM.read raw = some f) :
    ∃ cornerFits : f.corner < f.tiles,
      let d := f.tiles
      let I : TilingInput := ⟨d, readNat f.side, ⟨f.corner, cornerFits⟩,
        readTable f.rules, readTable (f.rules.drop (d*d))⟩
      readTilingInput raw = some I ∧
        encodeTable I.horizontal = f.rules.take (d*d) ∧ encodeTable I.vertical = f.rules.drop (d*d) :=
  GridTiling.parsed_rules_exact parsed

open GridTiling ThresholdEncoding StateTransition in
theorem tilingSplitParsedRulesTM {raw : List Bool} {f : TilingInputTM.Fields} (parsed : TilingInputTM.read raw = some f) :
    Nonempty (EvalsToInTime RankHeaderTM.machine.step
      (RankHeaderTM.ready (.row false) {
        source := f.rules
        width := List.replicate f.tiles ()
        positiveRows := List.replicate f.tiles () })
      (some (RankHeaderTM.headerFinal ⟨f.tiles, f.rules.take (f.tiles*f.tiles), f.rules.drop (f.tiles*f.tiles)⟩))
      (f.tiles*(2*f.tiles+3)+f.tiles*f.tiles+3)) :=
  GridTiling.run_split_parsed_rules parsed

open StackSnapshotTM StateTransition in
theorem finiteStackSnapshotTM {K : Type} {Γ : K → Type} [DecidableEq K] [(k : K) → Inhabited (Γ k)]
    [Fintype K] [(k : K) → Fintype (Γ k)] (slots : List K) (unique : slots.Nodup)
    (input output : K) (src dst : Bank Γ) (bound : Nat) (hlen : ∀ i, (src i).length ≤ bound) :
    Nonempty (EvalsToInTime (machine slots input output (Γ := Γ)).step
      (ready slots (0,false) src (fun _ => []) dst) (some (config slots none src (fun _ => []) (targets slots src dst)))
      (slots.length*(2*(bound+1))+1)) :=
  StackSnapshotTM.run_snapshot slots unique input output src dst bound hlen

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit in
theorem binaryResidueLocalExtension {h arity : Nat} (hh : 0 < h) (modulus : Coefficients h)
    (accepts : (Fin arity → Bool) → Bool) (values : Fin arity → Coefficients h) :
    quotientValue modulus (localValueCode modulus accepts values) =
      localExtension accepts (fun i => quotientValue modulus (values i)) :=
  BinaryResidue.quotient_local_value hh modulus accepts values

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit in
theorem binaryResidueTraceValue {h : Nat} (hh : 0 < h) (modulus : Coefficients h)
    (cs : List Constraint) (history : List (Coefficients h)) :
    quotientValue modulus (traceCode modulus cs history) = traceValue cs (history.map (quotientValue modulus)) :=
  BinaryResidue.quotient_trace_code hh modulus cs history

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit in
theorem binaryResidueSumCheck {h : Nat} (hh : 0 < h) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)]
    (cs : List Constraint) (nodes : Fin (degreeBound cs + 1) → Coefficients h)
    (provide : List (Coefficients h) → Nat → Fin (degreeBound cs + 1) → Coefficients h)
    (decode : Residue modulus → Coefficients h) (hdecode : ∀ x, decode (quotientValue modulus x) = x)
    (history : List (Coefficients h)) (r : Nat) (tape : Fin r → Coefficients h) (claim : Coefficients h) :
    passesSamples modulus cs nodes provide history tape claim =
      SumCheck.passes (traceValue cs) (sampleProver modulus cs nodes provide decode (history.length + r))
        (degreeBound cs) (history.map (quotientValue modulus)) (fun i => quotientValue modulus (tape i))
        (quotientValue modulus claim) :=
  BinaryResidue.passes_samples_eq hh modulus cs nodes provide decode hdecode history r tape claim

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit in
theorem binaryResidueCoordinates {h : Nat} (modulus : Coefficients h) :
    ∃ (e : Coefficients h ≃ Residue modulus) (coordinates : Fin h → Residue modulus →+ ZMod 2),
      (∀ x, e x = quotientValue modulus x) ∧ ∀ x i, coordinates i (e x) = x i :=
  BinaryResidue.quotient_coordinates_exist modulus

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit in
theorem binaryResidueCircuitCorrect {h w : Nat} {modulus : Coefficients h}
    [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)]
    (hh : 0 < h) (e : Coefficients h ≃ Residue modulus)
    (hmap : ∀ x, e x = quotientValue modulus x) (coord : Residue modulus →+ ZMod 2)
    (i : Fin h) (hspec : ∀ x, coord (e x) = x i) (cs : List Constraint) (history : List (Coefficients h)) :
    compileResidue w modulus i cs history =
      compiledCircuit w ((coefficientVectors h).map e) (residueCode e) coord cs (history.map e) :=
  BinaryResidue.compile_residue_eq (w := w) hh e hmap coord i hspec cs history

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit in
theorem binaryResidueCircuitAcceptingCount {h w : Nat} {modulus : Coefficients h}
    [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)]
    (hh : 0 < h) (e : Coefficients h ≃ Residue modulus)
    (hmap : ∀ x, e x = quotientValue modulus x) (coord : Residue modulus →+ ZMod 2)
    (i : Fin h) (hspec : ∀ x, coord (e x) = x i) (cs : List Constraint) (history : List (Coefficients h)) :
    (∑ v : Wire w cs.length h → Bool, indicator ((compileResidue w modulus i cs history).eval v = true) 1) =
      coordinateTailCount coord cs (history.map e) w :=
  BinaryResidue.compile_residue_accepting_count (w := w) hh e hmap coord i hspec cs history

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit in
theorem binaryResidueCircuitSampleCorrect {h : Nat} {modulus : Coefficients h}
    [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)]
    (hh : 0 < h) (e : Coefficients h ≃ Residue modulus)
    (hmap : ∀ x, e x = quotientValue modulus x) (coordinates : Fin h → Residue modulus →+ ZMod 2)
    (hspec : ∀ x i, coordinates i (e x) = x i) (cs : List Constraint) (candidate : ParityCircuitOracle)
    (honest : ∀ n (C : BooleanCircuit n), candidate n C =
      (((∑ v : Fin n → Bool, indicator (C.eval v = true) 1) % 2) == 1))
    (history : List (Coefficients h)) (remaining : Nat) (point : Coefficients h) :
    e (queryResidueSample modulus cs candidate history remaining point) =
      SumCheck.partialSum (traceValue cs) ((history ++ [point]).map e) remaining :=
  BinaryResidue.query_residue_sample_correct hh e hmap coordinates hspec cs candidate honest history remaining point

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit in
theorem binaryResidueCircuitSize {h w : Nat} {modulus : Coefficients h}
    [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)]
    (hh : 0 < h) (e : Coefficients h ≃ Residue modulus)
    (hmap : ∀ x, e x = quotientValue modulus x) (coord : Residue modulus →+ ZMod 2)
    (i : Fin h) (hspec : ∀ x, coord (e x) = x i) (cs : List Constraint)
    (hlocal : ∀ c ∈ cs, c.arity ≤ 3) (history : List (Coefficients h)) :
    (compileResidue w modulus i cs history).formulaNodes ≤
      5 + 2 * h + cs.length * (1 + (2 ^ h) ^ 4 * (11 + 4 * h)) + (2 ^ h) * (1 + 2 * h) :=
  BinaryResidue.compile_residue_circuit_size (w := w) hh e hmap coord i hspec cs hlocal history

open GridTiling GridTiling.Boundary in
theorem tilingFourCornersForceBoundary {α : Type} {n : Nat} {R : Rules α} {t : Fin n → Fin n → Tile α} (ok : Valid R t) (hn : 1 < n) :
    (∀ i j, i.val = 0 → Middle j → t i j = .north) ∧
    (∀ i j, i.val + 1 = n → Middle j → t i j = .south) ∧
    (∀ i j, Middle i → j.val = 0 → t i j = .west) ∧
    (∀ i j, Middle i → j.val + 1 = n → t i j = .east) ∧
    ∀ i j, Middle i → Middle j → ∃ a, t i j = .interior a :=
  GridTiling.Boundary.forced_boundary ok hn

open GridTiling GridTiling.Boundary in
theorem tilingBorderedLanguage {α : Type} [Fintype α] (R : Rules α) (n : Nat)
    (code : Tile α ≃ Fin (Fintype.card (Tile α))) :
    FullTiling (input R n code).grid ↔ ∃ t : Fin n → Fin n → Tile α, Valid R t :=
  GridTiling.Boundary.language R n code

open GridTiling ThresholdEncoding StateTransition Turing GridTiling.TilingTileAdvanceTM in
theorem tilingAdvanceTileTM {w d : Nat} (T : Instance w d) (tile : Fin d) (h : tile.val+1 < d)
    (words : TilingLegalTM.Bound → List Bool) :
    machine.step (origin T tile words) = some (config none
      { advanced := true, counted := tile.val < T.cornerTile.val, corner := tile.val+1 == T.cornerTile.val }
      (TilingTilePayloadTM.start T ⟨tile.val+1,h⟩ words).stk (d-(tile.val+1)-1) (T.cornerTile.val-(tile.val+1))) :=
  GridTiling.TilingTileAdvanceTM.step_next_tile T tile h words

open GridTiling ThresholdEncoding StateTransition Turing GridTiling.TilingTileAdvanceTM in
theorem tilingFinishTilesTM {w d : Nat} (T : Instance w d) (tile : Fin d) (h : tile.val+1 = d)
    (words : TilingLegalTM.Bound → List Bool) :
    machine.step (origin T tile words) = some (config none {}
      (TilingTilePayloadTM.start T tile words).stk 0 (T.cornerTile.val-tile.val)) :=
  GridTiling.TilingTileAdvanceTM.step_final_tile T tile h words

open GridTiling ThresholdEncoding StateTransition Turing GridTiling.TilingTilePayloadTM in
theorem tilingTileSeedLength {w d : Nat} (T : Instance w d) (tile : Fin d) (words : TilingLegalTM.Bound → List Bool)
    (hlen : ∀ k, (words k).length = w) (k : Stack) : ((start T tile words).stk k).length ≤ queryCount w d :=
  GridTiling.TilingTilePayloadTM.start_tape_length T tile words hlen k

open GridTiling GridTiling.TilingTileRowsTM ThresholdEncoding StateTransition Turing in
theorem tilingTileRowsEncoding {w d : Nat} (T : Instance w d) :
    rowsFrom T 0 = (TilingRecordFrameTM.formulaRows T).flatMap TilingRecordFrameTM.Row.marked :=
  GridTiling.TilingTileRowsTM.rowsFrom_zero T

open GridTiling GridTiling.TilingTileRowsTM ThresholdEncoding StateTransition Turing in
theorem tilingRunTileRowsTM {w d : Nat} (T : Instance w d) (words : TilingLegalTM.Bound → List Bool)
    (hlen : ∀ k, (words k).length = w) (hs : readNat (words .side) = T.side)
    (hp : readNat (words .previous) = T.side-1) (hone : 0 < w → readNat (words .one) = 1)
    (seedBound tileClock : Nat)
    (fits : ∀ (tile : Fin d) k, ((TilingTilePayloadTM.start T tile words).stk k).length ≤ seedBound)
    (tick : ∀ (tile : Fin d), TilingTilePayloadTM.timeBound T tile ≤ tileClock) :
    ∃ stopped, Nonempty (EvalsToInTime machine.step (start T (firstTile T) words) (some stopped)
          (d*cycleBound seedBound tileClock (workBound seedBound tileClock)+((rowsFrom T 0).length+1))) ∧
      machine.step stopped = none ∧ stopped.stk .output = rowsFrom T 0 :=
  GridTiling.TilingTileRowsTM.run_tile_rows T words hlen hs hp hone seedBound tileClock fits tick

open GridTiling GridTiling.TilingTileRowsTM ThresholdEncoding StateTransition Turing in
theorem tilingRunTileRowsPolynomial {w d n : Nat} (T : Instance w d) (words : TilingLegalTM.Bound → List Bool)
    (hlen : ∀ k, (words k).length = w) (hs : readNat (words .side) = T.side)
    (hp : readNat (words .previous) = T.side-1) (hone : 0 < w → readNat (words .one) = 1)
    (hw : w ≤ n) (hd : d ≤ n) (size : (encodeGlobalTiling T).length ≤ 2500*(n+1)^7)
    (tileCoefficient : Nat)
    (tick : ∀ tile, TilingTilePayloadTM.timeBound T tile ≤ tileCoefficient * (n+1)^7) :
    ∃ stopped, Nonempty (EvalsToInTime machine.step (start T (firstTile T) words) (some stopped)
          (rowsClockCoefficient tileCoefficient*(n+1)^8)) ∧ machine.step stopped = none ∧
      stopped.stk .output = (TilingRecordFrameTM.formulaRows T).flatMap TilingRecordFrameTM.Row.marked :=
  GridTiling.TilingTileRowsTM.run_tile_rows_polynomial T words hlen hs hp hone hw hd size tileCoefficient tick

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit OracleDecision StateTransition in
theorem binaryResidueCheckerEvaluation {h : Nat} (modulus : Coefficients h) (cs : List Constraint)
    (nodes : Fin (degreeBound cs + 1) → Coefficients h) (answer : CircuitQuery → Bool)
    (history : List (Coefficients h)) (r : Nat) (tape : Fin r → Coefficients h) (claim : Coefficients h) :
    (encodedCheckerDecision modulus cs nodes history tape claim).eval answer =
      passesSamples modulus cs nodes
        (fun past remaining j => queryResidueSample modulus cs (fun n C => answer ⟨n, C⟩) past remaining (nodes j))
        history tape claim :=
  BinaryResidue.encoded_checker_eval modulus cs nodes answer history r tape claim

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit OracleDecision StateTransition in
theorem binaryResidueCheckerQueryCount {h : Nat} (modulus : Coefficients h) (cs : List Constraint)
    (nodes : Fin (degreeBound cs + 1) → Coefficients h) (answer : CircuitQuery → Bool)
    (history : List (Coefficients h)) (r : Nat) (tape : Fin r → Coefficients h) (claim : Coefficients h) :
    ((encodedCheckerDecision modulus cs nodes history tape claim).trace answer).length ≤
      r * ((degreeBound cs + 1) * h) :=
  BinaryResidue.encoded_checker_query_count modulus cs nodes answer history r tape claim

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit OracleDecision StateTransition in
theorem binaryResidueCheckerWordLength {h : Nat} (hh : 0 < h) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)]
    (e : Coefficients h ≃ Residue modulus) (hmap : ∀ x, e x = quotientValue modulus x)
    (coords : Fin h → Residue modulus →+ ZMod 2) (hspec : ∀ x i, coords i (e x) = x i)
    (cs : List Constraint) (hlocal : ∀ c ∈ cs, c.arity ≤ 3)
    (nodes : Fin (degreeBound cs + 1) → Coefficients h) (answer : CircuitQuery → Bool)
    (history : List (Coefficients h)) (r : Nat) (tape : Fin r → Coefficients h) (claim : Coefficients h) :
    ∀ q ∈ (encodedCheckerDecision modulus cs nodes history tape claim).trace answer,
      (ActualRankEncoding.encodeCircuit q.2).length ≤ queryWordBound r cs.length h (2 ^ h) :=
  BinaryResidue.encoded_checker_word_bound hh modulus e hmap coords hspec cs hlocal nodes answer history r tape claim

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit OracleDecision StateTransition in
theorem guardedParityQueryClock (maxBits : Nat) (answer : List Bool → Bool)
    (fuel : Nat) (tree : OracleDecision CircuitQuery Bool) :
    Nonempty (EvalsToInTime (queryStep maxBits answer) (.running fuel tree)
      (some (.finished (runGuarded maxBits answer fuel tree))) (fuel + 1)) :=
  BinaryResidue.guarded_query_clock maxBits answer fuel tree

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit OracleDecision StateTransition in
theorem binaryResidueCheckerProtocolClock {h : Nat} (hh : 0 < h) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)]
    (e : Coefficients h ≃ Residue modulus) (hmap : ∀ x, e x = quotientValue modulus x)
    (coords : Fin h → Residue modulus →+ ZMod 2) (hspec : ∀ x i, coords i (e x) = x i)
    (cs : List Constraint) (hlocal : ∀ c ∈ cs, c.arity ≤ 3)
    (nodes : Fin (degreeBound cs + 1) → Coefficients h) (answer : List Bool → Bool)
    (history : List (Coefficients h)) (r : Nat) (tape : Fin r → Coefficients h) (claim : Coefficients h) :
    let tree := encodedCheckerDecision modulus cs nodes history tape claim
    let fuel := r * ((degreeBound cs + 1) * h)
    let maxBits := queryWordBound r cs.length h (2 ^ h)
    Nonempty (EvalsToInTime (queryStep maxBits answer) (.running fuel tree)
      (some (.finished (.returned (tree.eval (typedAnswer answer))))) (fuel + 1)) :=
  BinaryResidue.guarded_encoded_checker_runs hh modulus e hmap coords hspec cs hlocal nodes answer history r tape claim

open QueryTapeDispatch StateTransition in
theorem queryTapeDispatchClock (answer : List Bool → Bool) (word : List Bool) :
    Nonempty (EvalsToInTime (step answer) (start word) (some (.answered (answer word))) (2 * (word.length + 1) + 1)) :=
  QueryTapeDispatch.dispatch_word_clock answer word

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit OracleDecision StateTransition in
theorem binaryResidueCheckerQueryTransport {h : Nat} (hh : 0 < h) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)]
    (e : Coefficients h ≃ Residue modulus) (hmap : ∀ x, e x = quotientValue modulus x)
    (coords : Fin h → Residue modulus →+ ZMod 2) (hspec : ∀ x i, coords i (e x) = x i)
    (cs : List Constraint) (hlocal : ∀ c ∈ cs, c.arity ≤ 3)
    (nodes : Fin (degreeBound cs + 1) → Coefficients h) (answer : List Bool → Bool)
    (history : List (Coefficients h)) (r : Nat) (tape : Fin r → Coefficients h) (claim : Coefficients h) :
    ∀ q ∈ (encodedCheckerDecision modulus cs nodes history tape claim).trace (typedAnswer answer),
      let word := ActualRankEncoding.encodeCircuit q.2
      Nonempty (EvalsToInTime (QueryTapeDispatch.step answer) (QueryTapeDispatch.start word)
        (some (.answered (typedAnswer answer q))) (2 * (queryWordBound r cs.length h (2 ^ h) + 1) + 1)) :=
  BinaryResidue.encoded_checker_query_transport hh modulus e hmap coords hspec cs hlocal nodes answer history r tape claim

open Occupancy in
theorem renyiOccupationEventBound {Ω : Type} [Fintype Ω]
    {α : ℝ} (hα : 1 < α) (s : Finset Ω) {prior density : Ω → ℝ}
    (hp : ∀ x, 0 ≤ prior x) (hd : ∀ x, 0 ≤ density x) :
    eventMean s prior density ≤
      renyiMoment α prior density ^ (1 / α) * eventPrior s prior ^ ((α - 1) / α) :=
  Occupancy.renyi_event_bound hα s hp hd

open Occupancy in
theorem renyiOccupationBinaryMoment {Ω : Type} [Fintype Ω]
    {α : ℝ} (hα : 1 < α) (s : Finset Ω) {prior density : Ω → ℝ}
    (hp : ∀ x, 0 ≤ prior x) (hd : ∀ x, 0 ≤ density x)
    (hprior : mean prior (fun _ => 1) = 1) (hdensity : mean prior density = 1) :
    bernoulliMoment α (eventPrior s prior) (eventMean s prior density) ≤ renyiMoment α prior density :=
  Occupancy.renyi_binary_moment hα s hp hd hprior hdensity

open Occupancy in
theorem renyiOccupationBinaryDivergence {Ω : Type} [Fintype Ω]
    {α : ℝ} (hα : 1 < α) (s : Finset Ω) {prior density : Ω → ℝ}
    (hp : ∀ x, 0 ≤ prior x) (hd : ∀ x, 0 ≤ density x)
    (hprior : mean prior (fun _ => 1) = 1) (hdensity : mean prior density = 1) :
    Real.log (bernoulliMoment α (eventPrior s prior) (eventMean s prior density)) / (α - 1) ≤
      renyiDivergence α prior density :=
  Occupancy.renyi_binary_divergence hα s hp hd hprior hdensity

open GridTiling GridTiling.Boundary in
theorem tilingFrameInterior {α : Type} {n : Nat} {R : Rules α}
    {t : Interior n → Interior n → α} (ok : InteriorValid R t) (hn : 2 < n) :
    Valid R (framed t) :=
  GridTiling.Boundary.framed_valid ok hn

open GridTiling GridTiling.Boundary in
theorem tilingExtractInterior {α : Type} {n : Nat} {R : Rules α}
    {t : Fin n → Fin n → Tile α} (ok : Valid R t) (hn : 2 < n) :
    ∃ inner : Interior n → Interior n → α, InteriorValid R inner ∧
      ∀ i j, t i.val j.val = .interior (inner i j) :=
  GridTiling.Boundary.extract_interior ok hn

open GridTiling GridTiling.Boundary in
theorem tilingInteriorLanguage {α : Type}
    [Fintype α] (R : Rules α) (n : Nat) (hn : 2 < n)
    (code : Tile α ≃ Fin (Fintype.card (Tile α))) :
    FullTiling (input R n code).grid ↔ ∃ inner : Interior n → Interior n → α, InteriorValid R inner :=
  GridTiling.Boundary.interior_language R n hn code

open GridTiling Turing StateTransition GridTiling.TilingRuleInputTM in
theorem tilingRuleInputValidTM (raw : List Bool) (f : TilingInputTM.Fields) (parsed : TilingInputTM.read raw = some f) :
    Nonempty (EvalsToInTime machine.step (initList machine raw)
      (some ⟨none, arithmeticPhase.save TilingSideTM.clear, resultBank f⟩) (timeBound raw.length)) :=
  GridTiling.TilingRuleInputTM.run_valid_input raw f parsed

open GridTiling Turing StateTransition GridTiling.TilingRuleInputTM in
theorem tilingRuleInputInvalidTM (raw : List Bool) (bad : TilingInputTM.read raw = none) :
    ∃ stop, Nonempty (EvalsToInTime machine.step (initList machine raw) (some stop) (timeBound raw.length)) ∧
      machine.step stop = none ∧ (parsePhase.load stop.var).accepted = false :=
  GridTiling.TilingRuleInputTM.run_invalid_input raw bad

open GridTiling Turing StateTransition GridTiling.TilingRuleInputTM in
theorem tilingRuleInputArithmeticOutput (f : TilingInputTM.Fields) (k : TilingSideTM.Stack) :
    resultBank f (arithmeticSlot k) = StackPhaseLink.encodeTape arithmeticPhase k ((TilingSideTM.final f.side).stk k) :=
  GridTiling.TilingRuleInputTM.result_arithmetic f k

open GridTiling Turing StateTransition GridTiling.TilingRuleInputTM in
theorem tilingRuleInputHorizontalOutput (f : TilingInputTM.Fields) : resultBank f horizontal = f.rules.take (f.tiles*f.tiles) :=
  GridTiling.TilingRuleInputTM.result_horizontal f

open GridTiling Turing StateTransition GridTiling.TilingRuleInputTM in
theorem tilingRuleInputVerticalOutput (f : TilingInputTM.Fields) : resultBank f vertical = f.rules.drop (f.tiles*f.tiles) :=
  GridTiling.TilingRuleInputTM.result_vertical f

open GridTiling Turing StateTransition GridTiling.TilingRuleInputTM in
theorem tilingRuleInputTileCountOutput (f : TilingInputTM.Fields) : resultBank f width = countWord f :=
  GridTiling.TilingRuleInputTM.result_tile_count f

open GridTiling Turing StateTransition GridTiling.TilingRuleInputTM in
theorem tilingRuleInputCornerOutput (f : TilingInputTM.Fields) : resultBank f (.parse .corner) = List.replicate f.corner () :=
  GridTiling.TilingRuleInputTM.result_corner f

open GridTiling Turing StateTransition GridTiling.TilingTileSeedRecipe in
theorem tilingTileSeedRecipeExact {w d : Nat} (T : Instance w d) (tile : Fin d) (words : TilingLegalTM.Bound → List Bool)
    (k : TilingTilePayloadTM.Stack) :
    (recipe k).contents (value T tile words) = (TilingTilePayloadTM.start T tile words).stk k :=
  GridTiling.TilingTileSeedRecipe.recipe_exact T tile words k

open GridTiling Turing StateTransition GridTiling.TilingTileSeedLoaderTM GridTiling.TilingTileSeedRecipe in
theorem tilingRunPreparedSeedLoaderTM (f : Fields) (bound : Nat) (words : ∀ b, (f.word b).length ≤ bound) (counts : ∀ n, (f.count n).length ≤ bound) :
    Nonempty (EvalsToInTime machine.step (start f) (some (final f)) (timeBound bound)) :=
  GridTiling.TilingTileSeedLoaderTM.run_load f bound words counts

open GridTiling Turing StateTransition GridTiling.TilingTileSeedLoaderTM GridTiling.TilingTileSeedRecipe in
theorem tilingRunExactSeedLoaderTM {w d : Nat} (T : Instance w d) (tile : Fin d) (words : TilingLegalTM.Bound → List Bool)
    (hlen : ∀ k, (words k).length = w) :
    Nonempty (EvalsToInTime machine.step (start (value T tile words)) (some (final (value T tile words)))
      (timeBound (queryCount w d))) ∧
    ∀ k, (final (value T tile words)).stk (.seed k) = (TilingTilePayloadTM.start T tile words).stk k :=
  GridTiling.TilingTileSeedLoaderTM.run_exact_template T tile words hlen

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit Turing StateTransition in
theorem binaryResidueMultiplyBitTM {h : Nat} (modulus a b : Coefficients h) (i : Fin h)
    (rest : List CircuitEvalTM.Token) (results : List Bool) :
    Nonempty (EvalsToInTime CircuitEvalTM.machine.step
      (CircuitEvalTM.ready (CircuitEvalTM.encodedCircuit (multiplyBitCircuit modulus i)
        (Fin.append (vectorCode h a) (vectorCode h b)) ++ rest) [] results)
      (some (CircuitEvalTM.ready rest [] (coefficientBit (multiply modulus a b i) :: results))) (lookupClock (h + h))) :=
  BinaryResidue.multiply_bit_tm_clock modulus a b i rest results

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit Turing StateTransition in
theorem binaryResidueInverseBitTM {h : Nat} (modulus a : Coefficients h) (i : Fin h)
    (rest : List CircuitEvalTM.Token) (results : List Bool) :
    Nonempty (EvalsToInTime CircuitEvalTM.machine.step
      (CircuitEvalTM.ready (CircuitEvalTM.encodedCircuit (inverseBitCircuit modulus i) (vectorCode h a) ++ rest) [] results)
      (some (CircuitEvalTM.ready rest [] (coefficientBit (inverse modulus a i) :: results))) (lookupClock h)) :=
  BinaryResidue.inverse_bit_tm_clock modulus a i rest results

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit Turing StateTransition in
theorem binaryResidueInterpolationRawWordLength {h D : Nat} (modulus : Coefficients h)
    (nodes samples : Fin (D + 1) → Coefficients h) (point : Coefficients h) (i : Fin h) :
    (RawCircuitTM.input (interpolationInput point samples)
      (ActualRankEncoding.encodeCircuit (interpolationBitCircuit modulus nodes i))).length ≤ interpolationRawWordBound h D :=
  BinaryResidue.interpolation_raw_word_bound modulus nodes samples point i

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit Turing StateTransition in
theorem binaryResidueInterpolationRawTM {h D : Nat} (modulus : Coefficients h)
    (nodes samples : Fin (D + 1) → Coefficients h) (point : Coefficients h) (i : Fin h) :
    Nonempty (TM2OutputsInTime RawCircuitTM.machine
      (RawCircuitTM.input (interpolationInput point samples)
        (ActualRankEncoding.encodeCircuit (interpolationBitCircuit modulus nodes i)))
      (some [coefficientBit (interpolateValue modulus nodes samples point i)])
      (interpolationRawClock h D)) :=
  BinaryResidue.interpolation_bit_raw_tm_clock modulus nodes samples point i

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit Turing StateTransition in
theorem binaryResidueQueryTemplateCorrect {h : Nat} (w : Nat) (modulus : Coefficients h) (coord : Fin h)
    (cs : List Constraint) (history : List (Coefficients h)) :
    let slots := residueQueryTemplate w modulus coord cs history.length
    QueryTemplateTM.fill (slots.map slotStatus) (slots.filterMap (slotComparison history)) =
      some (ActualRankEncoding.encodeCircuit (compileResidue w modulus coord cs history)) :=
  BinaryResidue.fill_residue_query_template w modulus coord cs history

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit Turing StateTransition in
theorem binaryResidueQueryTemplateTM {h : Nat} (w : Nat) (modulus : Coefficients h) (coord : Fin h)
    (cs : List Constraint) (history : List (Coefficients h)) :
    let slots := residueQueryTemplate w modulus coord cs history.length
    let word := ActualRankEncoding.encodeCircuit (compileResidue w modulus coord cs history)
    Nonempty (StateTransition.EvalsToInTime QueryTemplateTM.machine.step
      (QueryTemplateTM.start (slots.map slotStatus) (slots.filterMap (slotComparison history)))
      (some (QueryTemplateTM.final word)) (2 * word.length + 2)) :=
  BinaryResidue.residue_query_template_tm_clock w modulus coord cs history

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit Turing StateTransition in
theorem binaryResidueHistoryComparisonTM {h : Nat} (history : List (Coefficients h)) (slots : List (QuerySlot h)) :
    Nonempty (TM2OutputsInTime CircuitEvalTM.machine
      ((historyComparisonJobs history slots).flatMap CircuitEvalTM.Invocation.code)
      (some (slots.filterMap (slotComparison history))) (slots.length * historyCompareClock h history.length + 1)) :=
  BinaryResidue.history_comparisons_tm_clock history slots

open OracleDiagonal OracleDiagonal.ClockedVerifier in
theorem clockedVerifierAcceptsIffTrace {C : Type}
    (step : Program C) (O : Oracle) (space time : Nat) (c : C) :
    accepts step O space time c ↔ ∃ tests ∈ traces step space time c, agrees O tests :=
  OracleDiagonal.ClockedVerifier.accepts_iff_trace step O space time c

open OracleDiagonal OracleDiagonal.ClockedVerifier in
theorem clockedVerifierTraceBounds {C : Type}
    (step : Program C) (space time : Nat) (c : C) (tests : Tests)
    (member : tests ∈ traces step space time c) :
    tests.length ≤ time ∧ ∀ item ∈ tests, item.1.length ≤ space :=
  OracleDiagonal.ClockedVerifier.trace_bounds step space time c tests member

open OracleDiagonal OracleDiagonal.ClockedVerifier in
theorem clockedVerifierQueryTruth {C : Type}
    (step : Program C) (O : Oracle) (space time : Nat) (c : C) :
    (query step time space c).truth O ↔ accepts step O space time c :=
  OracleDiagonal.ClockedVerifier.query_truth step O space time c

open QuantumQuery.GateCircuit in
theorem localQuantumCircuitIsometry {G : Type} {library : Library G} {n : Nat}
    (gates : List (Call library n)) : Isometry (eval gates) :=
  QuantumQuery.GateCircuit.eval_isometry gates

open QuantumQuery.GateCircuit in
theorem localQuantumCircuitZero {G : Type} {library : Library G} {n : Nat}
    (gates : List (Call library n)) : eval gates 0 = 0 :=
  QuantumQuery.GateCircuit.eval_zero gates

open OracleDiagonal OracleDiagonal.QuantumOracleCircuit QuantumQuery.GateCircuit in
theorem quantumCircuitQuerySemantics {G V C : Type} {library : Library G} {wires : Nat}
    (verifiers : VerifierLibrary V C) (s : Stage library V wires)
    (bits : Bits s.layout.addressBits) (O : Oracle) :
    (s.question verifiers bits).truth O ↔
      match s.kind with
      | .direct => O (decodeAddress bits) = true
      | .verifier code => ClockedVerifier.accepts (verifiers.step code) O
          (verifiers.space code s.layout.addressBits) (verifiers.time code s.layout.addressBits)
          (verifiers.initial code (decodeAddress bits)) :=
  OracleDiagonal.QuantumOracleCircuit.Stage.question_semantics verifiers s bits O

open OracleDiagonal OracleDiagonal.QuantumOracleCircuit QuantumQuery.GateCircuit in
theorem quantumCircuitRealizesTrial {G V C : Type} {library : Library G} {wires : Nat}
    (verifiers : VerifierLibrary V C) (p : Program library V wires) :
    ∃ trial : LayerTrial (Bits wires),
      trial.stages = p.stages.length ∧ trial.clock = p.clock verifiers ∧
      trial.paidRounds = p.paidRounds ∧
      (∀ t, (trial.batch t).width = (p.stage t).layout.width ∧
        (trial.batch t).budget = (p.stage t).budget verifiers) ∧
      ∀ q O, trial.score q O = p.score verifiers q O :=
  OracleDiagonal.QuantumOracleCircuit.realizes_trial verifiers p

open OracleDiagonal OracleDiagonal.QuantumOracleCircuit QuantumQuery.GateCircuit in
theorem quantumProgramDescriptionsCountable {G V : Type} {library : Library G}
    [Finite G] [Countable V] :
    Countable ((n : Nat) × Program library V n) :=
  OracleDiagonal.QuantumOracleCircuit.circuitDescriptions_countable

open OracleDiagonal OracleDiagonal.QuantumOracleCircuit OracleDiagonal.UniformQuantumCircuit QuantumQuery.GateCircuit Nat.Partrec Turing StateTransition in
theorem uniformQuantumCircuitDecode {G V : Type} [Encodable G] [Encodable V]
    (library : Library G) (generator : Code) (q : Nat)
    (number : Nat) (raw : CircuitCode) (description : (wires : Nat) × Program library V wires)
    (generated : number ∈ generator.eval q) (decoded : Encodable.decode number = some raw)
    (parsed : readCircuit library raw = some description) :
    circuitAt library generator q = description :=
  OracleDiagonal.UniformQuantumCircuit.circuitAt_of_generated library generator q number raw description generated decoded parsed

open OracleDiagonal OracleDiagonal.QuantumOracleCircuit OracleDiagonal.UniformQuantumCircuit QuantumQuery.GateCircuit Nat.Partrec Turing StateTransition in
theorem uniformQuantumCircuitSeparation {G V C : Type} [Encodable G] [Encodable V]
    (library : Library G) (verifiers : VerifierLibrary V C) :
    ∃ O : Oracle, ∀ generator : Code, TotalCircuitCode (V := V) library generator →
      PolynomialResources library verifiers generator → SublogRounds (V := V) library generator →
      ∀ floor, ∃ q ≥ floor, UniformQuantumCircuit.score library verifiers generator q O < 2 / 3 :=
  OracleDiagonal.UniformQuantumCircuit.uniform_circuit_separation library verifiers

open OracleDiagonal OracleDiagonal.QuantumOracleCircuit OracleDiagonal.UniformQuantumCircuit QuantumQuery.GateCircuit Nat.Partrec Turing StateTransition in
theorem onePaidQuantumBatchSublog {G V : Type} [Encodable G] [Encodable V]
    (library : Library G) (generator : Code)
    (oneBatch : ∀ q, ((circuitAt (V := V) library generator q).2).paidRounds ≤ 1) :
    SublogRounds (V := V) library generator :=
  OracleDiagonal.UniformQuantumCircuit.one_paid_batch_sublog library generator oneBatch

open OracleDiagonal OracleDiagonal.QuantumOracleCircuit OracleDiagonal.UniformQuantumCircuit QuantumQuery.GateCircuit Nat.Partrec Turing StateTransition in
theorem relativeUniformCircuitSeparation {G V C : Type} [Encodable G] [Encodable V]
    (library : Library G) (verifiers : VerifierLibrary V C) :
    ∃ O : Oracle,
      (∀ word : Word, ∃ c, Nonempty (EvalsToInTime (RawClassicalLayerBisection.step O)
        (initList RawClassicalLayerBisection.machine word) (some c) (RawClassicalLayerBisection.clock word.length)) ∧
        RawClassicalLayerBisection.step O c = Option.none ∧
        ((ThresholdEncoding.readNat (c.stk .output) % 2) == 1) = RawClassicalLayerBisection.language O word) ∧
      (∀ generator : Code, TotalCircuitCode (V := V) library generator → PolynomialResources library verifiers generator →
        SublogRounds (V := V) library generator → ∀ floor, ∃ q ≥ floor,
          UniformQuantumCircuit.score library verifiers generator q O < 2 / 3) :=
  OracleDiagonal.relative_circuit_separation library verifiers

open OracleDiagonal OracleDiagonal.QuantumOracleCircuit OracleDiagonal.UniformQuantumCircuit QuantumQuery.GateCircuit Nat.Partrec Turing StateTransition in
theorem relativeUniformOneBatchSeparation {G V C : Type} [Encodable G] [Encodable V]
    (library : Library G) (verifiers : VerifierLibrary V C) :
    ∃ O : Oracle, ∀ generator : Code, TotalCircuitCode (V := V) library generator →
      PolynomialResources library verifiers generator →
        (∀ q, ((circuitAt (V := V) library generator q).2).paidRounds ≤ 1) →
        ∀ floor, ∃ q ≥ floor, UniformQuantumCircuit.score library verifiers generator q O < 2 / 3 :=
  OracleDiagonal.relative_one_batch_separation library verifiers

open OracleDiagonal OracleDiagonal.ClockedLayerThreshold in
theorem clockedOrderedLayerThreshold (q cut : Nat) (O : Oracle) : (query q cut).answer O = layerThreshold q cut O :=
  OracleDiagonal.ClockedLayerThreshold.query_answer q cut O

open OracleDiagonal OracleDiagonal.ClockedLayerThreshold in
theorem clockedOrderedLayerOneTest (q cut : Nat) (tests : ClockedVerifier.Tests)
    (member : tests ∈ ClockedVerifier.traces (step q cut) (6 * q + 1) (4 * q + 1) (initial q cut)) :
    tests.length ≤ 1 :=
  OracleDiagonal.ClockedLayerThreshold.at_most_one_test q cut tests member

open OracleDiagonal OracleDiagonal.ClassicalLayerBisection in
theorem classicalLayerBisectionCalls (q : Nat) (O : Oracle) :
    ((rankSearch 0 q).trace (fun cut => (ClockedLayerThreshold.query q cut).answer O)).length = q ∧
      ∀ cut ∈ (rankSearch 0 q).trace (fun cut => (ClockedLayerThreshold.query q cut).answer O),
        0 < cut ∧ cut < 2 ^ q ∧ (ClockedLayerThreshold.query q cut).budget = 4 * q + 1 ∧
          (ClockedLayerThreshold.query q cut).clock = 6 * q + 1 :=
  OracleDiagonal.ClassicalLayerBisection.calls q O

open OracleDiagonal OracleDiagonal.RawClassicalLayerBisection StateTransition Turing in
theorem rawOrderedLayerQueryReply (O : Oracle) (q : Nat) (bits : Word) :
    answer O (ThresholdEncoding.unary q ++ bits) =
      (ClockedLayerThreshold.query q (ThresholdEncoding.readNat bits)).answer O :=
  OracleDiagonal.RawClassicalLayerBisection.answer_tagged O q bits

open OracleDiagonal OracleDiagonal.RawClassicalLayerBisection StateTransition Turing in
theorem rawOrderedLayerLanguageUnary (O : Oracle) (q : Nat) :
    language O (List.replicate q true) = orderedLayerLabel q O :=
  OracleDiagonal.RawClassicalLayerBisection.language_unary O q

open OracleDiagonal OracleDiagonal.RawClassicalLayerBisection StateTransition Turing in
theorem rawClassicalOrderedLayerBisection (O : Oracle) (word : Word) :
    ∃ c, Nonempty (EvalsToInTime (step O) (initList machine word) (some c) (clock word.length)) ∧
      step O c = none ∧ ((ThresholdEncoding.readNat (c.stk .output) % 2) == 1) = language O word :=
  OracleDiagonal.RawClassicalLayerBisection.run O word

open GridTiling GridTiling.TilingSeedCompilerTM StateTransition Turing ThresholdEncoding in
theorem tilingSeedCompilerTemplate {raw : List Bool} {f : TilingInputTM.Fields} (parsed : TilingInputTM.read raw = some f)
    (hc : f.corner < f.tiles) (k : TilingTilePayloadTM.Stack) :
    let I := decoded f hc
    seedBank f (.seed k) = (TilingTilePayloadTM.start I.grid (TilingTileRowsTM.firstTile I.grid) (canonicalWords f)).stk k :=
  GridTiling.TilingSeedCompilerTM.seed_at parsed hc k

open GridTiling GridTiling.TilingSeedCompilerTM StateTransition Turing ThresholdEncoding in
theorem tilingRunSeedCompilerTM (raw : List Bool) (f : TilingInputTM.Fields) (parsed : TilingInputTM.read raw = some f) :
    Nonempty (EvalsToInTime machine.step (initList machine raw) (some (final f)) (timeBound raw.length)) :=
  GridTiling.TilingSeedCompilerTM.run_seed_compiler raw f parsed

open GridTiling GridTiling.TilingSeedCompilerTM StateTransition Turing ThresholdEncoding in
theorem tilingInvalidSeedCompilerTM (raw : List Bool) (bad : TilingInputTM.read raw = none) :
    ∃ stop, Nonempty (EvalsToInTime machine.step (initList machine raw) (some stop) (timeBound raw.length)) ∧
      machine.step stop = none ∧ ∃ p : TilingInputTM.Register, stop.var = .inl (.inl p) :=
  GridTiling.TilingSeedCompilerTM.run_invalid_seed raw bad

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit LocalArithmetization.BinarySumCheckField StateTransition ResidueQueryRuntime in
theorem binaryResidueQueryRuntimeClock {h : Nat} (hh : 0 < h) (free : Nat)
    (modulus : Coefficients h) [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)]
    (e : Coefficients h ≃ Residue modulus) (hmap : ∀ x, e x = quotientValue modulus x)
    (coord : Residue modulus →+ ZMod 2) (i : Fin h) (hspec : ∀ x, coord (e x) = x i)
    (cs : List Constraint) (hlocal : ∀ c ∈ cs, c.arity ≤ 3) (history : List (Coefficients h)) :
    let slots := residueQueryTemplate free modulus i cs history.length
    let bits := List.ofFn (historyBits history)
    let program := historyProgramPattern history.length slots
    let word := ActualRankEncoding.encodeCircuit (compileResidue free modulus i cs history)
    Nonempty (EvalsToInTime machine.step (start program bits (slots.map slotStatus)) (some (final bits word))
      (runtimeClockBound h history.length (queryWordBound free cs.length h (2 ^ h)))) :=
  ResidueQueryRuntime.produce_query_from_history_poly_clock hh free modulus e hmap coord i hspec cs hlocal history

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit LocalArithmetization.BinarySumCheckField StateTransition in
theorem binaryResidueCheckerModulusAndNodes (r D : Nat) :
    ∃ modulus : Coefficients (width r D), checkerModulus r D = some modulus ∧
      Irreducible (monicCandidate (width r D) modulus) ∧
      Function.Injective (selectNonzeroNodes (width r D) D) ∧
      ∀ i, quotientValue modulus (selectNonzeroNodes (width r D) D i) ≠ 0 :=
  BinaryResidue.checker_modulus_and_nodes r D

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit LocalArithmetization.BinarySumCheckField StateTransition in
theorem binaryConstructedResidueCheckerComplete (cs : List Constraint) (r : Nat) (candidate : ParityCircuitOracle)
    (honest : ∀ n (C : BooleanCircuit n), candidate n C =
      (((∑ v : Fin n → Bool, indicator (C.eval v = true) 1) % 2) == 1))
    (modulus : Coefficients (width r (degreeBound cs))) [Fact (Irreducible (monicCandidate _ modulus))]
    (hmod : checkerModulus r (degreeBound cs) = some modulus)
    (history : List (Coefficients (width r (degreeBound cs))))
    (tape : Fin r → Coefficients (width r (degreeBound cs))) (claim : Coefficients (width r (degreeBound cs)))
    (hclaim : quotientValue modulus claim = SumCheck.partialSum (traceValue cs) (history.map (quotientValue modulus)) r) :
    runConstructedChecker cs r candidate history tape claim = some true :=
  BinaryResidue.run_constructed_checker_complete cs r candidate honest modulus hmod history tape claim hclaim

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit LocalArithmetization.BinarySumCheckField StateTransition in
theorem binaryConstructedResidueCheckerSound (cs : List Constraint) (r : Nat) (candidate : ParityCircuitOracle)
    (modulus : Coefficients (width r (degreeBound cs))) [Fact (Irreducible (monicCandidate _ modulus))]
    (hmod : checkerModulus r (degreeBound cs) = some modulus)
    (history : List (Coefficients (width r (degreeBound cs)))) (claim : Coefficients (width r (degreeBound cs)))
    (hwrong : quotientValue modulus claim ≠ SumCheck.partialSum (traceValue cs) (history.map (quotientValue modulus)) r) :
    (∑ tape : Fin r → Coefficients (width r (degreeBound cs)), uniformPrior _ tape *
      ((indicator (runConstructedChecker cs r candidate history tape claim = some true) 1 : Nat) : ℝ)) ≤ 1 / 4 :=
  BinaryResidue.run_constructed_checker_sound cs r candidate modulus hmod history claim hwrong

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit LocalArithmetization.BinarySumCheckField StateTransition in
theorem binaryExecutableParityGateCheckerComplete {w : Nat} (C : GateCircuit (0 + w)) (candidate : ParityCircuitOracle)
    (honest : ∀ n (Q : BooleanCircuit n), candidate n Q = circuitParity Q) (tape : GateCheckerTape C) :
    checkParityGateCircuit C candidate tape = true :=
  BinaryResidue.check_parity_gate_complete C candidate honest tape

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit LocalArithmetization.BinarySumCheckField StateTransition in
theorem binaryExecutableParityGateCheckerSound {w : Nat} (C : GateCircuit (0 + w)) (candidate : ParityCircuitOracle)
    (herror : candidate (0 + w) C.toCircuit ≠ circuitParity C.toCircuit) :
    (∑ tape : GateCheckerTape C, uniformPrior _ tape * ((indicator (checkParityGateCircuit C candidate tape = true) 1 : Nat) : ℝ)) ≤
      1 / 4 :=
  BinaryResidue.check_parity_gate_sound C candidate herror

open GridTiling GridTiling.TilingCompilationTM StateTransition Turing in
theorem tilingFullCompilationTM (rate : Nat) (certified : TileClockCertificate rate) (raw : List Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine raw) (some c) (timeBoundAt rate raw.length)) ∧
      machine.step c = none ∧ c.stk (.output .output) = reduceTilingGlobal raw :=
  GridTiling.TilingCompilationTM.run_compilation_at rate certified raw

open GridTiling GridTiling.TilingCompilationTM StateTransition Turing in
theorem tilingFullReductionTM (rate : Nat) (certified : TileClockCertificate rate) (raw : List Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine raw) (some c) (timeBoundAt rate raw.length)) ∧
      machine.step c = none ∧ (GlobalRankEncoding.Language (c.stk (.output .output)) ↔ TilingLanguage raw) :=
  GridTiling.TilingCompilationTM.run_reduction_at rate certified raw

open OracleDiagonal OracleDiagonal.QuantumOracleCircuit OracleDiagonal.UniformQuantumCircuit QuantumQuery.GateCircuit in
theorem uniformQuantumWireOrderEncoding (n : Nat) (order : Equiv.Perm (Fin n)) :
    ∃ raw, readOrder n raw = some order :=
  OracleDiagonal.UniformQuantumCircuit.readOrder_complete n order

open OracleDiagonal OracleDiagonal.QuantumOracleCircuit OracleDiagonal.UniformQuantumCircuit QuantumQuery.GateCircuit in
theorem uniformQuantumCircuitEncodingComplete {G V : Type} [Encodable G] [Encodable V] (library : Library G)
    (description : (wires : Nat) × Program library V wires) :
    ∃ raw : CircuitCode, readCircuit library raw = some description :=
  OracleDiagonal.UniformQuantumCircuit.readCircuit_complete library description

open GridTiling.TapeRow in
theorem tilingTapeRowForm {Q : Type} {n : Nat}
    (row : Fin (n + 1) → HeadPosition Q) :
    WellFormed row ↔ ∃ i q, row = headPosition i q :=
  GridTiling.TapeRow.wellFormed_iff row

open GridTiling.TapeRow in
theorem tilingTapeRowUniqueHead {Q : Type} {n : Nat}
    (row : Fin (n + 1) → HeadPosition Q) (ok : WellFormed row) :
    ∃! cell : Fin (n + 1) × Q, row cell.1 = .head cell.2 :=
  GridTiling.TapeRow.unique_head row ok

open BinaryResidue LocalArithmetization LocalArithmetization.BoundedFanInCompiler LocalArithmetization.CoordinateCircuit in
theorem boundedFanInPreservesEvaluation {n : Nat} (C : BooleanCircuit n) (input : Fin n → Bool) :
    (lowerCircuit C).toCircuit.eval input = C.eval input :=
  LocalArithmetization.BoundedFanInCompiler.lower_circuit_eval C input

open BinaryResidue LocalArithmetization LocalArithmetization.BoundedFanInCompiler LocalArithmetization.CoordinateCircuit in
theorem boundedFanInGateCount {n : Nat} (C : BooleanCircuit n) :
    (lowerCircuit C).gateCount ≤ 3 * C.formulaNodes :=
  LocalArithmetization.BoundedFanInCompiler.lower_circuit_gate_count C

open BinaryResidue LocalArithmetization LocalArithmetization.BoundedFanInCompiler LocalArithmetization.CoordinateCircuit in
theorem boundedFanInAcceptingCount {n : Nat} (C : BooleanCircuit n) :
    (∑ v : Fin n → Bool, indicator ((lowerCircuit C).toCircuit.eval v = true) 1) =
      ∑ v : Fin n → Bool, indicator (C.eval v = true) 1 :=
  LocalArithmetization.BoundedFanInCompiler.lower_circuit_accepting_count C

open BinaryResidue LocalArithmetization LocalArithmetization.BoundedFanInCompiler LocalArithmetization.CoordinateCircuit in
theorem parityCheckerUsesOriginalQuery {w : Nat} (C : BooleanCircuit (0 + w)) (candidate : ParityCircuitOracle) :
    originalCircuitOracle C candidate (0 + w) (lowerCircuit C).toCircuit = candidate (0 + w) C :=
  BinaryResidue.original_circuit_oracle_challenge C candidate

open BinaryResidue LocalArithmetization LocalArithmetization.BoundedFanInCompiler LocalArithmetization.CoordinateCircuit in
theorem binaryExecutableParityCircuitCheckerComplete {w : Nat} (C : BooleanCircuit (0 + w)) (candidate : ParityCircuitOracle)
    (honest : ∀ n (Q : BooleanCircuit n), candidate n Q = circuitParity Q) (tape : CircuitCheckerTape C) :
    checkParityCircuit C candidate tape = true :=
  BinaryResidue.check_parity_circuit_complete C candidate honest tape

open BinaryResidue LocalArithmetization LocalArithmetization.BoundedFanInCompiler LocalArithmetization.CoordinateCircuit in
theorem binaryExecutableParityCircuitCheckerSound {w : Nat} (C : BooleanCircuit (0 + w)) (candidate : ParityCircuitOracle)
    (herror : candidate (0 + w) C ≠ circuitParity C) :
    (∑ tape : CircuitCheckerTape C, uniformPrior _ tape *
      ((indicator (checkParityCircuit C candidate tape = true) 1 : Nat) : ℝ)) ≤ 1 / 4 :=
  BinaryResidue.check_parity_circuit_sound C candidate herror

open GridTiling GridTiling.TilingCompilationTM Turing StateTransition in
theorem tilingTileClockExists : ∃ rate, TileClockCertificate rate :=
  GridTiling.TilingCompilationTM.tileClockExists

open GridTiling GridTiling.TilingCompilationTM Turing StateTransition in
theorem tilingUniformFullCompilationTM : ∃ rate : Nat, ∀ raw : List Bool,
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine raw) (some c)
      (timeBoundAt rate raw.length)) ∧
      machine.step c = none ∧ c.stk (.output .output) = reduceTilingGlobal raw :=
  GridTiling.TilingCompilationTM.run_compilation

open GridTiling GridTiling.TilingCompilationTM Turing StateTransition in
theorem tilingUniformFullReductionTM : ∃ rate : Nat, ∀ raw : List Bool,
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine raw) (some c)
      (timeBoundAt rate raw.length)) ∧ machine.step c = none ∧
      (GlobalRankEncoding.Language (c.stk (.output .output)) ↔ TilingLanguage raw) :=
  GridTiling.TilingCompilationTM.run_reduction

open GridTiling GridTiling.TilingCompilationTM Turing StateTransition in
theorem tilingMathlibPolynomialCompiler :
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) id reduceTilingGlobal) :=
  GridTiling.TilingCompilationCleanTM.polynomial_compiler

open GridTiling GridTiling.TilingCompilationTM Turing StateTransition in
theorem tilingMathlibPolynomialReduction :
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) id reduceTilingGlobal) ∧
      ∀ raw, GlobalRankEncoding.Language (reduceTilingGlobal raw) ↔ TilingLanguage raw :=
  GridTiling.TilingCompilationCleanTM.polynomial_reduction

open GridTiling.TapeWindow in
theorem tilingTapeWindowsConsistent {A : Type} {n : Nat}
    (row : Fin (n + 1) → A) :
    Consistent (atCell row) :=
  GridTiling.TapeWindow.atCell_consistent row

open GridTiling.TapeWindow in
theorem tilingTapeWindowsDetermined {A : Type} {n : Nat}
    (windows : Fin (n + 1) → Window A) (ok : Consistent windows) :
    windows = atCell (fun i => (windows i).center) :=
  GridTiling.TapeWindow.determined_by_centers windows ok

open GridTiling.TapeWindow in
theorem tilingTapeWindowTableau {A : Type} {n time : Nat}
    (rule : LocalRule A) (tiles : Fin (time + 1) → Fin (n + 1) → Window A) :
    Tableau rule tiles ↔ ∃ rows : Fin (time + 1) → Fin (n + 1) → A,
      Feed rule rows ∧ tiles = fun t => atCell (rows t) :=
  GridTiling.TapeWindow.tableau_iff_feed rule tiles

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit LocalArithmetization.BinarySumCheckField OracleDecision StateTransition in
theorem rawParityCircuitDecodeEncode (q : CircuitQuery) :
    readParityCircuit (encodeParityCircuit q) = some q :=
  BinaryResidue.read_parity_circuit_encode q

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit LocalArithmetization.BinarySumCheckField OracleDecision StateTransition in
theorem rawParityCircuitCanonical {word : List Bool} {q : CircuitQuery}
    (h : readParityCircuit word = some q) : encodeParityCircuit q = word :=
  BinaryResidue.encode_parity_circuit_of_read h

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit LocalArithmetization.BinarySumCheckField OracleDecision StateTransition in
theorem rawParityCircuitInjective : Function.Injective encodeParityCircuit :=
  BinaryResidue.encode_parity_circuit_injective

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit LocalArithmetization.BinarySumCheckField OracleDecision StateTransition in
theorem internalParityCircuitEncodingCollision :
    ∃ (one : BooleanCircuit 1) (two : BooleanCircuit 2),
      ActualRankEncoding.encodeCircuit one = ActualRankEncoding.encodeCircuit two ∧
      circuitParity one = true ∧ circuitParity two = false :=
  BinaryResidue.internal_circuit_code_collision

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit LocalArithmetization.BinarySumCheckField OracleDecision StateTransition in
theorem rawParityCircuitCheckerComplete (word : List Bool) (candidate : List Bool → Bool)
    (honest : ∀ bits, candidate bits = wordCircuitParity bits) :
    ∀ tape : WordCheckerTape word, checkWordParityCircuit word candidate tape = true :=
  BinaryResidue.check_word_parity_circuit_complete word candidate honest

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit LocalArithmetization.BinarySumCheckField OracleDecision StateTransition in
theorem rawParityCircuitCheckerSound (word : List Bool) (candidate : List Bool → Bool)
    (herror : candidate word ≠ wordCircuitParity word) :
    (∑ tape : WordCheckerTape word, uniformPrior _ tape *
      ((indicator (checkWordParityCircuit word candidate tape = true) 1 : Nat) : ℝ)) ≤ 1 / 4 :=
  BinaryResidue.check_word_parity_circuit_sound word candidate herror

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit LocalArithmetization.BinarySumCheckField OracleDecision StateTransition in
theorem rawResidueQueryDecodes {h : Nat} (free : Nat) (modulus : Coefficients h) (coord : Fin h)
    (cs : List Constraint) (history : List (Coefficients h)) :
    readParityCircuit (rawResidueQuery free modulus coord cs history) =
      some ⟨_, compileResidue free modulus coord cs history⟩ :=
  BinaryResidue.read_raw_residue_query free modulus coord cs history

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit LocalArithmetization.BinarySumCheckField OracleDecision StateTransition in
theorem rawResidueQueryMachineClock {h : Nat} (hh : 0 < h) (free : Nat)
    (modulus : Coefficients h) [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)]
    (e : Coefficients h ≃ Residue modulus) (hmap : ∀ x, e x = quotientValue modulus x)
    (coord : Residue modulus →+ ZMod 2) (i : Fin h) (hspec : ∀ x, coord (e x) = x i)
    (cs : List Constraint) (hlocal : ∀ c ∈ cs, c.arity ≤ 3) (history : List (Coefficients h)) :
    let slots := rawResidueTemplate free modulus i cs history.length
    let word := rawResidueQuery free modulus i cs history
    Nonempty (EvalsToInTime ResidueQueryMachine.machine.step
      (ResidueQueryMachine.start ((historyComparisonJobs history slots).flatMap CircuitEvalTM.Invocation.code) (slots.map slotStatus))
      (some (ResidueQueryMachine.final word))
      (rawQueryMachineClockBound h history.length (rawQueryWordBound free cs.length h (2 ^ h)))) :=
  BinaryResidue.produce_raw_residue_query_poly_clock hh free modulus e hmap coord i hspec cs hlocal history

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit LocalArithmetization.BinarySumCheckField OracleDecision StateTransition in
theorem rawResidueProtocolEvaluation (cs : List Constraint) (rounds : Nat) (candidate : List Bool → Bool)
    (history : List (Coefficients (width rounds (degreeBound cs))))
    (tape : Fin rounds → Coefficients (width rounds (degreeBound cs)))
    (claim : Coefficients (width rounds (degreeBound cs))) :
    (rawConstructedDecision cs rounds history tape claim).map (fun tree => tree.eval candidate) =
      runConstructedChecker cs rounds (wordParityOracle candidate) history tape claim :=
  BinaryResidue.raw_constructed_decision_eval cs rounds candidate history tape claim

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit LocalArithmetization.BinarySumCheckField OracleDecision StateTransition in
theorem rawResidueProtocolQueryCount {h : Nat} (modulus : Coefficients h) (cs : List Constraint)
    (nodes : Fin (degreeBound cs + 1) → Coefficients h) (candidate : List Bool → Bool)
    (history : List (Coefficients h)) (rounds : Nat) (tape : Fin rounds → Coefficients h) (claim : Coefficients h) :
    (((encodedCheckerDecision modulus cs nodes history tape claim).mapQueries encodeParityCircuit).trace candidate).length ≤
      rounds * ((degreeBound cs + 1) * h) :=
  BinaryResidue.raw_checker_trace_count modulus cs nodes candidate history rounds tape claim

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit LocalArithmetization.BinarySumCheckField OracleDecision StateTransition in
theorem rawResidueProtocolWordLength {h : Nat} (hh : 0 < h) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)]
    (e : Coefficients h ≃ Residue modulus) (hmap : ∀ x, e x = quotientValue modulus x)
    (coords : Fin h → Residue modulus →+ ZMod 2) (hspec : ∀ x i, coords i (e x) = x i)
    (cs : List Constraint) (hlocal : ∀ c ∈ cs, c.arity ≤ 3)
    (nodes : Fin (degreeBound cs + 1) → Coefficients h) (candidate : List Bool → Bool)
    (history : List (Coefficients h)) (rounds : Nat) (tape : Fin rounds → Coefficients h) (claim : Coefficients h) :
    ∀ word ∈ ((encodedCheckerDecision modulus cs nodes history tape claim).mapQueries encodeParityCircuit).trace candidate,
      word.length ≤ rawQueryWordBound rounds cs.length h (2 ^ h) :=
  BinaryResidue.raw_checker_trace_word_bound hh modulus e hmap coords hspec cs hlocal nodes candidate history rounds tape claim

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit LocalArithmetization.BinarySumCheckField OracleDecision StateTransition in
theorem rawResidueProtocolTransport {h : Nat} (hh : 0 < h) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)]
    (e : Coefficients h ≃ Residue modulus) (hmap : ∀ x, e x = quotientValue modulus x)
    (coords : Fin h → Residue modulus →+ ZMod 2) (hspec : ∀ x i, coords i (e x) = x i)
    (cs : List Constraint) (hlocal : ∀ c ∈ cs, c.arity ≤ 3)
    (nodes : Fin (degreeBound cs + 1) → Coefficients h) (candidate : List Bool → Bool)
    (history : List (Coefficients h)) (rounds : Nat) (tape : Fin rounds → Coefficients h) (claim : Coefficients h) :
    ∀ word ∈ ((encodedCheckerDecision modulus cs nodes history tape claim).mapQueries encodeParityCircuit).trace candidate,
      Nonempty (StateTransition.EvalsToInTime (QueryTapeDispatch.step candidate) (QueryTapeDispatch.start word)
        (some (.answered (candidate word))) (2 * (rawQueryWordBound rounds cs.length h (2 ^ h) + 1) + 1)) :=
  BinaryResidue.raw_checker_query_transport hh modulus e hmap coords hspec cs hlocal nodes candidate history rounds tape claim

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit LocalArithmetization.BinarySumCheckField OracleDecision StateTransition in
theorem rawParityDecisionEvaluation (word : List Bool) (candidate : List Bool → Bool) :
    ∀ tape : WordCheckerTape word,
      (checkWordParityDecision word tape).eval candidate = checkWordParityCircuit word candidate tape :=
  BinaryResidue.check_word_parity_decision_eval word candidate

open BinaryIrreducible BinaryResidue LocalArithmetization LocalArithmetization.CoordinateCircuit LocalArithmetization.BinarySumCheckField OracleDecision StateTransition in
theorem rawParityDecisionFirstQuery (word : List Bool) (candidate : List Bool → Bool)
    (tape : WordCheckerTape word) :
    ((checkWordParityDecision word tape).trace candidate).head? = some word :=
  BinaryResidue.check_word_parity_decision_first word candidate tape

open GridTiling.TapeMachine GridTiling.TapeWindow in
theorem tilingMachineStep {Q S : Type} {n : Nat}
    (allowed : Transition Q S) (c d : Config Q S n) (nextAction : Instruction Q S) :
    step allowed c d ↔ ∃ action, ∀ i,
      rowRule allowed (atCell (c.annotated action) i) (d.annotated nextAction i) :=
  GridTiling.TapeMachine.step_iff_rows allowed c d nextAction

open GridTiling.TapeMachine GridTiling.TapeWindow in
theorem tilingMachineExtractRun {Q S : Type} {n time : Nat}
    (allowed : Transition Q S) (tiles : Tiles Q S time n) (valid : MachineTableau allowed tiles) :
    ∃ (configs : Fin (time + 1) → Config Q S n) (actions : Fin (time + 1) → Instruction Q S),
      Run allowed configs ∧
      tiles = fun t => atCell ((configs t).annotated (actions t)) :=
  GridTiling.TapeMachine.tableau_extract allowed tiles valid

open GridTiling.TapeMachine GridTiling.TapeWindow in
theorem tilingMachineEncodeRun {Q S : Type} {n time : Nat}
    (allowed : Transition Q S) (configs : Fin (time + 1) → Config Q S n) (run : Run allowed configs) :
    ∃ actions : Fin (time + 1) → Instruction Q S,
      MachineTableau allowed (fun t => atCell ((configs t).annotated (actions t))) :=
  GridTiling.TapeMachine.tableau_of_run allowed configs run

open GridTiling.TapeMachine in
theorem tilingMachineEndpointRun {Q S : Type} {n time : Nat}
    (allowed : Transition Q S) (first last : Config Q S n) :
    (∃ tiles : Tiles Q S time n, TableauBetween allowed first last tiles) ↔
    ∃ configs : Fin (time + 1) → Config Q S n,
      Run allowed configs ∧ configs 0 = first ∧ configs (Fin.last time) = last :=
  GridTiling.TapeMachine.tableau_between_iff allowed first last

open BinaryResidue OracleDecision in
theorem rawParityDecisionQueryBounds (word : List Bool) (candidate : List Bool → Bool) :
    ∀ tape : WordCheckerTape word,
      let words := (checkWordParityDecision word tape).trace candidate
      words.length ≤ wordParityQueryCountBound word.length ∧
        ∀ query ∈ words, query.length ≤ wordParityQueryLengthBound word.length :=
  BinaryResidue.check_word_parity_decision_query_bounds word candidate

open BinaryResidue in
theorem rawParityFairCoinCount (word : List Bool) :
    wordParityCoinCount word ≤ wordParityCoinCountBound word.length :=
  BinaryResidue.word_parity_coin_count_bound word

open BinaryResidue OracleDecision in
theorem rawParityFairCoinComplete (word : List Bool) (candidate : List Bool → Bool)
    (honest : ∀ input, candidate input = wordCircuitParity input) (bits : Fin (wordParityCoinCount word) → Bool) :
    (checkPackedWordParityDecision word bits).eval candidate = true :=
  BinaryResidue.check_packed_word_parity_complete word candidate honest bits

open BinaryResidue OracleDecision in
theorem rawParityFairCoinSound (word : List Bool) (candidate : List Bool → Bool)
    (herror : candidate word ≠ wordCircuitParity word) :
    (∑ bits : Fin (wordParityCoinCount word) → Bool, uniformPrior _ bits *
      ((indicator ((checkPackedWordParityDecision word bits).eval candidate = true) 1 : Nat) : ℝ)) ≤ 1 / 4 :=
  BinaryResidue.check_packed_word_parity_sound word candidate herror

open GridTiling ThresholdEncoding in
theorem tilingActualPackedExact {w d : Nat} (T : Instance w d) :
    TilingActualFields.packed (queryCount w d) (TilingSignWord.planes (TilingSignWord.roles w d))
      (TilingFormulaEncoding.formula T) (encodeNat (2 * (T.side * T.side))) =
        encodeActualTiling T :=
  GridTiling.TilingActualFields.packed_exact T

open GridTiling GridTiling.TilingLastSignTM StateTransition in
theorem tilingActualSignPlanesClock (n : Nat) (word base : List Bool)
    (full : word.length = 2 * (n * n)) :
    let start := ready .count { width := List.replicate n (), source := word, reverse := base }
    let done := config none { width := List.replicate n (), reverse := (TilingActualFields.signs n word).reverse ++ base }
    Nonempty (EvalsToInTime machine.step start (some done) (8 * (n + 1)^2)) :=
  GridTiling.TilingLastSignTM.run_signs n word base full

open BinaryResidue in
theorem rawParityBoundedAddressCount (limit : Nat) :
    Fintype.card (BoundedWord limit) + 1 = 2 ^ (limit + 1) :=
  BinaryResidue.bounded_word_card limit

open BinaryResidue OracleDecision in
theorem rawParityUniformFixedTapes {Advice Witness : Type} [Fintype Advice]
    (length adviceBits : Nat) (hadvice : Fintype.card Advice ≤ 2 ^ adviceBits)
    (verify : Advice → ParityAdviceAddress length → Bool → Witness → Bool) :
    ∃ tapes : Fin (rawParityFixedTapeCount length adviceBits) → ParityAdviceTape length,
      (∀ a target guess, NoConflictingAnswers (verify a) → (∃ witness, verify a target guess witness = true) →
        (∀ j, CertifiedOutput (verify a) (boundedParityDecision length target (tapes j)) true) →
        guess = wordCircuitParity target.val) ∧
      (∀ a target, target.val.length ≤ length →
        (∀ addr, ∃ witness, verify a addr (wordCircuitParity addr.val) witness = true) →
        ∀ j, CertifiedOutput (verify a) (boundedParityDecision length target (tapes j)) true) :=
  BinaryResidue.raw_parity_fixed_tapes_bits length adviceBits hadvice verify

open GridTiling GridTiling.TapeMachine in
theorem tilingFixedRuleMachineRun {Q S : Type}
    [DecidableEq Q] [DecidableEq S] [Fintype Q] [Fintype S] (n : Nat)
    (allowed : Q → S → Instruction Q S → Bool) (initial accepting : CellTest Q S)
    (code : MachineTile Q S ≃ Fin (Fintype.card (MachineTile Q S))) :
    FullTiling (squareInput allowed initial accepting code n).grid ↔
      ∃ configs : Fin (n + 1) → Config Q S n,
        Run (fun q s step => allowed q s step = true) configs ∧
        (∀ i, initial ((configs 0).projected i) = true) ∧
        (∀ i, accepting ((configs (Fin.last n)).projected i) = true) :=
  GridTiling.TapeMachine.square_input_iff_run n allowed initial accepting code

open BinaryResidue LocalArithmetization.CoordinateCircuit in
theorem rawParityWitnessPreservesCount {word : List Bool} {q : CircuitQuery}
    (hq : readParityCircuit word = some q) :
    rawParityWitnessCount word = eventCount (Fin q.1 → Bool) (fun x => q.2.eval x = true) :=
  BinaryResidue.raw_parity_witness_count_of_read hq

open BinaryResidue in
theorem rawParityWitnessCountInvalid {word : List Bool} (h : readParityCircuit word = none) :
    rawParityWitnessCount word = 0 :=
  BinaryResidue.raw_parity_witness_count_invalid h

open BinaryResidue in
theorem rawParityWitnessParity (word : List Bool) :
    ((rawParityWitnessCount word % 2) == 1) = wordCircuitParity word :=
  BinaryResidue.raw_parity_witness_parity word

open GridTiling GridTiling.TapeMachine in
theorem tilingOppositeTrackRuns {Q₁ S₁ Q₂ S₂ : Type}
    [DecidableEq Q₁] [DecidableEq S₁] [DecidableEq Q₂] [DecidableEq S₂]
    [Fintype Q₁] [Fintype S₁] [Fintype Q₂] [Fintype S₂] (n : Nat)
    (first : Q₁ → S₁ → Instruction Q₁ S₁ → Bool) (second : Q₂ → S₂ → Instruction Q₂ S₂ → Bool)
    (top bottom : JointTest Q₁ S₁ Q₂ S₂)
    (code : TrackTile Q₁ S₁ Q₂ S₂ ≃ Fin (Fintype.card (TrackTile Q₁ S₁ Q₂ S₂))) :
    FullTiling (trackInput first second top bottom code n).grid ↔
    ∃ (down : Fin (n + 1) → Config Q₁ S₁ n) (up : Fin (n + 1) → Config Q₂ S₂ n),
      Run (fun q s a => first q s a = true) down ∧
      Run (fun q s a => second q s a = true) up ∧
      (∀ i, top (decide (i = 0)) ((down 0).projected i) ((up (Fin.last n)).projected i) = true) ∧
      (∀ i, bottom (decide (i = 0)) ((down (Fin.last n)).projected i) ((up 0).projected i) = true) :=
  GridTiling.TapeMachine.track_input_iff_runs n first second top bottom code

open GridTiling GridTiling.TapeMachine in
theorem tilingBlankStartAndHandoff {Q₁ S₁ Q₂ S₂ : Type}
    [DecidableEq Q₁] [DecidableEq S₁] [DecidableEq Q₂] [DecidableEq S₂]
    [Fintype Q₁] [Fintype S₁] [Fintype Q₂] [Fintype S₂] (n : Nat)
    (first : Q₁ → S₁ → Instruction Q₁ S₁ → Bool) (second : Q₂ → S₂ → Instruction Q₂ S₂ → Bool)
    (blank : S₁) (start₁ : Q₁) (start₂ : Q₂) (transfer : S₁ → S₂) (accepts : Q₂ → Bool)
    (code : TrackTile Q₁ S₁ Q₂ S₂ ≃ Fin (Fintype.card (TrackTile Q₁ S₁ Q₂ S₂))) :
    FullTiling (trackInput first second (blankStartAcceptEnd blank start₁ accepts)
      (copyAtBottom transfer start₂) code n).grid ↔
    ∃ (down : Fin (n + 1) → Config Q₁ S₁ n) (up : Fin (n + 1) → Config Q₂ S₂ n),
      Run (fun q s a => first q s a = true) down ∧
      Run (fun q s a => second q s a = true) up ∧
      down 0 = startConfig (fun _ => blank) start₁ ∧
      up 0 = startConfig (transfer ∘ (down (Fin.last n)).tape) start₂ ∧
      accepts (up (Fin.last n)).control = true :=
  GridTiling.TapeMachine.track_input_iff_accepts n first second blank start₁ start₂ transfer accepts code

open GridTiling.TapeMachine.BinaryClock in
theorem tilingBinaryClockDigits (k : Nat) : value (digitsAfter k) = k :=
  GridTiling.TapeMachine.BinaryClock.digitsAfter_value k

open GridTiling.TapeMachine.BinaryClock in
theorem tilingBinaryClockCost (k : Nat) : elapsed k + 2 * ones (digitsAfter k) = 4 * k + 1 :=
  GridTiling.TapeMachine.BinaryClock.elapsed_formula k

open Turing CircuitSATGeneratorTM in
theorem tilingGeneratedSATQueryClock {n : Nat} (C : BooleanCircuit n) (h : Transcript n) :
    let input := RawCircuitTM.input h (ActualRankEncoding.encodeCircuit C)
    Nonempty (TM2OutputsInTime machine input (some (query C h)) (timeBound input.length)) :=
  CircuitSATGeneratorTM.run_query C h

open Turing CircuitSATGeneratorTM in
theorem tilingGeneratedSATReduction (bits : List Bool) :
    (∃ I, ActualRankEncoding.readInstance (GridTiling.reduceTilingActual bits) = some I ∧
      Respects I.signs.graph (generatedSystem I) ∧
      RankAtLeast I.signs.graph I.outputCircuit.eval (generatedSystem I) I.threshold) ↔
      GridTiling.TilingLanguage bits :=
  CircuitSATGeneratorTM.tiling_sat_language bits

open Turing BinaryResidue LocalArithmetization.CoordinateCircuit RawParityWitnessTM in
theorem rawParityWitnessPreparedClock {word : List Bool} {q : CircuitQuery}
    (hq : readParityCircuit word = some q) (witness : Fin word.length → Bool) :
    ∃ h : q.1 ≤ word.length,
      (preparedInput q.2 h witness).length = 2 * word.length ∧
      Nonempty (TM2OutputsInTime machine (preparedInput q.2 h witness)
        (some [rawParityWitness word witness]) (timeBound word.length)) :=
  RawParityWitnessTM.run_raw_parity_witness_prepared hq witness

open Turing StateTransition GridTiling GridTiling.TilingActualCompilerTM in
theorem tilingUniformActualCompilationTM : ∃ rate : Nat, ∀ raw : List Bool,
    ∃ last : Cfg, Nonempty (EvalsToInTime machine.step (initList machine raw) (some last) (timeBound rate raw.length)) ∧
      machine.step last = none ∧ last.stk output = reduceTilingActual raw :=
  GridTiling.TilingActualCompilerTM.run_actual

open Turing GridTiling in
theorem tilingMathlibActualReduction :
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) id reduceTilingActual) ∧
      ∀ raw, ActualRankEncoding.Language (reduceTilingActual raw) ↔ TilingLanguage raw :=
  GridTiling.TilingActualCompilerCleanTM.polynomial_reduction

open Turing GridTiling in
theorem tilingMathlibSATReduction :
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) id reduceTilingActual) ∧
      ∀ raw, (∃ I, ActualRankEncoding.readInstance (reduceTilingActual raw) = some I ∧
        Respects I.signs.graph (CircuitSATGeneratorTM.generatedSystem I) ∧
        RankAtLeast I.signs.graph I.outputCircuit.eval (CircuitSATGeneratorTM.generatedSystem I) I.threshold) ↔
          TilingLanguage raw :=
  GridTiling.TilingActualCompilerCleanTM.polynomial_sat_reduction

open BinaryResidue StateTransition RawParityWitnessVerifierTM in
theorem rawParityWitnessFullClock (word : List Bool) (witness : Fin word.length → Bool) :
    ∃ finish : Cfg, finish.l = none ∧ finish.stk (.evaluate .results) = [rawParityWitness word witness] ∧
      Nonempty (EvalsToInTime machine.step (start word (List.ofFn witness)) (some finish) (timeBound word.length)) :=
  RawParityWitnessVerifierTM.run_raw_parity_witness word witness

open NondeterministicTime in
theorem actualRankInNEXP : NEXP₂ ActualRankEncoding.Language :=
  RankNondeterministic.actual_in_nexp

open NondeterministicTime in
theorem globalRankInNEXP : NEXP₂ GlobalRankEncoding.Language :=
  RankNondeterministic.global_in_nexp

open GridTiling.TapeMachine GridTiling.TapeMachine.BinaryClock in
theorem tilingBinaryClockIncrement {n : Nat} (bits : List Bool) (fits : bits.length + 1 ≤ n) :
    ClockRun (clockConfig bits .carry (clockHead (n := n) 1 (by omega))) (incrementTime bits)
      (clockConfig (increment bits) .carry (clockHead 1 (by omega))) :=
  GridTiling.TapeMachine.BinaryClock.actual_increment bits fits

open GridTiling.TapeMachine GridTiling.TapeMachine.BinaryClock in
theorem tilingBinaryClockRun {n : Nat} (k : Nat) (room : k + 1 ≤ n) :
    ClockRun (⟨fun _ => Symbol.blank, .start, 0⟩ : Config Control Symbol n) (elapsed k)
      (clockConfig (digitsAfter k) .carry (clockHead 1 (by omega))) :=
  GridTiling.TapeMachine.BinaryClock.actual_counter k room

open GridTiling GridTiling.TapeMachine GridTiling.TapeMachine.BinaryClock in
theorem tilingCounterSquareAcceptance {R A : Type} [DecidableEq R] [DecidableEq A] [Fintype R] [Fintype A]
    (number : Nat) (second : R → A → Instruction R A → Bool) (start : R)
    (transfer : Symbol → A) (accepts : R → Bool)
    (code : TrackTile Control Symbol R A ≃ Fin (Fintype.card (TrackTile Control Symbol R A))) :
    let n := elapsed number
    FullTiling (trackInput allowed second (blankStartAcceptEnd .blank .start accepts)
      (copyAtBottom transfer start) code n).grid ↔
    ∃ up : Fin (n + 1) → Config R A n,
      Run (fun q s a => second q s a = true) up ∧
      up 0 = startConfig (fun i => transfer (tapeSymbol (digitsAfter number) i.val)) start ∧
      accepts (up (Fin.last n)).control = true :=
  GridTiling.TapeMachine.BinaryClock.counter_square_acceptance number second start transfer accepts code

open NondeterministicTime CircuitSATGeneratorTM in
theorem circuitSATRankInNEXP : NEXP₂ RankLanguage :=
  CircuitSATGeneratorTM.rank_in_nexp

open NondeterministicTime CircuitSATGeneratorTM in
theorem tilingToCircuitSATRank :
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id GridTiling.reduceTilingActual) ∧
      ∀ raw, RankLanguage (GridTiling.reduceTilingActual raw) ↔ GridTiling.TilingLanguage raw :=
  CircuitSATGeneratorTM.tiling_reduction

open Turing SATQueryCertificate in
theorem uniformGeneratedSATCertificate (G : Generator) (program history : List Bool) :
    CircuitSATGeneratorTM.SAT (G.query program history) ↔
      ∃ q w, read (G.query program history) = some q ∧ w.length = q.width ∧
        w.length ≤ G.queryClock.eval (frame program history).length ∧
        Nonempty (TM2OutputsInTime RawCircuitTM.machine (verificationInput q w) (some [true])
          (checkClock (G.queryClock.eval (frame program history).length))) :=
  SATQueryCertificate.generated_yes G program history

open Turing StateTransition BoundedTM2 in
theorem boundedTM2FixedCapacity (machine : FinTM2) (state : machine.Cfg) (limit ticks cap : Nat)
    (hc : 0 < cap) (hspace : limit + ticks * machinePushBound machine ≤ cap)
    (hs : ∀ k, (state.stk k).length ≤ limit) :
    (stepCells machine.m)^[ticks] (encode cap state) = encode cap ((advance machine)^[ticks] state) :=
  BoundedTM2.simulate_clock machine state limit ticks cap hc hspace hs

open Turing StateTransition BoundedTM2 in
theorem boundedTM2ExactClock (machine : FinTM2) {a b : machine.Cfg} {ticks : Nat}
    (run : EvalsToInTime machine.step a (some b) ticks) (halted : b.l = none) :
    (advance machine)^[ticks] a = b :=
  BoundedTM2.run_at_fixed_clock machine run halted

open GridTiling GridTiling.TapeMachine GridTiling.TapeMachine.BinaryClock in
theorem tilingRawPayloadReduction {R A : Type} [DecidableEq R] [DecidableEq A] [Fintype R] [Fintype A]
    (bits : List Bool) (second : R → A → Instruction R A → Bool) (start : R)
    (transfer : Symbol → A) (accepts : R → Bool)
    (code : TrackTile Control Symbol R A ≃ Fin (Fintype.card (TrackTile Control Symbol R A))) :
    let n := payloadTime bits
    TilingLanguage (payloadTilingWord bits second start transfer accepts code) ↔
    ∃ up : Fin (n + 1) → Config R A n,
      Run (fun q s a => second q s a = true) up ∧
      up 0 = startConfig (fun i => transfer (tapeSymbol (bits ++ [true]) i.val)) start ∧
      accepts (up (Fin.last n)).control = true :=
  GridTiling.TapeMachine.BinaryClock.payload_tiling_word_iff bits second start transfer accepts code

open GridTiling GridTiling.TapeMachine GridTiling.TapeMachine.BinaryClock in
theorem tilingPayloadTimeBounds (bits : List Bool) :
    2 * (2 ^ bits.length) + 1 ≤ payloadTime bits ∧
      payloadTime bits + 3 < 2 ^ (bits.length + 4) :=
  GridTiling.TapeMachine.BinaryClock.payload_time_bounds bits

open GridTiling.TapeMachine in
theorem tilingRunPadAtAccept {Q S : Type} {n time padded : Nat} (allowed : Transition Q S) (configs : Fin (time + 1) → Config Q S n)
    (run : Run allowed configs) (extra : time ≤ padded)
    (stutter : step allowed (configs (Fin.last time)) (configs (Fin.last time))) :
    ∃ paddedRun : Fin (padded + 1) → Config Q S n,
      Run allowed paddedRun ∧ paddedRun 0 = configs 0 ∧
      paddedRun (Fin.last padded) = configs (Fin.last time) :=
  GridTiling.TapeMachine.pad_run allowed configs run extra stutter

open GridTiling.TapeMachine.BinaryClock in
theorem tilingCounterSideEncoding (bits : List Bool) :
    ∃ word, counterSideWord bits = some word ∧ word.length = bits.length + 3 ∧
      ThresholdEncoding.readNat word = payloadTime bits + 3 :=
  GridTiling.TapeMachine.BinaryClock.counter_side_word_exact bits

open SATQueryCertificate SATQueryCertificate.ProgramRank in
theorem satProgramRankTrajectoryCertificates (G : Generator) (I : Instance) :
    Accepts G I ↔
      (¬ ∃ i p q, LocalLE I.signs.graph i p q ∧ YES G I i p ∧ NO G I i q) ∧
      ∃ v : Fin (I.threshold+1) → Transcript I.queries,
        v 0 = zeroTranscript I.queries ∧ Alternates I.outputCircuit.eval v ∧
        TranscriptChain I.signs.graph v ∧ ∀ a i, v a i = true → YES G I i (history (v a) i) :=
  SATQueryCertificate.ProgramRank.accepts_iff_trajectory_certificates G I

open Turing StateTransition BoundedTM2 in
theorem timedTM2CircuitSimulation (machine : FinTM2) [Enumeration machine.K] [Enumeration machine.Λ] [Enumeration machine.σ]
    [DecidableEq machine.Λ] [DecidableEq machine.σ] [∀ k, Enumeration (machine.Γ k)] [∀ k, DecidableEq (machine.Γ k)]
    {n cap ticks : Nat} (initial : ConfigurationFormula machine.Γ machine.Λ machine.σ cap (Fin n))
    (input : Transcript n) (start finish : machine.Cfg) (limit : Nat) (hc : 0 < cap)
    (hspace : limit + ticks * machinePushBound machine ≤ cap) (hs : ∀ k, (start.stk k).length ≤ limit)
    (hinit : initial.Represents input (encode cap start)) (halt : finish.l = none)
    (run : EvalsToInTime machine.step start (some finish) ticks) (output : ConfigurationBit machine.Γ machine.Λ machine.σ cap) :
    (clockCircuit machine.m ticks initial output).eval input = indexedBit (encode cap finish) output :=
  BoundedTM2.clock_circuit_eval_timed machine initial input start finish limit hc hspace hs hinit halt run output

open Turing StateTransition BoundedTM2 in
theorem timedTM2CircuitFormulaSize {K Λ σ : Type} {Γ : K → Type} {cap : Nat}
    [DecidableEq K] [Enumeration K] [Enumeration σ] [DecidableEq σ] [Enumeration Λ] [DecidableEq Λ]
    [∀ k, Enumeration (Γ k)] [∀ k, DecidableEq (Γ k)] {n : Nat} (code : Λ → TM2.Stmt Γ Λ σ) (ticks : Nat)
    (initial : ConfigurationFormula Γ Λ σ cap (Fin n)) (initialSize : Nat) (h : initial.SizeBound initialSize)
    (output : ConfigurationBit Γ Λ σ cap) :
    (clockCircuit code ticks initial output).formulaNodes ≤
      (ticks + 1) * (enumerateBits Γ Λ σ cap).length * max initialSize (stepSizeBound code 1) :=
  BoundedTM2.clock_circuit_size code ticks initial initialSize h output

open Turing GridTiling GridTiling.TapeMachine GridTiling.TapeMachine.BinaryClock GridTiling.TapeMachine.BinaryClock.CounterInputTM in
theorem tilingFixedMachinePolynomialReduction {R A : Type} [DecidableEq R] [DecidableEq A] [Fintype R] [Fintype A]
    (second : R → A → Instruction R A → Bool) (start : R)
    (transfer : Symbol → A) (accepts : R → Bool)
    (code : TrackTile Control Symbol R A ≃ Fin (Fintype.card (TrackTile Control Symbol R A))) :
    let fixed := fixedInput second start transfer accepts code
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) id (inputWord fixed)) ∧
    ∀ bits, let n := payloadTime bits
      TilingLanguage (inputWord fixed bits) ↔
      ∃ up : Fin (n + 1) → Config R A n,
        Run (fun q s a => second q s a = true) up ∧
        up 0 = startConfig (fun i => transfer (tapeSymbol (bits ++ [true]) i.val)) start ∧
        accepts (up (Fin.last n)).control = true :=
  GridTiling.TapeMachine.BinaryClock.CounterInputTM.fixed_machine_reduction second start transfer accepts code

open Turing GridTiling.TapeMachine.BinaryClock GridTiling.TapeMachine.BinaryClock.SideTM in
theorem tilingCounterSideMachine (bits : List Bool) :
    ∃ word, counterSideWord bits = some word ∧ word.length = bits.length + 3 ∧
      ThresholdEncoding.readNat word = payloadTime bits + 3 ∧
      Nonempty (TM2OutputsInTime machine bits (some word) (timeBound bits.length)) :=
  GridTiling.TapeMachine.BinaryClock.SideTM.run_counter_side bits

open BinaryResidue RawParityWitnessVerifierTM LocalArithmetization in
theorem rawParityFixedTopologyEval (word : List Bool) (witness : Fin word.length → Bool) :
    (parityGateCircuit word.length).toCircuit.eval (Fin.append word.get witness) = rawParityWitness word witness :=
  RawParityWitnessVerifierTM.parity_gate_circuit_eval word witness

open BinaryResidue RawParityWitnessVerifierTM LocalArithmetization in
theorem rawParityFixedTopologySize (n : Nat) : (parityGateCircuit n).gateCount ≤ 3 * parityCircuitNodeBound n :=
  RawParityWitnessVerifierTM.parity_gate_circuit_size n

open BinaryResidue RawParityWitnessVerifierTM LocalArithmetization in
theorem rawParityFixedTopologyCount (word : List Bool) :
    acceptedTailCount (parityGateCircuit word.length).constraints (List.ofFn word.get)
      (word.length + (parityGateCircuit word.length).gateCount) = rawParityWitnessCount word :=
  RawParityWitnessVerifierTM.parity_gate_boolean_witness_count word

open BinaryResidue RawParityWitnessVerifierTM LocalArithmetization in
theorem rawParityFixedTopologyExtension {F : Type} [Field F] [CharP F 2] (word : List Bool) :
    SumCheck.partialSum (traceValue (parityGateCircuit word.length).constraints)
      ((List.ofFn word.get).map (LocalArithmetization.bit (R := F)))
      (word.length + (parityGateCircuit word.length).gateCount) = LocalArithmetization.bit (wordCircuitParity word) :=
  RawParityWitnessVerifierTM.fixed_topology_parity_extension (F := F) word

open Turing StateTransition SATWitnessVerificationTM in
theorem satRawWitnessMachine (word : List Bool) :
    CircuitSATGeneratorTM.SAT word ↔
      ∃ w c, Nonempty (EvalsToInTime machine.step (start word w) (some c) (timeBound word.length)) ∧
        c.l = none ∧ c.stk (.evaluate .results) = [true] :=
  SATWitnessVerificationTM.sat_iff_actual_raw_witness word

open BinaryResidue BinaryIrreducible LocalArithmetization LocalArithmetization.CoordinateCircuit RawParityWitnessVerifierTM in
theorem rawParityAffineExact {h : Nat} (modulus : Coefficients h) [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)] (hh : 0 < h) (e : Coefficients h ≃ Residue modulus)
    (hmap : ∀ x, e x = quotientValue modulus x) (coords : Fin h → Residue modulus →+ ZMod 2)
    (hspec : ∀ x i, coords i (e x) = x i) (word : List Bool)
    (nodes : Fin (degreeBound (parityConstraints word.length) + 1) → Coefficients h)
    (hnodes : Function.Injective nodes) (direction : Fin word.length → Coefficients h) :
    parityAffineOutput word.length modulus nodes
      (fun slot => wordCircuitParity (parityAffineQueries word.length modulus nodes word.get direction slot)) =
      wordCircuitParity word :=
  RawParityWitnessVerifierTM.parity_affine_exact modulus hh e hmap coords hspec word nodes hnodes direction

open BinaryResidue BinaryIrreducible LocalArithmetization RawParityWitnessVerifierTM in
theorem rawParityAffineFixedLength {h : Nat} (n : Nat) (modulus : Coefficients h)
    (nodes : Fin (degreeBound (parityConstraints n) + 1) → Coefficients h) (x y : Transcript n)
    (d e : Fin n → Coefficients h) (slot : Fin ((degreeBound (parityConstraints n) + 1) * h)) :
    (parityAffineQueries n modulus nodes x d slot).length = (parityAffineQueries n modulus nodes y e slot).length :=
  RawParityWitnessVerifierTM.parity_affine_fixed_slot_length n modulus nodes x y d e slot

open BinaryResidue BinaryIrreducible LocalArithmetization RawParityWitnessVerifierTM in
theorem rawParityAffineSlotMarginal {h : Nat} {Tape Q : Type} [Fintype Tape] (n : Nat) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] (hh : 0 < h)
    (e : Coefficients h ≃ Residue modulus) (he : ∀ x, e x = quotientValue modulus x)
    (nodes : Fin (degreeBound (parityConstraints n) + 1) → Coefficients h) (hn : ∀ j, e (nodes j) ≠ 0)
    (x y : Transcript n) (slot : Fin ((degreeBound (parityConstraints n) + 1) * h))
    (observe : List Bool → Tape → Q) (event : Q → Prop) :
    eventCount ((Fin n → Coefficients h) × Tape) (fun s => event (observe (parityAffineQueries n modulus nodes x s.1 slot) s.2)) =
      eventCount ((Fin n → Coefficients h) × Tape) (fun s => event (observe (parityAffineQueries n modulus nodes y s.1 slot) s.2)) :=
  RawParityWitnessVerifierTM.parity_affine_slot_marginal n modulus hh e he nodes hn x y slot observe event

open BinaryResidue BinaryIrreducible LocalArithmetization LocalArithmetization.CoordinateCircuit RawParityWitnessVerifierTM BatchAdvice in
theorem rawParityAffineSATAdvice {h w q : Nat} {Tape : Type} [Fintype Tape] [Nonempty Tape] (n : Nat)
    (modulus : Coefficients h) [Fact (Irreducible (monicCandidate h modulus))]
    [Fintype (Residue modulus)] [DecidableEq (Residue modulus)] (hh : 0 < h) (hq : 0 < q)
    (e : Coefficients h ≃ Residue modulus) (he : ∀ x, e x = quotientValue modulus x)
    (coords : Fin h → Residue modulus →+ ZMod 2) (hspec : ∀ x i, coords i (e x) = x i)
    (nodes : Fin (degreeBound (parityConstraints n) + 1) → Residue modulus)
    (hnodes : Function.Injective nodes) (hnonzero : ∀ j, nodes j ≠ 0)
    (sim : ParityBatchSimulator Tape w q) (errors : Nat)
    (herror : ∀ word, eventCount Tape (fun tape =>
      sim.output word tape (fun slot => circuitSATBit (sim.query word tape slot)) ≠ wordCircuitParity word) ≤ errors)
    (hbudget : 100 * (degreeBound (parityConstraints n) + 1) * (h * errors) ≤ Fintype.card Tape) :
    let k := adviceTapeCount n ((degreeBound (parityConstraints n) + 1) * (h * q))
    let query := fun (_ : Fin (degreeBound (parityConstraints n) + 1)) => pointSATQueries n modulus e sim
    let respond := fun (_ : Fin (degreeBound (parityConstraints n) + 1)) => pointSATResponse n modulus e sim
    let readBit (value : Residue modulus) : Bool := decide (value = 1)
    ∃ (tapes : Fin k → ((Fin n → Residue modulus) × Tape)) (threshold : Nat), ∀ (x : Transcript n) guess,
      (∃ mask assignments,
        checkSATCertificates (fun j => affineBatchQueries nodes query (fun i => bit (x i)) (tapes j))
          (fun j => affineBatchOut nodes respond readBit (fun i => bit (x i)) (tapes j)) threshold guess mask assignments = true) ↔
      guess = wordCircuitParity (List.ofFn x) :=
  RawParityWitnessVerifierTM.parity_affine_sat_advice n modulus hh hq e he coords hspec nodes hnodes hnonzero sim errors herror hbudget

open GridTiling GridTiling.TapeMachine.BinaryClock.CounterInputTM in
theorem tilingFixedMachineLinearOutput (I : TilingInput) (bits : List Bool) :
    (inputWord I bits).length = (header I).length + bits.length + 3 :=
  GridTiling.TapeMachine.BinaryClock.CounterInputTM.input_word_length I bits

open Turing NondeterministicTime StackMicrostep in
theorem stackMicrostepsRunAtClock {K Λ σ Choice : Type} {Γ : K → Type} [DecidableEq K] [Fintype Λ] [Fintype Choice] (program : Program Γ Λ σ Choice)
    {a b : TM2.Cfg Γ Λ σ} {ticks time : Nat} (halted : b.l = none)
    (run : Run (fun c => TM2.step (program c)) a ticks b)
    (bound : ticks * instructionClock program ≤ time) :
    Run (transition program) (State.ofTM2 a) time (State.ofTM2 b) :=
  StackMicrostep.compile_run_to_clock program halted run bound

open Turing NondeterministicTime StackMicrostep in
theorem stackMicrostepsCollapse {K Λ σ Choice : Type} {Γ : K → Type} [DecidableEq K] (program : Program Γ Λ σ Choice) {a b : State Γ Λ σ} {time : Nat}
    (run : Run (transition program) a time b) :
    ∃ ticks ≤ time, Run (fun c => TM2.step (program c)) a.collapse ticks b.collapse :=
  StackMicrostep.collapse_run program run

open StackMicrostep in
theorem stackMicrostepsFiniteControl {K Λ σ Choice : Type} {Γ : K → Type} [Fintype Λ] [Fintype Choice] (program : Program Γ Λ σ Choice) (choice : Option Choice)
    (q : FiniteControl program) (head : Heads Γ) :
    (finitePlan program choice q head).map (fun p => (p.1.val, p.2)) =
      plan program choice q.val head :=
  StackMicrostep.finite_plan_correct program choice q head

open StackMicrostep GridTiling.TapeWindow in
theorem stackMicrostepsLocalWrite {K : Type} {Γ : K → Type} {n : Nat} [DecidableEq K] (action : StackAction Γ) (tapes : Stacks Γ) (fit : fitsColumns tapes n)
    (i : Fin (n + 1)) :
    action.localWrite (atCell (stackColumns tapes) i) = stackColumns (action.apply tapes) i :=
  StackMicrostep.local_write_correct action tapes fit i

open StackMicrostep in
theorem stackMicrostepsEncodeTableau {K Λ σ Choice : Type} {Γ : K → Type} [DecidableEq K] [Fintype Λ] [Fintype Choice] {program : Program Γ Λ σ Choice} {time n : Nat} (states : Fin (time + 1) → State Γ Λ σ) (run : FittedTrace program n states)
    (present : (states 0).control.phase.supported program)
    (halted : (states (Fin.last time)).control.phase = .ready none) :
    ∃ rows : Tableau program time n, TableauValid rows ∧ ∀ t, Conforms (rows t) (states t) :=
  StackMicrostep.encode_tableau states run present halted

open StackMicrostep in
theorem stackMicrostepsDecodeTableau {K Λ σ Choice : Type} {Γ : K → Type} [DecidableEq K] [Fintype Λ] [Fintype Choice] {program : Program Γ Λ σ Choice} {time n : Nat} {rows : Tableau program time n} (valid : TableauValid rows) {start : State Γ Λ σ}
    (first : Conforms (rows 0) start) (space : fitsColumns start.tapes n) :
    ∃ states, FittedTrace program n states ∧ states 0 = start ∧ ∀ t, Conforms (rows t) (states t) :=
  StackMicrostep.decode_tableau valid first space

open Turing StateTransition SATExhaustiveTM in
theorem satRawExhaustiveMachine (word : List Bool) :
    ∃ c b, Nonempty (EvalsToInTime machine.step (initList machine word) (some c) (timeBound word.length)) ∧
      c.l = none ∧ c.stk .answer = [b] ∧ (b = true ↔ CircuitSATGeneratorTM.SAT word) :=
  SATExhaustiveTM.run_decision word

open Turing StateTransition BinaryResidue BinaryIrreducible LocalArithmetization BatchAdvice RawSATBatch RawParityWitnessVerifierTM in
theorem rawParityTimedAffineSATAdvice {h coins slots : Nat} (n : Nat) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] [Fintype (Residue modulus)] [DecidableEq (Residue modulus)]
    (hh : 0 < h) (hslots : 0 < slots) (e : Coefficients h ≃ Residue modulus) (he : ∀ x, e x = quotientValue modulus x)
    (coords : Fin h → Residue modulus →+ ZMod 2) (hspec : ∀ x i, coords i (e x) = x i)
    (nodes : Fin (degreeBound (parityConstraints n) + 1) → Residue modulus)
    (hnodes : Function.Injective nodes) (hnonzero : ∀ j, nodes j ≠ 0)
    (sim : TimedSimulator coins slots) (errors : Nat)
    (herror : ∀ word, word.length ≤ parityCoordinateWordBound n h →
      eventCount (Fin coins → Bool) (fun tape =>
        sim.simulator.output word tape (fun i => answerBit (sim.simulator.query word tape i)) ≠ wordCircuitParity word) ≤ errors)
    (hbudget : 100 * (degreeBound (parityConstraints n) + 1) * (h * errors) ≤ 2 ^ coins) :
    let k := adviceTapeCount n ((degreeBound (parityConstraints n) + 1) * (h * slots))
    let typed := timedParitySimulator n h sim
    let query := fun (_ : Fin (degreeBound (parityConstraints n) + 1)) => pointSATQueries n modulus e typed
    let respond := fun (_ : Fin (degreeBound (parityConstraints n) + 1)) => pointSATResponse n modulus e typed
    let readBit (value : Residue modulus) : Bool := decide (value = 1)
    ∃ (tapes : Fin k → ((Fin n → Residue modulus) × (Fin coins → Bool))) (threshold : Nat), ∀ (x : Transcript n) guess,
      (∃ mask assignments,
        checkSATCertificates (fun j => affineBatchQueries nodes query (fun i => bit (x i)) (tapes j))
          (fun j => affineBatchOut nodes respond readBit (fun i => bit (x i)) (tapes j)) threshold guess mask assignments = true) ↔
      guess = wordCircuitParity (List.ofFn x) :=
  RawParityWitnessVerifierTM.timed_raw_affine_sat_advice n modulus hh hslots e he coords hspec nodes hnodes hnonzero sim errors herror hbudget

open Turing StateTransition BinaryResidue BinaryIrreducible LocalArithmetization BatchAdvice RawSATBatch RawParityWitnessVerifierTM in
theorem rawParityTimedAffineSATWitness {h coins slots : Nat} (n : Nat) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)] (hh : 0 < h)
    (e : Coefficients h ≃ Residue modulus) (he : ∀ x, e x = quotientValue modulus x)
    (coords : Fin h → Residue modulus →+ ZMod 2) (hspec : ∀ x i, coords i (e x) = x i)
    (sim : TimedSimulator coins slots) (point : Fin n → Residue modulus) (tape : Fin coins → Bool) (slot : Fin (h * slots))
    (assignment : Transcript (sim.queryLength.eval (parityCoordinateWordBound n h)))
    (hyes : (pointSATQueries n modulus e (timedParitySimulator n h sim) point tape slot).eval assignment = true) :
    let raw := pointRawSATQueries n modulus e sim point tape slot
    ∃ finish : SATWitnessVerificationTM.Cfg,
      Nonempty (EvalsToInTime SATWitnessVerificationTM.machine.step
        (SATWitnessVerificationTM.start raw (witnessWord raw assignment)) (some finish)
        (SATWitnessVerificationTM.timeBound raw.length)) ∧ finish.l = none ∧ finish.stk (.evaluate .results) = [true] :=
  RawParityWitnessVerifierTM.timed_point_sat_assignment n modulus hh e he coords hspec sim point tape slot assignment hyes

open Turing GridTiling NondeterministicTime GridTiling.TapeMachine.BinaryClock GridTiling.TapeMachine.BinaryClock.CounterInputTM StackMicrostep in
theorem stackMachinePolynomialTilingReduction {K Λ σ Choice : Type} {Γ : K → Type} [DecidableEq K] [Fintype Λ] [Fintype Choice] {program : Program Γ Λ σ Choice} [Fintype K] [Fintype σ] [∀ k, Fintype (Γ k)]
    (input : K) (letter : Bool → Γ input) (main : Λ) (r : σ) (accept : σ → Bool)
    (code : Boundary.Tile (CounterStackTile program) ≃ Fin (Fintype.card (Boundary.Tile (CounterStackTile program)))) :
    let header := payloadInput 0 input letter main r accept code
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) id (inputWord header)) ∧
      ∀ bits, let n := payloadTime bits
        TilingLanguage (inputWord header bits) ↔
        ∃ states : Fin (n + 1) → State Γ Λ σ, FittedTrace program n states ∧
          states 0 = payloadStart input letter main r (bits ++ [true]) ∧
          (states (Fin.last n)).control.phase = .ready none ∧ accept (states (Fin.last n)).control.register = true :=
  StackMicrostep.payload_polynomial_reduction input letter main r accept code

open Turing GridTiling NondeterministicTime GridTiling.TapeMachine.BinaryClock GridTiling.TapeMachine.BinaryClock.CounterInputTM StackMicrostep in
theorem stackMachineTableauAcceptanceSound {K Λ σ Choice : Type} {Γ : K → Type} [DecidableEq K] {program : Program Γ Λ σ Choice} (input : K) (letter : Bool → Γ input) (main : Λ) (r : σ) (accept : σ → Bool)
    (word : List Bool) {n time : Nat} {states : Fin (time + 1) → State Γ Λ σ}
    (traced : FittedTrace program n states) (first : states 0 = payloadStart input letter main r word)
    (halt : (states (Fin.last time)).control.phase = .ready none) (yes : accept (states (Fin.last time)).control.register = true) :
    ∃ finish ticks, Run (fun c => TM2.step (program c)) (payloadStart input letter main r word).collapse ticks finish ∧
      ticks ≤ time ∧ finish.l = none ∧ accept finish.var = true :=
  StackMicrostep.payload_trace_sound input letter main r accept word traced first halt yes

open Turing GridTiling NondeterministicTime GridTiling.TapeMachine.BinaryClock GridTiling.TapeMachine.BinaryClock.CounterInputTM StackMicrostep in
theorem stackMachineTableauAcceptanceComplete {K Λ σ Choice : Type} {Γ : K → Type} [DecidableEq K] [Fintype Λ] [Fintype Choice] {program : Program Γ Λ σ Choice} (input : K) (letter : Bool → Γ input) (main : Λ) (r : σ)
    (word : List Bool) {n ticks : Nat} {finish : TM2.Cfg Γ Λ σ}
    (run : Run (fun c => TM2.step (program c)) (payloadStart input letter main r word).collapse ticks finish)
    (halt : finish.l = none) (time : ticks * instructionClock program ≤ n)
    (space : word.length + ticks * instructionClock program ≤ n + 1) :
    ∃ states : Fin (n + 1) → State Γ Λ σ, FittedTrace program n states ∧
      states 0 = payloadStart input letter main r word ∧ states (Fin.last n) = State.ofTM2 finish :=
  StackMicrostep.payload_trace_complete input letter main r word run halt time space

open GridTiling GridTiling.TapeMachine.BinaryClock StackMicrostep in
theorem stackMachineCounterTilingTrace {K Λ σ Choice : Type} {Γ : K → Type} [DecidableEq K] [Fintype Λ] [Fintype Choice] {program : Program Γ Λ σ Choice} [Fintype K] [Fintype σ] [∀ k, Fintype (Γ k)]
    (bits : List Bool) (input : K) (letter : Bool → Γ input) (main : Λ) (r : σ) (accept : σ → Bool)
    (code : Boundary.Tile (CounterStackTile program) ≃ Fin (Fintype.card (Boundary.Tile (CounterStackTile program)))) :
    let n := payloadTime bits
    FullTiling (payloadInput n input letter main r accept code).grid ↔
      ∃ states : Fin (n + 1) → State Γ Λ σ, FittedTrace program n states ∧
        states 0 = payloadStart input letter main r (bits ++ [true]) ∧
        (states (Fin.last n)).control.phase = .ready none ∧ accept (states (Fin.last n)).control.register = true :=
  StackMicrostep.payload_stack_trace bits input letter main r accept code

open BinaryResidue BinaryIrreducible LocalArithmetization BatchAdvice RawSATBatch RawParityWitnessVerifierTM in
theorem rawParityAmplifiedAffineSATAdvice {h coins slots : Nat} (n : Nat) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] [Fintype (Residue modulus)] [DecidableEq (Residue modulus)]
    (hh : 0 < h) (hslots : 0 < slots) (e : Coefficients h ≃ Residue modulus) (he : ∀ x, e x = quotientValue modulus x)
    (coords : Fin h → Residue modulus →+ ZMod 2) (hspec : ∀ x i, coords i (e x) = x i)
    (nodes : Fin (degreeBound (parityConstraints n) + 1) → Residue modulus)
    (hnodes : Function.Injective nodes) (hnonzero : ∀ j, nodes j ≠ 0)
    (sim : TimedSimulator coins slots)
    (herror : ∀ word, word.length ≤ parityCoordinateWordBound n h →
      3 * eventCount (Fin coins → Bool) (fun tape =>
        sim.simulator.output word tape (fun i => answerBit (sim.simulator.query word tape i)) ≠ wordCircuitParity word) ≤ 2 ^ coins) :
    let typed := amplifiedParitySimulator n h sim
    let query := fun (_ : Fin (degreeBound (parityConstraints n) + 1)) => pointSATQueries n modulus e typed
    let respond := fun (_ : Fin (degreeBound (parityConstraints n) + 1)) => pointSATResponse n modulus e typed
    let readBit (value : Residue modulus) : Bool := decide (value = 1)
    let k := adviceTapeCount n ((degreeBound (parityConstraints n) + 1) * (h * (parityRepeats n h * slots)))
    ∃ (tapes : Fin k → ((Fin n → Residue modulus) × ParityRepeatTape n h coins)) (threshold : Nat), ∀ (x : Transcript n) guess,
      (∃ mask assignments,
        checkSATCertificates (fun j => affineBatchQueries nodes query (fun i => bit (x i)) (tapes j))
          (fun j => affineBatchOut nodes respond readBit (fun i => bit (x i)) (tapes j)) threshold guess mask assignments = true) ↔
      guess = wordCircuitParity (List.ofFn x) :=
  RawParityWitnessVerifierTM.amplified_timed_raw_affine_sat_advice n modulus hh hslots e he coords hspec nodes hnodes hnonzero sim herror

open BinaryResidue BinaryIrreducible LocalArithmetization LocalArithmetization.CoordinateCircuit BinarySumCheckField OracleDecision RawParityWitnessVerifierTM in
theorem rawParityConstructedNonadaptiveBatch (word : List Bool) (direction : Fin word.length → Coefficients (selectedParityFieldWidth word.length)) :
    ∃ modulus, selectedParityModulus word.length = some modulus ∧
      ∀ candidate, (constructedAffineDecision word direction).map (fun tree => tree.trace candidate) =
        some (List.ofFn (parityAffineQueries word.length modulus (selectedParityNodes word.length) word.get direction)) :=
  RawParityWitnessVerifierTM.constructed_affine_batch word direction

open BinaryResidue BinaryIrreducible LocalArithmetization LocalArithmetization.CoordinateCircuit BinarySumCheckField OracleDecision RawParityWitnessVerifierTM in
theorem rawParityConstructedAffineExact (word : List Bool) (direction : Fin word.length → Coefficients (selectedParityFieldWidth word.length)) :
    (constructedAffineDecision word direction).map (fun tree => tree.eval wordCircuitParity) = some (wordCircuitParity word) :=
  RawParityWitnessVerifierTM.constructed_affine_exact word direction

open BinaryResidue BinaryIrreducible LocalArithmetization LocalArithmetization.CoordinateCircuit BinarySumCheckField OracleDecision RawParityWitnessVerifierTM in
theorem rawParityConstructedField (n : Nat) :
    ∃ modulus : Coefficients (selectedParityFieldWidth n), selectedParityModulus n = some modulus ∧
      Irreducible (monicCandidate (selectedParityFieldWidth n) modulus) ∧ Function.Injective (selectedParityNodes n) ∧
      ∀ j, quotientValue modulus (selectedParityNodes n j) ≠ 0 :=
  RawParityWitnessVerifierTM.selected_parity_field n

open SATQueryCertificate in
theorem generatedSATQueryInNEXP (G : Generator) (work : ∀ k : G.machine.K, Fintype (G.machine.Γ k)) :
    NondeterministicTime.NEXP₂ (fun input => CircuitSATGeneratorTM.SAT (G.generate input)) :=
  SATGeneratedDecisionTM.generated_in_nexp G work

open Turing GridTiling NondeterministicTime StackMicrostep ClockedTM2Budget.Input in
theorem clockedStackTilingAcceptance {K Λ σ Choice : Type} {Γ : K → Type}
    [DecidableEq K] [Fintype K] [Fintype Λ] [Fintype Choice] [Fintype σ] [∀ k, Fintype (Γ k)]
    (program : Program Γ Λ σ Choice) (input : K) (letter : Bool → Γ input)
    (main : Λ) (r : σ) (test : σ → Bool) (exponent : Nat) (data : List Bool) :
    TilingLanguage (tilingWord program input letter main r test exponent data) ↔
      ∃ final ticks, Run (fun a => TM2.step (program a)) (baseStart input letter main r data) ticks final ∧
        ticks ≤ 2 ^ exponent ∧ final.l = none ∧ test final.var = true := 
  ClockedTM2Budget.Input.tiling_word_acceptance program input letter main r test exponent data

open Turing NondeterministicTime ClockedTM2Budget.Input in
theorem clockedStackFrameAcceptanceSound {K Λ σ Choice : Type} {Γ : K → Type} [DecidableEq K]
    {program : Choice → Λ → TM2.Stmt Γ Λ σ} {input : K} {letter : Bool → Γ input} {main : Λ}
    (r : σ) (exponent : Nat) (data suffix : List Bool)
    {c : Cfg (Γ := Γ) (Λ := Λ) (σ := σ)} {time : Nat}
    (run : Run (step program input letter main)
      (config .seed r { raw := inputFrame exponent data suffix } (fun _ => []) []) time c)
    (halt : c.l = none) (valid : c.var.rejected = false) :
    ∃ final ticks, Run (fun a => TM2.step (program a)) (baseStart input letter main r data) ticks final ∧
      ticks ≤ 2 ^ exponent ∧ final.l = none ∧ final.var = c.var.base := 
  ClockedTM2Budget.Input.frame_acceptance_sound r exponent data suffix run halt valid

open Turing NondeterministicTime ClockedTM2Budget.Input in
theorem clockedStackFrameAcceptanceComplete {K Λ σ Choice : Type} {Γ : K → Type} [DecidableEq K]
    {program : Choice → Λ → TM2.Stmt Γ Λ σ} {input : K} {letter : Bool → Γ input} {main : Λ}
    (r : σ) (exponent : Nat) (data suffix : List Bool) {final : TM2.Cfg Γ Λ σ} {ticks : Nat}
    (run : Run (fun a => TM2.step (program a)) (baseStart input letter main r data) ticks final)
    (le : ticks ≤ 2 ^ exponent) (halt : final.l = none) :
    ∃ c time, Run (step program input letter main)
      (config .seed r { raw := inputFrame exponent data suffix } (fun _ => []) []) time c ∧
      time ≤ exponent + 3 * data.length + suffix.length + 7 + ticks * ClockedTM2Budget.Machine.finishCost (exponent + 1) ∧
      c.l = none ∧ c.var.rejected = false ∧ c.var.base = final.var := 
  ClockedTM2Budget.Input.frame_acceptance_complete r exponent data suffix run le halt

open StateTransition in
theorem rawSATFramedDispatch {coins slots : Nat} (sim : RawSATBatch.TimedSimulator coins slots)
    (word : List Bool) (tape : Fin coins → Bool) :
    Nonempty (EvalsToInTime (RawSATFramedTransport.step RawSATBatch.answerBit)
      (RawSATFramedTransport.start (sim.before.generate (RawSATBatch.beforeInput word tape)))
      (some (.done (List.ofFn fun i => RawSATBatch.answerBit (sim.simulator.query word tape i))))
      (6 + slots * (5 * sim.queryLength.eval word.length + 13))) := 
  RawSATFramedTransport.timed_simulator_framed_transport sim word tape

open ParityIsolation BatchAdvice BinaryResidue in
theorem rawSATRandomizedParityBatch (word : List Bool) :
    (CircuitSATGeneratorTM.SAT word →
      3 * eventCount (Coin word.length → Bool) (fun tape => rawIsolationAnswer word tape wordCircuitParity = false) ≤
        2 ^ Fintype.card (Coin word.length)) ∧
    (¬CircuitSATGeneratorTM.SAT word → ∀ tape : Coin word.length → Bool,
      rawIsolationAnswer word tape wordCircuitParity = false) := 
  ParityIsolation.randomized_raw_sat_to_parity word

open ParityIsolation in
theorem rawSATRandomizedParityResources (word : List Bool) (tape : Coin word.length → Bool) :
    (rawIsolationBatch word tape).length = 9 * (word.length + 3) ∧
      ∀ query ∈ rawIsolationBatch word tape, query.length ≤ querySizeBound ((word.length + 7) ^ 2) := 
  ParityIsolation.raw_sat_to_parity_resources word tape

open ParityIsolation in
theorem rawSATRandomizedParityCoins (n : Nat) :
    Fintype.card (Coin n) ≤ 9 * (n + 3) * (n + 2) * (n + 1) := 
  ParityIsolation.isolation_fair_coin_bound n

open Turing StateTransition SATExhaustiveTM in
theorem satRawExponentialMachine :
    ∃ C : Nat, ∀ word : List Bool, ∃ c b, Nonempty (EvalsToInTime machine.step (initList machine word)
        (some c) (2 ^ (3 * word.length + C))) ∧
      c.l = none ∧ c.stk .answer = [b] ∧ (b = true ↔ CircuitSATGeneratorTM.SAT word) := by
  refine ⟨SATExhaustiveTM.exponentOffset, fun word => ?_⟩
  obtain ⟨c, run, stop, answer⟩ := SATExhaustiveTM.run_exponential word
  exact ⟨c, SATQueryCertificate.decideWord word, run, stop, answer, SATQueryCertificate.decides_sat word⟩

open Turing StateTransition SATQueryCertificate SATGeneratedDecisionTM in
theorem satGeneratedExponentialMachine (G : Generator) :
    ∃ p : Polynomial Nat, ∀ input : List Bool, ∃ c : Cfg G, ∃ b,
      Nonempty (EvalsToInTime (machine G).step (initList (machine G) (inputBits G input)) (some c)
        (2 ^ p.eval input.length)) ∧ c.l = none ∧ c.stk (.inr .answer) = [b] ∧
      (b = true ↔ CircuitSATGeneratorTM.SAT (G.generate input)) := by
  refine ⟨SATGeneratedDecisionTM.exponent G, fun input => ?_⟩
  obtain ⟨c, run, stop, _, answer⟩ := SATGeneratedDecisionTM.run_generated_exponential G input
  exact ⟨c, decideWord (G.generate input), run, stop, answer, decides_sat (G.generate input)⟩

open Turing StateTransition SATQueryCertificate SATQueryCertificate.ProgramRank in
theorem satProgramRankLocalFieldMachine (G : Generator) :
    ∃ p : Polynomial Nat, ∀ {raw : List Bool} {I : Instance}
      (_ : readInstance raw = some I) (i : Fin I.queries) (h : History i),
      ∃ header suffix, RankHeaderTM.readHeader raw = some header ∧
      ∃ (c : SATProgramFieldDecisionTM.Cfg G) (b : Bool),
        Nonempty (EvalsToInTime (SATProgramFieldDecisionTM.machine G).step
          (SATProgramFieldDecisionTM.start G header.circuits (List.ofFn h) i.val) (some c)
          (5 * raw.length + 6 + 2 ^ p.eval (3 * raw.length + 1))) ∧
        c.l = none ∧ c.stk (.inl .source) = suffix ∧ c.stk (.inr (.inr .answer)) = [b] ∧
        (b = true ↔ CircuitSATGeneratorTM.SAT (G.generate (frame (I.localProgram i) (List.ofFn h)))) := by
  refine ⟨SATGeneratedDecisionTM.exponent G, fun parsed i h => ?_⟩
  obtain ⟨header, suffix, dec, c, run, stop, rest, answer⟩ := run_local_field G parsed i h
  exact ⟨header, suffix, dec, c, localBit G _ i h, run, stop, rest, answer, decides_sat _⟩

theorem tilingNEXPHard : NondeterministicTime.NEXP₂Hard GridTiling.TilingLanguage := 
  NondeterministicTime.tiling_hard

theorem globalRankNEXPComplete : NondeterministicTime.NEXP₂Complete GlobalRankEncoding.Language := 
  NondeterministicTime.global_rank_complete

theorem actualRankNEXPComplete : NondeterministicTime.NEXP₂Complete ActualRankEncoding.Language := 
  NondeterministicTime.actual_rank_complete

open Turing NondeterministicTime in
theorem actualRankLastBitNEXPHard (language : List Bool → Prop) (member : NEXP₂ language) :
    ∃ f : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id f) ∧
      ∀ data, (∃ base, ActualRankEncoding.readInstance (f data) = some (ActualRankEncoding.ofLastBit base)) ∧
        (language data ↔ ActualRankEncoding.Language (f data)) := 
  NondeterministicTime.actual_rank_last_bit_hard language member

theorem circuitSATRankNEXPComplete : NondeterministicTime.NEXP₂Complete CircuitSATGeneratorTM.RankLanguage := 
  NondeterministicTime.circuit_sat_rank_complete

open ParityIsolation BatchAdvice BinaryResidue in
theorem rawSATRandomizedSingleParity (word : List Bool) :
    (CircuitSATGeneratorTM.SAT word →
      3 * eventCount (Coin word.length → Bool) (fun tape => wordCircuitParity (rawIsolationSingle word tape) = false) ≤
        2 ^ Fintype.card (Coin word.length)) ∧
    (¬CircuitSATGeneratorTM.SAT word → ∀ tape : Coin word.length → Bool,
      wordCircuitParity (rawIsolationSingle word tape) = false) := 
  ParityIsolation.randomized_raw_sat_to_single_parity word

open ParityIsolation in
theorem rawSATRandomizedSingleParitySize (word : List Bool) (tape : Coin word.length → Bool) :
    (rawIsolationSingle word tape).length ≤ singleQuerySizeBound word.length := 
  ParityIsolation.raw_isolation_single_size word tape

open TodaCountLift BatchAdvice in
theorem todaSingleRawCount {outer leaf : Nat} (verify : UnboundedFormula (Fin (outer + leaf))) :
    let levels := Nat.log 2 outer + 1
    decode (2 ^ (2 ^ levels)) (exactCount (countWord verify levels)) =
      eventCount (Transcript outer) (fun a => eventCount (Transcript leaf)
        (fun w => verify.eval (Fin.addCases a w) = true) % 2 = 1) := 
  TodaCountLift.one_exact_circuit_count verify

open TodaCountLift in
theorem todaSingleRawCountSize {outer leaf : Nat} (verify : UnboundedFormula (Fin (outer + leaf))) :
    let t := Nat.log 2 outer + 1
    let scale := (2 * (outer + 1)) ^ 2
    let arity := outer + scale * (leaf + 1)
    let nodeBound := (verify.size + (outer + 1) * (2 * (leaf + 1) + 14)) * scale
    (countWord verify t).length ≤ 2 * arity + 4 + (5 + arity) * nodeBound := 
  TodaCountLift.count_word_polynomial_size verify

open Turing StateTransition SATQueryCertificate SATProgramFieldMonotoneTM in
theorem satProgramRankLocalMonotonicityMachine (G : Generator) :
    ∃ exponent : Polynomial Nat, ∀ {raw : List Bool} {I : ProgramRank.Instance}
      (_ : ProgramRank.readInstance raw = some I) {header : RankHeaderTM.Header}
      (_ : RankHeaderTM.readHeader raw = some header) (i : Fin I.queries),
      let pos := List.ofFn (I.signs.positive i)
      let neg := List.ofFn (I.signs.negative i)
      ∃ c : Cfg G, Nonempty (EvalsToInTime (machine G).step (start G header.circuits i.val pos neg)
        (some c) (2 ^ exponent.eval raw.length)) ∧ c.l = none ∧
        (accepted c = true ↔ ∀ p q : History i,
          LocalLE I.signs.graph i p q → ProgramRank.system G I i p → ProgramRank.system G I i q) := by
  refine ⟨SATProgramFieldMonotoneTM.fieldExponent G, ?_⟩
  intro raw I parsed header headed i
  exact SATProgramFieldMonotoneTM.run_field_exponential G parsed headed i

theorem singleFixedRuleTilingNEXPHard :
    ∃ header : GridTiling.TilingInput, NondeterministicTime.NEXP₂Hard (NondeterministicTime.FixedTilingLanguage header) := 
  NondeterministicTime.single_fixed_rule_tiling_hard

open Turing NondeterministicTime in
theorem actualRankShallowLastBitNEXPHard (language : List Bool → Prop) (member : NEXP₂ language) :
    ∃ f : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id f) ∧
      ∀ data, (∃ base, ActualRankEncoding.readInstance (f data) = some (ActualRankEncoding.ofLastBit base) ∧
        base.formula.depth ≤ 18) ∧ (language data ↔ ActualRankEncoding.Language (f data)) := 
  NondeterministicTime.actual_rank_shallow_last_bit_hard language member

open OracleDiagonal OracleDiagonal.ClockedLayerMarkTM NondeterministicTime in
theorem clockedLayerMarkAcceptance (O : Oracle) (addressPrefix : Word) (n : Nat) :
    (∃ c ticks, Run (step O) (start addressPrefix n) ticks c ∧ ticks ≤ clock addressPrefix n ∧
        c.l = none ∧ c.var = some true) ↔
      ∃ mark : Word, mark.length = n ∧ O (addressPrefix ++ mark) = true := 
  OracleDiagonal.ClockedLayerMarkTM.acceptance_exact O addressPrefix n

open OracleDiagonal OracleDiagonal.ClockedLayerMarkTM NondeterministicTime in
theorem clockedLayerPreparedThreshold (O : Oracle) (q cut : Nat) (positive : 0 < cut) (fits : cut < 2 ^ q) :
    (∃ c ticks, Run (step O) (start (ClockedLayerThreshold.markAddress q cut []) (4 * q)) ticks c ∧
      ticks ≤ 10 * q + 4 ∧ c.l = none ∧ c.var = some true) ↔ layerThreshold q cut O = true := 
  OracleDiagonal.ClockedLayerMarkTM.prepared_threshold O q cut positive fits

open OracleDiagonal OracleDiagonal.RawLayerThresholdTM NondeterministicTime Turing in
theorem rawLayerNondeterministicThreshold (O : Oracle) (raw : Word) :
    (∃ c time, Run (step O) (initList machine raw) time c ∧ time ≤ 16 * (raw.length + 1) ∧ accepts c) ↔
      RawClassicalLayerBisection.answer O raw = true := 
  OracleDiagonal.RawLayerThresholdTM.raw_accepts O raw

open OracleDiagonal OracleDiagonal.QuantumOracleCircuit OracleDiagonal.UniformQuantumCircuit QuantumQuery.GateCircuit
    Nat.Partrec Turing StateTransition in
theorem relativeUniformRawNPSeparation {G V C : Type} [Encodable G] [Encodable V]
    (library : Library G) (verifiers : VerifierLibrary V C) :
    ∃ O : Oracle,
      (∀ raw : Word,
        (∃ c time, NondeterministicTime.Run (RawLayerThresholdTM.step O) (initList RawLayerThresholdTM.machine raw) time c ∧
          time ≤ 16 * (raw.length + 1) ∧ RawLayerThresholdTM.accepts c) ↔ RawClassicalLayerBisection.answer O raw = true) ∧
      (∀ word : Word, ∃ c, Nonempty (EvalsToInTime (RawClassicalLayerBisection.step O)
        (initList RawClassicalLayerBisection.machine word) (some c) (RawClassicalLayerBisection.clock word.length)) ∧
        RawClassicalLayerBisection.step O c = Option.none ∧
        ((ThresholdEncoding.readNat (c.stk .output) % 2) == 1) = RawClassicalLayerBisection.language O word) ∧
      (∀ generator : Code, TotalCircuitCode (V := V) library generator → PolynomialResources library verifiers generator →
        SublogRounds (V := V) library generator → ∀ floor, ∃ q ≥ floor,
          UniformQuantumCircuit.score library verifiers generator q O < 2 / 3) := by
  obtain ⟨O, classical, quantum⟩ := OracleDiagonal.relative_circuit_separation library verifiers
  exact ⟨O, RawLayerThresholdTM.raw_accepts O, classical, quantum⟩

open TodaExistential TodaExistential.Quantifiers BatchAdvice in
theorem todaFairParityPrefix (qs : Quantifiers) (body : Assignments qs → Bool) :
    3 * eventCount (CoinPosition qs → Bool)
      (fun tape => StaticParity.parity (compile qs body (decodeSeed qs tape)) ≠ trueFor qs body) ≤
      2 ^ Fintype.card (CoinPosition qs) := 
  TodaExistential.Quantifiers.randomized_fair_parity_prefix qs body

open TodaExistential TodaExistential.Quantifiers in
theorem todaPrefixPolynomialResources (d : Nat) :
    ∃ (witness coin : Polynomial Nat), ∀ (qs : Quantifiers) (largest : Nat), depth qs = d → maxWidth qs ≤ largest →
      witnessWidth qs ≤ witness.eval largest ∧ Fintype.card (CoinPosition qs) ≤ coin.eval largest := 
  TodaExistential.Quantifiers.fixed_depth_resource_polynomials d

open TodaExistential TodaExistential.Quantifiers in
theorem todaPrefixVerifierCalls (qs : Quantifiers) (body : Assignments qs → Bool)
    (tape : Seed qs) (w : Transcript (witnessWidth qs)) (largest : Nat) (bound : maxWidth qs ≤ largest) :
    (compileWork qs body tape w).2 ≤ (2 * (9 * (largest + 3)) * (16 * (largest + 4))) ^ depth qs := 
  (TodaExistential.Quantifiers.compile_work_bound qs body tape w).trans (TodaExistential.Quantifiers.calls_at_depth qs largest bound)

theorem actualRankExactFPWithNEXP : BitOracleTime.FPWithNEXP₂ BitOracleTime.actualRankBits := 
  BitOracleTime.actual_exact_polytime

theorem globalRankExactFPWithNEXP : BitOracleTime.FPWithNEXP₂ BitOracleTime.globalRankBits := 
  BitOracleTime.global_exact_polytime

open Turing StateTransition SATQueryCertificate SATProgramRawSignsTM in
theorem satProgramRankRawSignsMachine (G : Generator) :
    ∃ exponent : Polynomial Nat, ∀ {raw : List Bool} {I : ProgramRank.Instance}
      (_ : ProgramRank.readInstance raw = some I),
      ∃ header c, RankHeaderTM.readHeader raw = some header ∧
        Nonempty (EvalsToInTime (machine G).step (initList (machine G) raw) (some c) (2 ^ exponent.eval raw.length)) ∧
        c.l = none ∧ (verdict c.var = some true ↔ Respects I.signs.graph (ProgramRank.system G I)) ∧
        (verdict c.var = some true → c.stk (input G) = header.circuits) := 
  ⟨SATProgramRawSignsTM.signsExponent G, fun parsed => SATProgramRawSignsTM.run_raw_signs_exponential G parsed⟩

open Turing NondeterministicTime in
theorem actualRankSingleExactValue (language : List Bool → Prop) (member : NEXP₂ language) :
    ∃ f : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id f) ∧
      ∀ raw, ∃ I, ActualRankEncoding.readInstance (f raw) = some I ∧
        (language raw ↔ I.threshold ≤ ThresholdEncoding.readNat (BitOracleTime.actualRankBits (f raw))) := BitOracleTime.actual_rank_one_value_call language member

open AdaptiveSATBlocks SATQueryCertificate BatchAdvice in
theorem adaptiveSATThreeBinaryBlocks (G : Generator) (coins calls : Polynomial Nat)
    (input : List Bool) :
    let s := uniformLayout G coins calls input.length
    let query := uniformQuery G coins calls input
    ∀ (out : Output s) (answer : Bool),
      3 * eventCount (Tape s.coins) (fun tape =>
        out tape (run (fun i past => CircuitSATGeneratorTM.SAT (query tape i past))) ≠ answer) ≤
        Fintype.card (Tape s.coins) →
      ((∃ first : Transcript s.firstSize, ∀ second : Transcript s.secondSize, ∃ third : Transcript s.thirdSize,
        check s query out first second third = true) ↔ answer = true) := AdaptiveSATBlocks.generated_raw_sat_three_binary_blocks G coins calls input

open AdaptiveSATBlocks SATQueryCertificate in
theorem adaptiveSATUniformBlockSizes (G : Generator) (coins calls : Polynomial Nat) :
    ∃ p₁ p₂ p₃ : Polynomial Nat,
      ∀ length, let s := uniformLayout G coins calls length
      s.firstSize = p₁.eval length ∧ s.secondSize = p₂.eval length ∧ s.thirdSize = p₃.eval length := AdaptiveSATBlocks.uniform_block_sizes G coins calls

open PrimeModReadout FixedModCounting TodaExistential TodaExistential.Quantifiers in
theorem todaFixedModFairPrefix (q : Nat) (hq : 2 ≤ q) (qs : Quantifiers) (body : Assignments qs → Bool) :
    ∃ p, p.Prime ∧ p ∣ q ∧
      3 * eventCount (CoinPosition qs → Bool) (fun tape => nonzeroMod q
        (scaledVerifier (q / p) (prefixVerifier p qs body (decodeSeed qs tape))) ≠ trueFor qs body) ≤
          2 ^ Fintype.card (CoinPosition qs) := PrimeModReadout.randomized_fixed_mod_prefix q hq qs body

open PrimeModReadout TodaExistential TodaExistential.Quantifiers in
theorem todaFixedPrimeWitnessBound (p : Nat) (hp : 2 ≤ p) (d : Nat) :
    ∃ bound : Polynomial Nat, ∀ (qs : Quantifiers) (largest : Nat), depth qs = d → maxWidth qs ≤ largest →
      Fintype.card (PrefixWitness p qs) ≤ 2 ^ bound.eval largest := PrimeModReadout.fixed_prime_witness_polynomial p hp d

open Turing in
theorem todaStrictMajorityRawMachine (k : Nat) (answers : Transcript (2 * k)) :
    Nonempty (TM2OutputsInTime StrictMajorityTM.machine (ThresholdEncoding.unary k ++ List.ofFn answers)
      (some [TodaExistential.majority answers]) (6 * k + 4)) := StrictMajorityTM.tm_clock_for_toda_majority k answers

open Turing in
theorem todaUnframedMajorityRawMachine (k : Nat) (answers : Transcript (2 * k)) :
    Nonempty (TM2OutputsInTime UnframedMajorityTM.machine (List.ofFn answers)
      (some [TodaExistential.majority answers]) (4 * k + 2)) := UnframedMajorityTM.tm_clock_for_toda_majority k answers

open Turing StateTransition SATQueryCertificate SATProgramShapeVerifierTM in
theorem satProgramRankWitnessShapeMachine {raw : List Bool} {I : ProgramRank.Instance} (parsed : ProgramRank.readInstance raw = some I)
    (witness : List Bool) :
    ∃ shape c, ActualRankEncoding.readInstance shape = some (ProgramRank.witnessShape I) ∧
      Nonempty (EvalsToInTime machine.step (start raw witness) (some c) (timeBound raw.length shape.length witness.length)) ∧
      c.l = none ∧ accepted c.var = ActualRankEncoding.checkInstance (ProgramRank.witnessShape I) witness := SATProgramShapeVerifierTM.run_witness_shape parsed witness

open Turing StateTransition SATQueryCertificate SATProgramCertifyRowsTM in
theorem satProgramRankCertifyRowsMachine (G : Generator) :
    ∃ exponent : Polynomial Nat, ∀ {raw : List Bool} {I : ProgramRank.Instance} {header : RankHeaderTM.Header}
      (_ : ProgramRank.readInstance raw = some I) (_ : RankHeaderTM.readHeader raw = some header)
      (witness : List Bool) (_ : I.threshold < 2 ^ I.queries) (_ : witness.length = (I.threshold + 1) * I.queries),
      ∃ c : Cfg G, Nonempty (EvalsToInTime (machine G).step (start G header.circuits witness I.queries) (some c)
        (2 ^ exponent.eval raw.length)) ∧ c.l = none ∧
        (verdict c.var = some true ↔ ProgramRank.certifyRows G I witness) := ⟨SATProgramCertifyRowsTM.certificateExponent G, fun parsed headed witness threshold length =>
    SATProgramCertifyRowsTM.run_certify_rows_exponential G parsed headed witness threshold length⟩

open Turing RawSATBatchOracleTM in
theorem rawSATBatchFrameOracleMachine (oracle : List Bool → Bool) (words : List (List Bool)) (cap : Nat) (fits : ∀ word ∈ words, word.length ≤ cap) :
    RunsIn oracle (initList base (RawSATBatch.frameWords words)) (haltList base (words.map oracle))
      (3 + words.length * (4 * cap + 8)) := by
  obtain ⟨run⟩ := frame_oracle_clock oracle words
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans (frame_oracle_clock_le words cap fits)⟩⟩

open SATQueryCertificate NondeterministicTime in
theorem satProgramRankInNEXP (G : Generator) (work : ∀ k : G.machine.K, Fintype (G.machine.Γ k)) :
    NEXP₂ (ProgramRank.Language G) := SATProgramRankNondeterministic.rank_in_nexp G work

open Turing StateTransition SATQueryCertificate SATProgramRankVerifierTM in
theorem satProgramRankMalformedMachine (G : Generator) {raw : List Bool} (malformed : ProgramRank.readInstance raw = none) (witness : List Bool) :
    ∃ c n, Nonempty (EvalsToInTime (machine G).step (start G raw witness) (some c) n) ∧
      c.l = none ∧ verdict c.var = false := SATProgramRankVerifierTM.run_malformed G malformed witness

open RawSATBatchOracleTM in
theorem rawSATBatchTotalMachine (language : List Bool → Prop) :
    BitOracleTime.ComputesIn machine language totalClock (frameOutput (BitOracleTime.characteristic language)) := RawSATBatchOracleTM.frame_oracle_total language

open RawSATBatch in
theorem rawSATTimedReplyMachine {coins slots : Nat} (sim : TimedSimulator coins slots) :
    ∃ time : Polynomial Nat, BitOracleTime.ComputesIn (replyMachine sim.before)
      CircuitSATGeneratorTM.SAT time (replies sim.before) ∧
      ∀ word tape, replies sim.before (beforeInput word tape) =
        List.ofFn (fun i => answerBit (sim.simulator.query word tape i)) := RawSATBatch.timed_simulator_replies sim

open Turing StateTransition PaddedSATWitnessTM in
theorem rawSATPaddedWitnessMachine (word : List Bool) {width : Nat} (fits : word.length ≤ width) (a : Transcript width) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start word (List.ofFn a)) (some c) (timeBound word.length)) ∧
      c.l = none ∧ (c.stk results).headD false = (RawSATBatch.paddedCircuit width word).eval a := PaddedSATWitnessTM.run_padded word fits a

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks in
theorem adaptiveSATUniformOccurrenceMachine (G : Generator) (coins calls : Polynomial Nat) (input : List Bool) :
    let s := uniformLayout G coins calls input.length
    ∀ (tapes : Tapes s) (i : Fin s.slots) (past : History i) (a : Transcript s.witness),
      let place := finProdFinEquiv.symm i
      let program := frame input (tapeWord (tapes place.1))
      let h := List.ofFn (repeatedHistory i past)
      ∃ c, Nonempty (EvalsToInTime (GeneratedSATWitnessTM.machine G).step
        (GeneratedSATWitnessTM.start G (frame program h) (List.ofFn a)) (some c)
        ((GeneratedSATWitnessTM.clock G).eval (4 * input.length + 2 * s.coins + s.calls + 3))) ∧
        c.l = none ∧ (c.stk (.inr PaddedSATWitnessTM.results)).headD false =
          verify s (uniformQuery G coins calls input) tapes i past a := AdaptiveSATBlocks.verify_uniform_occurrence G coins calls input

open AdaptiveSATBlocks SATQueryCertificate BatchAdvice in
theorem adaptiveSATDualBinaryBlocks (G : Generator) (coins calls : Polynomial Nat) (input : List Bool) :
    let s := uniformLayout G coins calls input.length
    let query := uniformQuery G coins calls input
    ∀ (out : Output s) (answer : Bool),
      3 * eventCount (Tape s.coins) (fun tape =>
        out tape (run (fun i past => CircuitSATGeneratorTM.SAT (query tape i past))) ≠ answer) ≤
        Fintype.card (Tape s.coins) →
      ((∃ first : Transcript s.firstSize, ∀ second : Transcript s.secondSize, ∃ third : Transcript s.thirdSize,
        check s query out first second third = true) ↔ answer = true) ∧
      ((∀ first : Transcript s.firstSize, ∃ second : Transcript s.secondSize, ∀ third : Transcript s.thirdSize,
        check s query (fun tape x => !(out tape x)) first second third = false) ↔ answer = true) := AdaptiveSATBlocks.generated_dual_binary_blocks G coins calls input

open Turing StateTransition AdaptiveSATBlocks AdaptiveSATRowSelect in
theorem adaptiveSATSelectRow {m width : Nat} (mask : Transcript (m + 1)) (table : Transcript ((m + 1) * width)) :
    let j := (selected mask).getD ⟨0, Nat.zero_lt_succ m⟩
    ∃ c, Nonempty (EvalsToInTime machine.step (start (List.ofFn mask) (List.ofFn table) width) (some c)
      (timeBound (m + 1) width)) ∧ c.l = none ∧ c.stk (.inr .output) = List.ofFn (readTable table j) := AdaptiveSATRowSelect.run_selected_row mask table

open Turing StateTransition AdaptiveSATBlocks AdaptiveSATShiftTM in
theorem adaptiveSATShiftedRandomMachine (s : Layout) (mask : Transcript s.shifts) (table : Transcript s.firstSize) (random : Transcript s.tapeSize) :
    let j := (selected mask).getD ⟨0, Nat.zero_lt_succ _⟩
    ∃ c, Nonempty (EvalsToInTime machine.step (start (List.ofFn mask) (List.ofFn table) (List.ofFn random) s.tapeSize)
      (some c) (timeBound s.shifts s.tapeSize)) ∧
      c.l = none ∧ c.stk (.inr .output) = packed s (readTapes s random * readShifts s table j) := AdaptiveSATShiftTM.run_shifted_random s mask table random

open Turing StateTransition SATQueryCertificate GeneratedSATWitnessCall in
theorem generatedSATReusableWitnessMachine (G : Generator) (program history : List Bool) {width : Nat}
    (fits : (G.query program history).length ≤ width) (a : Transcript width) :
    Nonempty (EvalsToInTime (machine G).step (start G (frame program history) (List.ofFn a))
      (some (final G ((RawSATBatch.paddedCircuit width (G.query program history)).eval a)))
      (timeBound G (frame program history).length width)) := GeneratedSATWitnessCall.run_call G program history fits a

open RawSATBatch BitOracleTime in
theorem rawSATBatchSimulatorTrace {coins slots : Nat} (sim : TimedSimulator coins slots) (oracle : List Bool → Bool) :
    ∃ batch, TracedComputesIn (simulatorMachine sim) oracle (simulatorTime sim) (simulatorValueWith sim oracle) batch ∧
      ∀ word tape, batch (beforeInput word tape) = List.ofFn (sim.simulator.query word tape) ∧
        simulatorValueWith sim oracle (beforeInput word tape) =
          [sim.simulator.output word tape (fun i => oracle (sim.simulator.query word tape i))] := RawSATBatch.timed_simulator_trace sim oracle

open RawSATBatch BitOracleTime BatchAdvice in
theorem rawSATTimedBatchInBPP {coins slots : Nat} (sim : TimedSimulator coins slots)
    (language : List Bool → Prop) (error : ∀ word,
      3 * eventCount (Fin coins → Bool) (fun tape =>
        sim.simulator.output word tape (fun i => answerBit (sim.simulator.query word tape i)) ≠
          characteristic language word) ≤ Fintype.card (Fin coins → Bool)) :
    BPPWithSATBatch language := RawSATBatch.bpp_with_sat_batch_of_timed sim language error

open Turing StateTransition BitOracleTime ActualRankValueQueryTM in
theorem actualRankValueDecidesNEXP (language : List Bool → Prop) (member : NondeterministicTime.NEXP₂ language) :
    ∃ reduce : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id reduce) ∧
      ∀ raw, Nonempty (EvalsToInTime (machine.step actualRankBits)
        (initList machine.toFinTM2 (reduce raw)) (some (final (characteristic language raw))) (clock (reduce raw).length)) := ActualRankValueQueryTM.decide_nexp_query language member

open Turing StateTransition in
theorem adaptiveSATLocalHistoryMachine {copies slots : Nat} (trace : Transcript (copies * slots)) (i : Fin (copies * slots)) :
    let pair := finProdFinEquiv.symm i
    let code := List.ofFn (repeatedTranscript trace pair.1)
    let past := List.ofFn (repeatedHistory i (history trace i))
    Nonempty (EvalsToInTime SATFramePayloadTM.machine.step
      (SATFramePayloadTM.config (some .take) code (List.replicate pair.2.val true) [] [])
      (some (SATFramePayloadTM.final (code.drop pair.2.val) past)) (2 * (pair.2.val + 1))) := AdaptiveSATBlocks.local_history_machine trace i

open BitOracleTime in
theorem actualRankFPWithNEXPComplete : BitValueOracleTime.FPWithNEXP₂Complete actualRankBits := BitOracleTime.actual_rank_fp_nexp_complete

open BitOracleTime in
theorem globalRankFPWithNEXPComplete : BitValueOracleTime.FPWithNEXP₂Complete globalRankBits := BitOracleTime.global_rank_fp_nexp_complete

open RawSATBatch BitOracleTime in
theorem rawSATUniformSimulatorTrace (sim : UniformTimedSimulator) (oracle : List Bool → Bool) :
    ∃ batch, TracedComputesIn sim.machine oracle sim.rawTime (sim.value oracle) batch ∧
      ∀ word tape, batch (beforeInput word tape) = List.ofFn (sim.query word tape) ∧
        sim.value oracle (beforeInput word tape) =
          [sim.output word tape (fun i => oracle (sim.query word tape i))] := RawSATBatch.uniform_timed_trace sim oracle

open RawSATBatch BitOracleTime BatchAdvice in
theorem rawSATUniformBatchInBPP (sim : UniformTimedSimulator) (language : List Bool → Prop)
    (error : ∀ word, 3 * eventCount (Fin (sim.coins.eval word.length) → Bool) (fun tape =>
      sim.output word tape (fun i => answerBit (sim.query word tape i)) ≠ characteristic language word) ≤
      Fintype.card (Fin (sim.coins.eval word.length) → Bool)) :
    BPPWithSATBatch language := RawSATBatch.bpp_with_sat_batch_of_uniform sim language error

open RawSATBatch in
theorem rawSATUniformQueryResources (sim : UniformTimedSimulator) {maxLength : Nat} (word : List Bool)
    (tape : Fin (sim.coins.eval word.length) → Bool) (fits : word.length ≤ maxLength) :
    let queries := List.ofFn (sim.query word tape)
    queries.length ≤ sim.slots.eval maxLength ∧
      (∀ query ∈ queries, query.length ≤ sim.queryLength.eval maxLength) ∧
      RawSATBatchOracleTM.frameClock queries ≤ 3 + sim.slots.eval maxLength * (4 * sim.queryLength.eval maxLength + 8) := RawSATBatch.uniform_query_resources sim word tape fits

open Turing StateTransition AdaptiveSATBlocks SATQueryCertificate in
theorem adaptiveSATRawOccurrenceMachine (G : Generator) (coins calls : Polynomial Nat) (input : List Bool) :
    let s := uniformLayout G coins calls input.length
    ∀ (tapes : Tapes s) (i : Fin s.slots) (past : History i) (a : Transcript s.witness),
      let p := finProdFinEquiv.symm i
      let random := tapeWord (tapes p.1)
      let pastWord := List.ofFn (repeatedHistory i past)
      Nonempty (EvalsToInTime (SATWitnessOccurrenceTM.machine G).step
        (SATWitnessOccurrenceTM.start G input random pastWord (List.ofFn a))
        (some (SATWitnessOccurrenceTM.final G (verify s (uniformQuery G coins calls input) tapes i past a)))
        ((occurrenceTime G coins calls).eval input.length)) := AdaptiveSATBlocks.run_uniform_occurrence G coins calls input

open Turing StateTransition AdaptiveSATBlocks in
theorem adaptiveSATTraceCursor {slots width : Nat} (trace : Transcript slots) (bank : Transcript (slots * width))
    (i : Fin slots) :
    let before := List.ofFn (history trace i)
    let word := List.ofFn trace
    let witnesses := List.ofFn bank
    Nonempty (EvalsToInTime SATTraceCursorTM.machine.step
      (SATTraceCursorTM.start (word.drop i.val) (witnesses.drop (i.val * width)) before width)
      (some (SATTraceCursorTM.final (trace i) (word.drop (i.val + 1)) (witnesses.drop ((i.val + 1) * width))
        before (List.ofFn (readTable bank i)))) (SATTraceCursorTM.timeBound i.val width)) := AdaptiveSATBlocks.run_trace_cursor trace bank i

open Turing StateTransition SATQueryCertificate SATClaimStepTM in
theorem adaptiveSATClaimStep (G : Generator) (word tape traceTail witnessTail before : List Bool) (claim : Bool)
    {width : Nat} (a : Transcript width) (fits : (G.query (frame word tape) before).length ≤ width) :
    Nonempty (EvalsToInTime (machine G).step (start G word tape (claim :: traceTail) (List.ofFn a ++ witnessTail) before width)
      (some (final G traceTail witnessTail (before ++ [claim]) width
        (claim && !((RawSATBatch.paddedCircuit width (G.query (frame word tape) before)).eval a))))
      (timeBound G word.length tape.length before.length width)) := SATClaimStepTM.run_claim G word tape traceTail witnessTail before claim a fits

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks SATClaimRowTM in
theorem adaptiveSATClaimRow (G : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (tapes : AdaptiveSATBlocks.Tapes s) (trace : Transcript s.slots) (yes : Fin s.slots → Transcript s.witness)
      (copy : Fin s.copies) (rest : List Bool),
    let random := tapeWord (tapes copy)
    let bits := List.ofFn (repeatedTranscript trace copy)
    let cert := (List.ofFn fun j : Fin s.calls => List.ofFn (yes (repeatedIndex copy j))).flatten
    let ok := fun j : Fin s.calls => let i := repeatedIndex copy j
      !(trace i) || verify s (uniformQuery G coins calls word) tapes i (history trace i) (yes i)
    Nonempty (EvalsToInTime (machine G).step (start G word random bits (cert ++ rest) s.witness)
      (some (final G word random bits rest s.witness (!(List.finRange s.calls).all ok)))
      ((rowTime G coins calls).eval word.length)) := SATClaimRowTM.run_uniform_row G coins calls word

open RawSATBatch in
theorem rawSATRepeatedTimedBatch {coins slots : Nat} (sim : TimedSimulator coins slots) (k : Nat) :
    ∃ repeated : TimedSimulator ((2 * k) * coins) ((2 * k) * slots),
      repeated.simulator = amplifiedRaw sim k ∧ repeated.queryLength = sim.queryLength := RawSATBatch.exists_amplified_simulator sim k

open RawSATBatch in
theorem rawSATRepeatedTimedError {coins slots : Nat} (sim : TimedSimulator coins slots)
    (truth : List Bool → Bool) (oracle : List Bool → Bool) (budget : Nat) (positive : 0 < budget)
    (error : ∀ word, 3 * eventCount (Transcript coins) (fun tape =>
      sim.simulator.output word tape (fun i => oracle (sim.simulator.query word tape i)) ≠ truth word) ≤
        Fintype.card (Transcript coins)) :
    let k := amplificationCopies budget
    ∃ repeated : TimedSimulator ((2 * k) * coins) ((2 * k) * slots),
      repeated.simulator = amplifiedRaw sim k ∧ repeated.queryLength = sim.queryLength ∧
      ∀ word, eventCount (Transcript ((2 * k) * coins)) (fun tape =>
        repeated.simulator.output word tape (fun i => oracle (repeated.simulator.query word tape i)) ≠ truth word) ≤
      Fintype.card (Transcript ((2 * k) * coins)) / budget := RawSATBatch.exists_amplified_error sim truth oracle budget positive error

open NondeterministicTime in
theorem polynomialWitnessReduction {source target : List Bool → Prop} (red : PolyReduces source target)
    (certified : HasPolynomialWitnesses target) : HasPolynomialWitnesses source := certified.of_reduction red

open NondeterministicTime in
theorem rankWitnessCollapse
    (short : HasPolynomialWitnesses GlobalRankEncoding.Language ∨ HasPolynomialWitnesses ActualRankEncoding.Language ∨
      HasPolynomialWitnesses CircuitSATGeneratorTM.RankLanguage) :
    ∀ language, NEXP₂ language → HasPolynomialWitnesses language := by
  rcases short with global | actual | sat
  · exact NEXP₂Hard.witness_collapse global_rank_complete.2 global
  · exact NEXP₂Hard.witness_collapse actual_rank_complete.2 actual
  · exact NEXP₂Hard.witness_collapse circuit_sat_rank_complete.2 sat

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks SATClaimScanTM in
theorem adaptiveSATAllClaims (G : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (tapes : AdaptiveSATBlocks.Tapes s) (trace : Transcript s.slots) (table : Transcript (s.slots * s.witness)),
    let ok := fun i => !(trace i) ||
      verify s (uniformQuery G coins calls word) tapes i (history trace i) (readTable table i)
    Nonempty (EvalsToInTime (machine G).step
      (start G word (AdaptiveSATShiftTM.packed s tapes) (List.ofFn trace) (List.ofFn table)
        s.copies s.coins s.calls s.witness)
      (some (final G word s.coins s.calls s.witness (!(List.finRange s.slots).all ok)))
      ((scanTime G coins calls).eval word.length)) := SATClaimScanTM.run_scan G coins calls word

open Turing StateTransition AdaptiveSATBlocks SATRefuteLocateTM in
theorem adaptiveSATRefutationIndex (s : Layout) (tapes : AdaptiveSATBlocks.Tapes s) (trace : Transcript s.slots)
    (i : Fin s.slots) :
    let pair := finProdFinEquiv.symm i
    ∃ coins answers left, Nonempty (EvalsToInTime machine.step
      (start (AdaptiveSATShiftTM.packed s tapes) (List.ofFn trace) s.coins s.calls i.val)
      (some (final coins answers (tapeWord (tapes pair.1)) (List.ofFn (repeatedHistory i (history trace i))) left (trace i)))
      (timeBound s.copies s.coins s.calls)) := SATRefuteLocateTM.run_index s tapes trace i

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks SATRefuteTM in
theorem adaptiveSATRefutation (G : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (tapes : AdaptiveSATBlocks.Tapes s) (trace mask : Transcript s.slots) (candidate : Transcript s.witness),
    let result := match selected mask with
      | none => false
      | some i => !(trace i) && verify s (uniformQuery G coins calls word) tapes i (history trace i) candidate
    ∃ c : Cfg G, Nonempty (EvalsToInTime (machine G).step
        (start G word (AdaptiveSATShiftTM.packed s tapes) (List.ofFn trace) (List.ofFn mask)
          (List.ofFn candidate) s.coins s.calls)
        (some c) ((refuteTime G coins calls).eval word.length)) ∧
      c.l = none ∧ c.stk (answerTape G) = [result] := SATRefuteTM.run_refutation G coins calls word

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks SATReportTM in
theorem adaptiveSATMajorityMachine (G R : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (out : Output s),
    (∀ tape a, R.generate (frame (frame word (tapeWord tape)) (List.ofFn a)) = [out tape a]) →
    ∀ (tapes : AdaptiveSATBlocks.Tapes s) (trace : Transcript s.slots),
    ∃ c : Cfg R, Nonempty (EvalsToInTime (machine R).step
      (start R word (AdaptiveSATShiftTM.packed s tapes) (List.ofFn trace) s.coins s.calls s.copies)
      (some c) ((reportTime R coins calls).eval word.length)) ∧
      c.l = none ∧ c.stk (answerTape R) = [report s out tapes trace] := SATReportTM.run_report G R coins calls word

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks AdaptiveSATMatrixTM in
theorem adaptiveSATSelectedMatrix (G R : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (out : Output s),
    (∀ tape a, R.generate (frame (frame word (tapeWord tape)) (List.ofFn a)) = [out tape a]) →
    ∀ (first : Transcript s.firstSize) (second : Transcript s.secondSize) (third : Transcript s.thirdSize),
    ∃ c : Cfg G R, Nonempty (EvalsToInTime (machine G R).step (selectedStart G R s word first second third)
      (some c) ((matrixTime G R coins calls).eval word.length)) ∧ c.l = none ∧
      c.stk (answerTape G R) = [check s (uniformQuery G coins calls word) out first second third] := AdaptiveSATMatrixTM.run_selected_matrix G R coins calls word

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks SATMatrixCopyTM in
theorem adaptiveSATSingleInputMatrix (G R : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (out : Output s),
    (∀ tape a, R.generate (frame (frame word (tapeWord tape)) (List.ofFn a)) = [out tape a]) →
    ∀ (first : Transcript s.firstSize) (second : Transcript s.secondSize) (third : Transcript s.thirdSize),
    let (random, rest) := readPair (m := s.tapeSize) (n := s.shifts * s.slots + s.shifts * (s.slots * s.witness)) second
    let (traces, witnesses) := readPair (m := s.shifts * s.slots) (n := s.shifts * (s.slots * s.witness)) rest
    let (choice, tail) := readPair (m := s.shifts) (n := s.slots + s.witness) third
    let (mask, candidate) := readPair (m := s.slots) (n := s.witness) tail
    let j := (selected choice).getD ⟨0, Nat.zero_lt_succ _⟩
    ∃ c : Cfg G R, Nonempty (EvalsToInTime (machine G R).step
      (start G R s word (AdaptiveSATShiftTM.packed s (readTapes s random * readShifts s first j))
        (List.ofFn (readTable traces j)) (List.ofFn (readTable witnesses j)) (List.ofFn mask) (List.ofFn candidate))
      (some c) ((timeBound G R coins calls).eval word.length)) ∧ c.l = none ∧
      c.stk (answerTape G R) = [check s (uniformQuery G coins calls word) out first second third] := SATMatrixCopyTM.run_matrix G R coins calls word

open Turing StateTransition AdaptiveSATBlocks SATSelectBundleTM in
theorem adaptiveSATSelectTables (s : Layout) (choice : Transcript s.shifts) (first : Transcript s.firstSize)
    (random : Transcript s.tapeSize) (traces : Transcript (s.shifts * s.slots))
    (witnesses : Transcript (s.shifts * (s.slots * s.witness))) :
    let j := (selected choice).getD ⟨0, Nat.zero_lt_succ _⟩
    let t : Tables := ⟨List.ofFn first,List.ofFn traces,List.ofFn witnesses,s.tapeSize,s.slots,s.slots * s.witness⟩
    ∃ c, Nonempty (EvalsToInTime machine.step (start (List.ofFn choice) (List.ofFn random) t)
      (some c) (timeBound s)) ∧ c.l = none ∧
      c.stk (.inr (some .output)) = AdaptiveSATShiftTM.packed s (readTapes s random * readShifts s first j) ∧
      c.stk (.inl (.trace,.output)) = List.ofFn (readTable traces j) ∧
      c.stk (.inl (.yes,.output)) = List.ofFn (readTable witnesses j) := SATSelectBundleTM.run_bundle s choice first random traces witnesses

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks SATTableMatrixTM in
theorem adaptiveSATTableMatrix (G R : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (out : Output s),
    (∀ tape a, R.generate (frame (frame word (tapeWord tape)) (List.ofFn a)) = [out tape a]) →
    ∀ (first : Transcript s.firstSize) (second : Transcript s.secondSize) (third : Transcript s.thirdSize),
    let (random, rest) := readPair (m := s.tapeSize) (n := s.shifts * s.slots + s.shifts * (s.slots * s.witness)) second
    let (traces, witnesses) := readPair (m := s.shifts * s.slots) (n := s.shifts * (s.slots * s.witness)) rest
    let (choice, tail) := readPair (m := s.shifts) (n := s.slots + s.witness) third
    let (mask, candidate) := readPair (m := s.slots) (n := s.witness) tail
    ∃ c : Cfg G R, Nonempty (EvalsToInTime (machine G R).step
      (start G R s word (List.ofFn first) (List.ofFn random) (List.ofFn traces) (List.ofFn witnesses)
        (List.ofFn choice) (List.ofFn mask) (List.ofFn candidate))
      (some c) ((timeBound G R coins calls).eval word.length)) ∧ c.l = none ∧
      c.stk (answerTape G R) = [check s (uniformQuery G coins calls word) out first second third] := SATTableMatrixTM.run_matrix G R coins calls word

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks SATBlockMatrixTM in
theorem adaptiveSATRawBlockMatrix (G R : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (out : Output s),
    (∀ tape a, R.generate (frame (frame word (tapeWord tape)) (List.ofFn a)) = [out tape a]) →
    ∀ (first : Transcript s.firstSize) (second : Transcript s.secondSize) (third : Transcript s.thirdSize),
    ∃ c : Cfg G R, Nonempty (EvalsToInTime (machine G R).step
      (start G R s word (List.ofFn first) (List.ofFn second) (List.ofFn third))
      (some c) ((timeBound G R coins calls).eval word.length)) ∧ c.l = none ∧
      c.stk (answerTape G R) = [check s (uniformQuery G coins calls word) out first second third] := SATBlockMatrixTM.run_matrix G R coins calls word

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks BatchAdvice SATBlockMatrixTM in
theorem adaptiveSATRawBlockValue (G R : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (out : Output s),
    (∀ tape a, R.generate (frame (frame word (tapeWord tape)) (List.ofFn a)) = [out tape a]) →
    ∀ (first : Transcript s.firstSize) (second : Transcript s.secondSize) (third : Transcript s.thirdSize) (bit : Bool),
    returns G R coins calls word (List.ofFn first) (List.ofFn second) (List.ofFn third) bit ↔
      check s (uniformQuery G coins calls word) out first second third = bit := SATBlockMatrixTM.returns_iff G R coins calls word

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks BatchAdvice SATBlockMatrixTM in
theorem adaptiveSATDualMachines (R : Generator) :
    ∃ N : Generator, (∀ input b, R.generate input = [b] → N.generate input = [!b]) ∧
    ∀ (G : Generator) (coins calls : Polynomial Nat) (word : List Bool),
    let s := uniformLayout G coins calls word.length
    let query := uniformQuery G coins calls word
    ∀ (out : Output s) (answer : Bool),
      (∀ tape a, R.generate (frame (frame word (tapeWord tape)) (List.ofFn a)) = [out tape a]) →
      3 * eventCount (Tape s.coins) (fun tape =>
        out tape (run (fun i past => CircuitSATGeneratorTM.SAT (query tape i past))) ≠ answer) ≤
        Fintype.card (Tape s.coins) →
      ((∃ first : Transcript s.firstSize, ∀ second : Transcript s.secondSize, ∃ third : Transcript s.thirdSize,
        returns G R coins calls word (List.ofFn first) (List.ofFn second) (List.ofFn third) true) ↔ answer = true) ∧
      ((∀ first : Transcript s.firstSize, ∃ second : Transcript s.secondSize, ∀ third : Transcript s.thirdSize,
        returns G N coins calls word (List.ofFn first) (List.ofFn second) (List.ofFn third) false) ↔ answer = true) := SATBlockMatrixTM.dual_machines R

open Turing StateTransition UnaryScheduleTM in
theorem unaryPolynomialSchedule {n : Nat} (P : Fin n → Polynomial Nat) (word : List Bool) :
    Nonempty (EvalsToInTime (machine P).step (initList (machine P) word) (some (final P word))
      ((timeBound P).eval word.length)) := UnaryScheduleTM.run_schedule P word

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks SATUniformMatrixTM in
theorem adaptiveSATUniformValue (G R : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (out : Output s),
    (∀ tape a, R.generate (frame (frame word (tapeWord tape)) (List.ofFn a)) = [out tape a]) →
    ∀ (first : Transcript s.firstSize) (second : Transcript s.secondSize) (third : Transcript s.thirdSize) (bit : Bool),
    returns G R coins calls word (List.ofFn first) (List.ofFn second) (List.ofFn third) bit ↔
      check s (uniformQuery G coins calls word) out first second third = bit := SATUniformMatrixTM.returns_iff G R coins calls word

open Turing StateTransition BatchAdvice SATQueryCertificate AdaptiveSATBlocks SATUniformMatrixTM in
theorem adaptiveSATUniformDual (R : Generator) :
    ∃ N : Generator, (∀ input b, R.generate input = [b] → N.generate input = [!b]) ∧
    ∀ (G : Generator) (coins calls : Polynomial Nat) (word : List Bool),
    let s := uniformLayout G coins calls word.length
    let query := uniformQuery G coins calls word
    ∀ (out : Output s) (answer : Bool),
      (∀ tape a, R.generate (frame (frame word (tapeWord tape)) (List.ofFn a)) = [out tape a]) →
      3 * eventCount (Tape s.coins) (fun tape =>
        out tape (run (fun i past => CircuitSATGeneratorTM.SAT (query tape i past))) ≠ answer) ≤
        Fintype.card (Tape s.coins) →
      ((∃ first : Transcript s.firstSize, ∀ second : Transcript s.secondSize, ∃ third : Transcript s.thirdSize,
        returns G R coins calls word (List.ofFn first) (List.ofFn second) (List.ofFn third) true) ↔ answer = true) ∧
      ((∀ first : Transcript s.firstSize, ∃ second : Transcript s.secondSize, ∀ third : Transcript s.thirdSize,
        returns G N coins calls word (List.ofFn first) (List.ofFn second) (List.ofFn third) false) ↔ answer = true) := SATUniformMatrixTM.dual_machines R

open ThreeBlockTime in
theorem adaptiveSATThreeBlockContainment (L : List Bool → Bool) (h : GeneratedAdaptiveSAT L) :
    Defines true L ∧ Defines false L := ThreeBlockTime.generated_containment L h

open Turing StateTransition BitOracleTime BitOracleReplay in
theorem adaptiveOraclePaddedReplay (M : Machine) (language : List Bool → Prop) (input : List Bool)
    (n : Nat) (c : M.base.Cfg)
    (ran : Nonempty (EvalsToInTime (M.step (characteristic language)) (initial M input) (some c) n))
    (halt : c.l = none) :
    replay M input (List.ofFn (run (system M language input n))) = c := BitOracleReplay.replay_run M language input n c ran halt

open Turing StateTransition BitOracleTime BitOracleReplayTM in
theorem adaptiveOracleReplayMachine (M : Machine) (mode : Bool) (bits : List Bool) :
    ∃ d : Cfg M, Nonempty (EvalsToInTime (machine M mode).step (initList (machine M mode) bits)
      (some d) ((clock M mode).eval bits.length)) ∧ d.l = none ∧ d.stk (.inr .output) = value M mode bits := BitOracleReplayTM.total M mode bits

open BitOracleReplay in
theorem rawSATBatchInAdaptive (language : List Bool → Prop) (h : RawSATBatch.BPPWithSATBatch language) :
    BPPWithSAT language := BitOracleReplay.batch_inclusion language h

open BitOracleReplay ThreeBlockTime in
theorem adaptiveOracleCompilation (language : List Bool → Prop) (h : BPPWithSAT language) :
    GeneratedAdaptiveSAT (BitOracleTime.characteristic language) := BitOracleReplay.compile_adaptive language h

open BitOracleReplay ThreeBlockTime BitOracleTime in
theorem adaptiveOracleThreeBlockContainment (language : List Bool → Prop) (h : BPPWithSAT language) :
    Defines true (characteristic language) ∧ Defines false (characteristic language) := BitOracleReplay.adaptive_containment language h

open ThreeBlockTime BitOracleTime in
theorem batchOracleThreeBlockContainment (language : List Bool → Prop) (h : RawSATBatch.BPPWithSATBatch language) :
    Defines true (characteristic language) ∧ Defines false (characteristic language) := BitOracleReplay.batch_containment language h

open BitOracleTime BitOracleRepeat RawSATBatch in
theorem adaptiveRepeatClock (M : Machine) (p r : Polynomial Nat) (O : List Bool → Bool)
    (time : Polynomial Nat) (word : List Bool) (out : Transcript (p.eval word.length) → Bool)
    (h : ∀ tape, DecidesOn M O (beforeInput word tape) (time.eval word.length) (out tape))
    (tape : Transcript (r.eval word.length * p.eval word.length)) :
    DecidesOn (machine M p r) O (beforeInput word tape) ((clock M p r time).eval word.length)
      (majorityVote out (splitTapes tape)) := BitOracleRepeat.run_tape M p r O time word out h tape

open BitOracleReplay BitOracleRepeat in
theorem adaptiveSATAmplify (language : List Bool → Prop) (h : BPPWithSAT language)
    (budget : Polynomial Nat) (positive : ∀ n, 0 < budget.eval n) :
    AtError language budget := BitOracleRepeat.amplify language h budget positive

open BitOracleReplay BitOracleRepeat in
theorem adaptiveSATArbitraryError (language : List Bool → Prop) :
    BPPWithSAT language ↔ ∀ budget : Polynomial Nat, (∀ n, 0 < budget.eval n) → AtError language budget := BitOracleRepeat.arbitrary_error_iff language

open BitOracleRepeat in
theorem adaptiveSATThreeVotes {w : Nat} (out : Transcript w → Bool) (truth : Bool)
    (h : 8 * eventCount (Transcript w) (fun t => out t ≠ truth) ≤ 3 * Fintype.card (Transcript w)) :
    3 * eventCount (Fin 3 → Transcript w) (fun ts => majorityVote out ts ≠ truth) ≤
      Fintype.card (Fin 3 → Transcript w) := BitOracleRepeat.three_votes out truth h

open BitOracleTime BitOracleRepeat BitOracleReplay RawSATBatch in
theorem adaptiveSATRestoreThird (language : List Bool → Prop)
    (h : ∃ (M : Machine) (p time : Polynomial Nat), ∀ word : List Bool,
      ∃ out : Transcript (p.eval word.length) → Bool,
        (∀ tape, DecidesOn M answerBit (beforeInput word tape) (time.eval word.length) (out tape)) ∧
        8 * eventCount (Transcript (p.eval word.length)) (fun t => out t ≠ characteristic language word) ≤
          3 * Fintype.card (Transcript (p.eval word.length))) : BPPWithSAT language := BitOracleRepeat.restore_third language h

open Turing RandomQuery SATQueryCertificate RawSATBatch in
theorem randomQueryClock (G : Generator) (p q : Polynomial Nat)
    (word : List Bool) (tape : Transcript (p.eval word.length))
    (coins rest : List Bool) (used : coins.length = q.eval (G.generate (beforeInput word tape)).length) :
    let data := beforeInput word tape
    let bits := data ++ (coins ++ rest)
    Nonempty (TM2OutputsInTime (clean G p q) bits
      (some (frame (G.generate data) coins)) ((clock G p q).eval bits.length)) := RandomQuery.clean_frame G p q word tape coins rest used

theorem randomQueryJointBound {A B : Type} [Fintype A] [Fintype B]
    (target : A → Bool) (out : A → B → Bool) (truth : Bool)
    (outer : 3 * eventCount A (fun a => target a ≠ truth) ≤ Fintype.card A)
    (inner : ∀ a, 24 * eventCount B (fun b => out a b ≠ target a) ≤ Fintype.card B) :
    8 * eventCount (A × B) (fun t => out t.1 t.2 ≠ truth) ≤ 3 * Fintype.card (A × B) := RandomQuery.joint_error target out truth outer inner

open RandomQuery BitOracleReplay in
theorem randomQueryClosed (source target : List Bool → Prop) (reduction : RandomReduction source target)
    (algorithm : BPPWithSAT target) : BPPWithSAT source := RandomQuery.closed source target reduction algorithm

open RandomQuery BitOracleReplay BitOracleTime in
theorem randomQueryThreeBlock (source target : List Bool → Prop) (reduction : RandomReduction source target)
    (algorithm : BPPWithSAT target) :
    ThreeBlockTime.Defines true (characteristic source) ∧ ThreeBlockTime.Defines false (characteristic source) := RandomQuery.three_block source target reduction algorithm

open BitOracleTime BitOracleRepeat RawSATBatch in
theorem adaptiveRepeatTranscript (M : Machine) (p r : Polynomial Nat) (O : List Bool → Bool)
    (time : Polynomial Nat) (word : List Bool) (out : Transcript (p.eval word.length) → Bool)
    (qs : Transcript (p.eval word.length) → List (List Bool))
    (h : ∀ tape, Reports M O (beforeInput word tape) (time.eval word.length) (qs tape) (out tape))
    (tape : Transcript (r.eval word.length * p.eval word.length)) :
    Reports (machine M p r) O (beforeInput word tape) ((clock M p r time).eval word.length)
      ((List.finRange (r.eval word.length)).flatMap fun i => qs (splitTapes tape i))
      (majorityVote out (splitTapes tape)) := BitOracleRepeat.run_tape_trace M p r O time word out qs h tape

open Polynomial BitOracleTime BitOracleRepeat RawSATBatch in
theorem uniformBatchAmplification (A : PolynomialSATBatchDecision) (L : List Bool → Prop)
    (h : ∀ word : List Bool, 3 * eventCount (Transcript (A.coins.eval word.length))
      (fun tape => A.output answerBit word tape ≠ characteristic L word) ≤ Fintype.card (Transcript (A.coins.eval word.length)))
    (budget : Polynomial Nat) (positive : ∀ n, 0 < budget.eval n) :
    let r := C 2 * (C 8 * budget)
    ∃ B : PolynomialSATBatchDecision,
      B.machine = machine A.machine A.coins r ∧ B.coins = r * A.coins ∧ B.time = clock A.machine A.coins r A.time ∧
      ∀ word : List Bool, budget.eval word.length * eventCount (Transcript (B.coins.eval word.length))
        (fun tape => B.output answerBit word tape ≠ characteristic L word) ≤
          Fintype.card (Transcript (B.coins.eval word.length)) := BitOracleRepeat.batch_amplify A L h budget positive

open BitOracleTime RawSATBatch in
theorem uniformBatchThreeVotes (A : PolynomialSATBatchDecision) (L : List Bool → Prop)
    (h : ∀ word : List Bool, 8 * eventCount (Transcript (A.coins.eval word.length))
      (fun tape => A.output answerBit word tape ≠ characteristic L word) ≤
        3 * Fintype.card (Transcript (A.coins.eval word.length))) : BPPWithSATBatch L := BitOracleRepeat.batch_restore A L h

open BitOracleTime BitOracleFinite in
theorem shortInputTable (M : Machine) (L : List Bool → Prop) (cut : Nat)
    (K : List Bool → Prop) (same : ∀ s : List Bool, s.length < cut → (L s ↔ K s)) :
    inspect M L cut 0 = inspect M K cut 0 := BitOracleFinite.finite_table M L cut K same

open BitOracleFinite BitOracleReplay in
theorem eventualAdaptiveSAT (L : List Bool → Prop) :
    EventuallyBPPWithSAT L ↔ BPPWithSAT L := BitOracleFinite.adaptive_iff L

open BitOracleFinite RawSATBatch in
theorem eventualBatchSAT (L : List Bool → Prop) :
    EventuallyBatch L ↔ BPPWithSATBatch L := BitOracleFinite.batch_iff L

open RawSATBatch RandomQuery in
theorem randomQueryBatchClosed (source target : List Bool → Prop) (reduction : RandomReduction source target)
    (algorithm : BPPWithSATBatch target) : BPPWithSATBatch source := RandomQuery.batch_closed source target reduction algorithm

open RawSATBatch RandomQuery in
theorem randomQueryEventualBatch (source target : List Bool → Prop) (reduction : RandomReduction source target)
    (algorithm : BitOracleFinite.EventuallyBatch target) : BPPWithSATBatch source := RandomQuery.eventual_batch source target reduction algorithm

open BitOracleTime BitOracleFinite BitOracleReplay in
theorem randomQueryEventualAdaptive (L target : List Bool → Prop) (reduction : RandomQuery.RandomReduction L target)
    (algorithm : EventuallyBPPWithSAT target) :
    BPPWithSAT L ∧ ThreeBlockTime.Defines true (characteristic L) ∧ ThreeBlockTime.Defines false (characteristic L) := BitOracleFinite.random_reduction L target reduction algorithm

theorem countTranscriptDecode (n count : Nat) (fits : count < 2^n) :
    BitOracleCount.decode (List.ofFn (binaryTranscript n count)) = count := BitOracleCount.decode_count n count fits

open BitOracleTime BitOracleCount in
theorem exactCountParity (word : List Bool) :
    (TodaCountLift.exactCount word % 2 == 1) = characteristic parityLanguage word := BitOracleCount.count_to_parity word

open Turing StateTransition BitOracleTime BitOracleReplay BitOracleRepeat BitOracleCount RawSATBatch in
theorem countLowBitClock (M : Machine) (O : List Bool → Bool) (coins time : Polynomial Nat) (word : List Bool)
    (tape : Transcript (coins.eval word.length)) (s : List Bool)
    (h : ∃ c : M.base.Cfg, Nonempty (EvalsToInTime (M.step O) (initial M (beforeInput word tape))
      (some c) (time.eval word.length)) ∧ c.l = none ∧ (c.stk M.base.k₁).map M.outputAlphabet = s) :
    DecidesOn (lowBit M) O (beforeInput word tape) ((lowTime M coins time).eval word.length)
      (BitOracleCount.decode s % 2 == 1) := BitOracleCount.low_run M O coins time word tape s h

open BitOracleFinite BitOracleCount in
theorem eventualCountParity (h : EventuallyCount) : EventuallyBPPWithSAT parityLanguage := BitOracleCount.eventual_parity h

open BitOracleTime BitOracleFinite BitOracleCount BitOracleReplay in
theorem parityReductionContainment (L : List Bool → Prop) (reduction : RandomQuery.RandomReduction L parityLanguage)
    (h : EventuallyCount ∨ EventuallyBPPWithSAT parityLanguage) :
    BPPWithSAT L ∧ ThreeBlockTime.Defines true (characteristic L) ∧ ThreeBlockTime.Defines false (characteristic L) := BitOracleCount.parity_reduction L reduction h

open TodaExistential TodaExistential.Network in
theorem todaVoteNetwork {α : Type} {r : Nat} (wire : Wires α (2 * r)) (x : α → Bool) :
    (votes wire).Computes x (majority (x ∘ wire)) := votes_computes wire x

open TodaExistential.Network ParityIsolation in
theorem todaHashNetwork {α : Type} {n : Nat} (m : Fin (n + 3)) (tape : Tape n m.val)
    (wire : Wires α n) (x : α → Bool) :
    (hashTest m tape wire).Computes x (decide (hashValue tape (assignmentVector (x ∘ wire)) = 0)) := hash_computes m tape wire x

open TodaExistential TodaExistential.Quantifiers in
theorem todaMatrixNetwork (qs : Quantifiers) (p : UnboundedFormula (Inputs qs)) (s : Seed qs)
    (x : Transcript (witnessWidth qs)) :
    (matrixNetwork qs p s).Computes x (compile qs (matrix qs p) s x) := matrix_network_correct qs p s x

open TodaExistential TodaExistential.Quantifiers in
theorem todaPrefixCircuitCount (qs : Quantifiers) (p : UnboundedFormula (Inputs qs)) (s : Seed qs) :
    eventCount (Transcript (witnessWidth qs + (auxOrder qs).width))
      (fun v => (prefixCircuit qs p s).eval v = true) =
      eventCount (Transcript (witnessWidth qs)) (fun v => compile qs (matrix qs p) s v = true) := prefix_circuit_count qs p s

open TodaExistential TodaExistential.Quantifiers in
theorem todaPrefixQueryExact (qs : Quantifiers) (p : UnboundedFormula (Inputs qs))
    (coins : Transcript (coinOrder qs).width) :
    BinaryResidue.wordCircuitParity (prefixQuery qs p coins) =
      StaticParity.parity (compile qs (matrix qs p) (readSeed qs coins)) := prefix_query_exact qs p coins

open TodaExistential TodaExistential.Quantifiers in
theorem todaPrefixQueryError (qs : Quantifiers) (p : UnboundedFormula (Inputs qs)) :
    3 * eventCount (Transcript (coinOrder qs).width)
      (fun coins => BinaryResidue.wordCircuitParity (prefixQuery qs p coins) ≠ trueFor qs (matrix qs p)) ≤
        Fintype.card (Transcript (coinOrder qs).width) := prefix_query_error qs p

open TodaExistential TodaExistential.Quantifiers in
theorem todaPrefixQueryResources (d : Nat) :
    ∃ coins arity length : Polynomial Nat, ∀ (qs : Quantifiers) (p : UnboundedFormula (Inputs qs)) (N : Nat),
      depth qs = d → maxWidth qs ≤ N → p.size ≤ N →
        (coinOrder qs).width ≤ coins.eval N ∧
        witnessWidth qs + (auxOrder qs).width ≤ arity.eval N ∧
        ∀ t, (prefixQuery qs p t).length ≤ length.eval N := prefix_query_resources d

open TodaExistential TodaExistential.Quantifiers in
theorem todaWordRoundtrip (I : Word.Instance) : Word.parse (depth I.qs) (Word.encode I) = some I := Word.parse_encode I

open TodaExistential TodaExistential.Quantifiers in
theorem todaWordCanonical {d : Nat} {word : List Bool} {I : Word.Instance} (h : Word.parse d word = some I) :
    depth I.qs = d ∧ word = Word.encode I := Word.parse_exact h

open TodaExistential in
theorem todaWordTape (N d : Nat) : Word.tapeSize N d = (Word.coinPolynomial d).eval N := Word.tape_polynomial N d

open TodaExistential in
theorem todaWordQueryValid {cap : Nat} (d : Nat) (word : List Bool) (coins : Transcript cap) :
    ∃ C, BinaryResidue.readParityCircuit (Word.reduce d word coins) = some C := Word.reduce_valid d word coins

open TodaExistential in
theorem todaMalformedWord {d cap : Nat} {word : List Bool} (h : Word.parse d word = none) (coins : Transcript cap) :
    BinaryResidue.wordCircuitParity (Word.reduce d word coins) = false := Word.malformed_reject h coins

open TodaExistential in
theorem todaWordLength (d : Nat) : ∃ bound : Polynomial Nat, ∀ (word : List Bool) (cap : Nat)
    (coins : Transcript cap), (Word.reduce d word coins).length ≤ bound.eval word.length := Word.reduce_length d

open TodaExistential in
theorem todaWordError {cap : Nat} (d : Nat) (word : List Bool) (h : Word.tapeSize word.length d ≤ cap) :
    3 * eventCount (Transcript cap)
      (fun coins => BinaryResidue.wordCircuitParity (Word.reduce d word coins) ≠ Word.truth d word) ≤
        Fintype.card (Transcript cap) := Word.reduce_error d word h

open TodaExistential TodaExistential.Quantifiers in
theorem todaCircuitWordTruth (qs : Quantifiers) (C : BooleanCircuit (Word.order qs).width) :
    Word.truth (depth qs + 1) (Word.encode (Word.fromCircuit qs C)) =
      trueFor qs (fun a => C.eval (Word.flat qs a)) := Word.circuit_truth qs C

open TodaExistential in
theorem todaCircuitWordLength (qs : Quantifiers) (C : BooleanCircuit (Word.order qs).width) :
    (Word.encode (Word.fromCircuit qs C)).length ≤ (Word.header qs).length + C.gateCount + 2 +
      (5 + ((Word.order qs).width + C.gateCount)) * (3 + 7 * C.gateCount + 2 * C.formulaNodes) := Word.circuit_length qs C

open TodaExistential.Timed in
theorem todaClockOutput (V : Verifier) {n : Nat} (fixed : List Bool) (x : Transcript n) (ticks : Nat)
    (answer : Bool) (h : V.Runs ticks fixed x answer) : (V.circuit fixed n ticks).eval x = answer := V.circuit_eval fixed x ticks answer h

open TodaExistential.Timed in
theorem todaClockSize (V : Verifier) (fixed : List Bool) (n ticks : Nat) :
    (V.circuit fixed n ticks).gateCount =
      (ticks + 1) * (V.cellBase + V.capacity fixed n ticks * V.cellFactor) ∧
    (V.circuit fixed n ticks).formulaNodes ≤ (V.circuit fixed n ticks).gateCount * V.gateMax := ⟨V.circuit_gates fixed n ticks, V.circuit_nodes fixed n ticks⟩

open TodaExistential TodaExistential.Timed in
theorem todaHierarchyWord (D : Description) {L : List Bool → Prop} (h : D.Defines L) (w : List Bool) :
    Word.truth D.depthBound (D.word w) = BitOracleTime.characteristic L w ∧
      (D.word w).length ≤ D.lengthBound.eval w.length := ⟨D.word_correct h w, D.word_length w⟩

open TodaExistential.Timed BinaryResidue in
theorem todaHierarchyQuery (L : List Bool → Prop) (h : InPH L) :
    ∃ (D : Description) (length : Polynomial Nat), D.Defines L ∧ ∀ w : List Bool,
      (∀ t : Transcript (D.coins.eval w.length), (D.query w t).length ≤ length.eval w.length ∧
        ∃ C, readParityCircuit (D.query w t) = some C) ∧
      3 * eventCount (Transcript (D.coins.eval w.length))
        (fun t => wordCircuitParity (D.query w t) ≠ BitOracleTime.characteristic L w) ≤
          Fintype.card (Transcript (D.coins.eval w.length)) := hierarchy_query L h

open TodaExistential.Timed in
theorem todaWitnessFormulaCount (P : WitnessProblem) (ht : P.Total) (w : List Bool) :
    eventCount (Transcript (P.formula w).width) (fun x => (P.formula w).formula.eval x = true) = P.count w := P.formula_count ht w

open TodaExistential.Timed in
theorem todaWitnessSAT (P : WitnessProblem) (ht : P.Total) (w : List Bool) :
    CircuitSATGeneratorTM.SAT (P.satWord w) ↔ P.language w := P.sat_exact ht w

open TodaExistential.Timed in
theorem todaWitnessLengths (P : WitnessProblem) (w : List Bool) :
    (P.satWord w).length ≤ P.lengthBound.eval w.length ∧
    (P.countWord w).length ≤ P.lengthBound.eval w.length := P.words_length w

open TodaExistential.Timed in
theorem todaNPInHierarchy (L : List Bool → Prop) (h : InNP L) : InPH L := np_in_ph L h

open TodaExistential.Timed BitOracleTime BitOracleCount in
theorem todaSharpPCount (f : List Bool → Nat) (h : InSharpP f) :
    ∃ P : WitnessProblem, P.Total ∧ ∀ w : List Bool,
      (P.countWord w).length ≤ P.lengthBound.eval w.length ∧
      TodaCountLift.exactCount (P.countWord w) = f w ∧
      characteristic parityLanguage (P.countWord w) = (f w % 2 == 1) := sharp_parsimonious f h

open Turing SATQueryCertificate IndexedGenerator in
theorem indexedGeneratorClock (G : Generator) (p : Polynomial Nat) (w : List Bool) :
    Nonempty (TM2OutputsInTime (clean G p) w (some (chunks G w (p.eval w.length)))
      ((clock G p).eval w.length)) := clean_run G p w

open SATQueryCertificate IndexedGenerator in
theorem indexedGeneratorOutputs (G : Generator) (p : Polynomial Nat) : Emits G p := emits G p

open Turing BitStream in
theorem finiteStreamClock (T : Table) (rev : Bool) (w : List Bool) :
    Nonempty (TM2OutputsInTime (T.machine rev) w (some (T.apply rev w)) (Table.clock.eval w.length)) := T.run rev w

open BitEmit in
theorem generatorGather (gs : List SATQueryCertificate.Generator) :
    Computes (fun w => gs.flatMap fun g => g.generate w) := gather gs

open BitEmit in
theorem generatorAppend {f g : FunctionOnBits} (hf : Computes f) (hg : Computes g) :
    Computes (fun w => f w ++ g w) := BitEmit.append hf hg

open BitEmit in
theorem generatorPolynomialHeader (p : Polynomial Nat) :
    Computes (fun w => ThresholdEncoding.unary (p.eval w.length)) := unary_polynomial p

open BitEmit in
theorem generatorBranch {test : List Bool → Bool} {yes no : FunctionOnBits}
    (ht : Computes (fun w => [test w])) (hy : Computes yes) (hn : Computes no) :
    Computes (fun w => if test w then yes w else no w) := BitEmit.branch ht hy hn

open BitEmit ThresholdEncoding in
theorem generatorIndexedBlocks (p : Polynomial Nat) {f : FunctionOnBits} (hf : Computes f)
    {q : List Bool → Nat} (count : ∀ w, q w = p.eval w.length) (children : ∀ w, Fin (q w) → List Bool)
    (eq : ∀ w i, f (unary i.val ++ w) = children w i) :
    Computes (fun w => (List.finRange (q w)).flatMap (children w)) := indexed_fin p hf count children eq

open BitEmit ThresholdEncoding in
theorem gateTraceGenerators {n : List Bool → Nat} (C : ∀ w, BooleanCircuit (n w))
    (u q : Polynomial Nat) (width : ∀ w, n w = u.eval w.length)
    (count : ∀ w, (C w).gateCount = q.eval w.length) (gates : GateWriter C)
    (out : Computes (fun w => unary (C w).output.val)) :
    Computes (fun w => satCode (C w)) ∧ Computes (fun w => parityCode (C w)) := trace_words C u q width count gates out

open TodaExistential.Timed in
theorem timedOutputPolynomial (D : Description) :
    ∃ p : Polynomial Nat, ∀ w : List Bool, (D.matrixAt w).output.val = p.eval w.length := D.output_polynomial

open TodaExistential.Timed BitEmit in
theorem timedTraceGenerators (D : Description) (localGates : GateWriter D.matrixAt) :
    Computes (fun w => satCode (D.matrixAt w)) ∧ Computes (fun w => parityCode (D.matrixAt w)) := D.trace_generators localGates

open TodaExistential.Timed BitEmit in
theorem indexedWitnessQueries (P : WitnessProblem) (total : P.Total) (localGates : GateWriter P.predicate) :
    ∃ S C : SATQueryCertificate.Generator, ∀ w : List Bool,
      (CircuitSATGeneratorTM.SAT (S.generate w) ↔ P.language w) ∧
      TodaCountLift.exactCount (C.generate w) = P.count w := P.uniform_queries total localGates

open Turing BitSkip in
theorem bitSkipClock (w : List Bool) :
    Nonempty (TM2OutputsInTime BitSkip.machine w (some (BitSkip.skip w)) (BitSkip.clock.eval w.length)) := BitSkip.run w

open BitEmit in
theorem generatorVariableLoop {A : Type} {s : A → List Bool} {n : A → Nat} (hn : Counts s n)
    {f : A → Nat → List Bool} (hf : Writes (indexedWord s) (fun v => f v.1 v.2)) :
    Writes s (fun a => (List.range (n a)).flatMap (f a)) := Writes.loop hn hf

open BitEmit in
theorem generatorLayerSlot {A : Type} {s : A → List Bool} {i width : A → Nat}
    (hi : Counts s i) (hw : Counts s width) :
    Counts s (fun a => i a / width a) ∧ Counts s (fun a => i a % width a) := ⟨hi.div hw,hi.mod hw⟩

open BoundedTM2 BitEmit Turing in
theorem writerTransition {A K Λ σ : Type} {Γ : K → Type} {n cap base : A → Nat} {s : A → List Bool}
    [DecidableEq K] [Enumeration σ] [DecidableEq σ] [DecidableEq Λ] [Enumeration Λ]
    [∀ k, Enumeration (Γ k)] [∀ k, DecidableEq (Γ k)]
    (hcap : Counts s cap) (pos : ∀ a, 0 < cap a)
    (code : Λ → TM2.Stmt Γ Λ σ) {f : (a : A) → ConfigurationFormula Γ Λ σ (cap a) (Fin (n a))}
    (hf : StateWriter s base f) : StateWriter s base (fun a => compileStep code (f a)) := StateWriter.step hcap pos code hf

open TodaExistential.Timed BitEmit in
theorem timedGateWriter (D : Description) : GateWriter D.matrixAt := D.gate_writer

open TodaExistential.Timed BitEmit in
theorem timedWitnessGenerators (P : WitnessProblem) : Computes P.satWord ∧ Computes P.countWord := P.generators

open TodaExistential.Timed in
theorem timedWitnessReductions (P : WitnessProblem) (total : P.Total) :
    ∃ S C : SATQueryCertificate.Generator, ∀ w : List Bool,
      (CircuitSATGeneratorTM.SAT (S.generate w) ↔ P.language w) ∧
      TodaCountLift.exactCount (C.generate w) = P.count w := P.reductions total

open TodaExistential.Timed in
theorem timedNPToSAT {L : List Bool → Prop} (h : InNP L) :
    ∃ S : SATQueryCertificate.Generator, ∀ w, CircuitSATGeneratorTM.SAT (S.generate w) ↔ L w := sat_reduction h

open TodaExistential.Timed in
theorem timedSharpPToCount {f : List Bool → Nat} (h : InSharpP f) :
    ∃ C : SATQueryCertificate.Generator, ∀ w, TodaCountLift.exactCount (C.generate w) = f w := count_reduction h

open TodaExistential.Timed BitEmit in
theorem timedQuantifierWord (D : Description) : Computes D.word := D.word_writer

open TodaExistential TodaExistential.Timed in
theorem timedPHToQuantifiedFormula {L : List Bool → Prop} (h : InPH L) :
    ∃ (d : Nat) (G : SATQueryCertificate.Generator), ∀ w,
      Word.truth d (G.generate w) = BitOracleTime.characteristic L w := quantified_reduction h

open TodaExistential.Timed BitOracleTime BitQuerySubstitution in
theorem timedNPSATAnswers {L : List Bool → Prop} (h : InNP L) :
    ∃ (B : Machine) (q : Polynomial Nat), Answers B RawSATBatch.answerBit L q := sat_answers h

open TodaExistential.Timed BitOracleTime in
theorem timedNPOracleReplacement {L : List Bool → Prop} (h : InNP L) {M : Machine} {p : Polynomial Nat}
    {f : List Bool → List Bool} (run : ComputesIn M L p f) :
    ∃ (A : Machine) (t : Polynomial Nat), ComputesIn A CircuitSATGeneratorTM.SAT t f := replace_deterministic h run

open TodaExistential.Timed BitOracleTime BitQuerySubstitution in
theorem timedNPOraclePerTape {L : List Bool → Prop} (h : InNP L) (M : Machine) (coins p : Polynomial Nat) :
    ∃ (A : Machine) (t : Polynomial Nat), ∀ (w : List Bool) (u : Transcript (coins.eval w.length))
      (out : List Bool), Returns M (characteristic L) (RawSATBatch.beforeInput w u) out (p.eval w.length) →
      Returns A RawSATBatch.answerBit (RawSATBatch.beforeInput w u) out (t.eval w.length) := replace_random_tapes h M coins p

open TodaExistential.Timed BitQuerySubstitution in
theorem timedBPPNPToSAT {L K : List Bool → Prop} (h : InNP L) (alg : RandomizedWith L K) :
    BitOracleReplay.BPPWithSAT K := replace_randomized h alg

open TodaExistential.Timed BitOracleTime BitQuerySubstitution in
theorem timedBPPNPThreeBlocks {L K : List Bool → Prop} (h : InNP L) (alg : RandomizedWith L K) :
    ThreeBlockTime.Defines true (characteristic K) ∧ ThreeBlockTime.Defines false (characteristic K) := np_three_blocks h alg

open BitEmit in
theorem timedPrefixBits {A : Type} {s w : A → List Bool} {n : A → Nat}
    (hw : Writes s w) (hn : Counts s n) : Writes s (fun a => (w a).take (n a)) := hw.take hn

open BitEmit in
theorem timedLeadingOnes {A : Type} {s w : A → List Bool} (hw : Writes s w) :
    Counts s (fun a => (indexOnes.apply false (w a)).length) := hw.ones

open TodaExistential.Emit ThresholdEncoding in
theorem todaAddressCode {n : Nat} (p : UnboundedFormula (Fin n)) :
    code Fin.val p = encodeFormula p := code_fin p

open TodaExistential.Emit in
theorem todaAddressRename {X Y : Type} (b : Y → Nat) (u : X → Y) (p : UnboundedFormula X) :
    code b (p.renameInputs u) = code (b ∘ u) p := code_rename b u p

open TodaExistential.Emit in
theorem todaRewireSuffix {X : Type} (g : Nat → Nat) (addr : X → Nat)
    (p : UnboundedFormula X) (tail : List Bool) :
    Rewire.run g .tag (code addr p ++ tail) = code (g ∘ addr) p ++ Rewire.run g .tag tail := Rewire.run_code g addr p tail

open TodaExistential.Emit BitEmit in
theorem timedRewire {A : Type} {s w : A → List Bool} {g : A → Nat → Nat}
    (hg : MapIndex s g) (hw : Writes s w) : Writes s (fun a => Rewire.run (g a) .tag (w a)) := Rewire.writer hg hw

open TodaExistential TodaExistential.Emit BitEmit in
theorem timedPackedCoinWidth {A : Type} {s : A → List Bool} {n : A → Nat} (hn : Counts s n) :
    Counts s (fun a => (Numbering.coins (n a)).width) := coin_count hn

open TodaExistential TodaExistential.Emit BitEmit in
theorem timedPrefixWidths {A : Type} {s : A → List Bool} {q : A → Quantifiers} (h : Shape s q) :
    Counts s (fun a => (q a).witnessWidth) ∧ Counts s (fun a => (q a).auxOrder.width) ∧
      Counts s (fun a => (q a).coinOrder.width) := h.resources

open TodaExistential TodaExistential.Emit BitEmit ThresholdEncoding in
theorem timedMatrixRewire {A : Type} {s : A → List Bool} {I : A → Word.Instance} {X : A → Type}
    (addr : (a : A) → X a → Nat) (hm : Writes s (fun a => encodeFormula (I a).body)) :
    Leaf s addr (fun a => (I a).qs) (fun a => (I a).form.renameInputs) := matrix_leaf addr hm

open TodaExistential TodaExistential.Emit TodaExistential.Quantifiers BitEmit ThresholdEncoding in
theorem timedParityPrefix {A : Type} {s : A → List Bool} {I : A → Word.Instance}
    {k : A → Nat} {r : (a : A) → Transcript (k a)}
    (hs : Shape s (fun a => (I a).qs)) (hm : Writes s (fun a => encodeFormula (I a).body))
    (hr : Writes s (fun a => List.ofFn (r a))) (hk : ∀ a, (coinOrder (I a).qs).width ≤ k a) :
    Writes s (fun a => prefixQuery (I a).qs (I a).form (BinaryResidue.padCoinPrefix (hk a) (r a))) := prefix_writer hs hm hr hk

open TodaExistential.Timed in
theorem timedPHQueryGenerator (D : Description) :
    ∃ G : SATQueryCertificate.Generator, ∀ (w : List Bool) (r : Transcript (D.coins.eval w.length)),
      G.generate (RawSATBatch.beforeInput w r) = D.query w r := D.query_writer

open TodaExistential.Timed in
theorem timedPHRandomParity {L : List Bool → Prop} (h : InPH L) :
    RandomQuery.RandomReduction L BitOracleCount.parityLanguage := random_parity h

open TodaExistential.Timed BitOracleTime BitOracleReplay BitOracleFinite BitOracleCount in
theorem timedPHSimulation {L : List Bool → Prop} (hl : InPH L)
    (h : EventuallyCount ∨ EventuallyBPPWithSAT parityLanguage) :
    BPPWithSAT L ∧ ThreeBlockTime.Defines true (characteristic L) ∧
      ThreeBlockTime.Defines false (characteristic L) := ph_simulation hl h

open TodaExistential.Timed Turing StateTransition in
theorem timedFiniteAlphabet (M : FinTM2) (input : M.Γ M.k₀ ≃ Bool) (output : M.Γ M.k₁ ≃ Bool)
    {n ticks : Nat} (fixed : List Bool) (x : Transcript n) (bit : Bool)
    (d : M.Cfg) (run : EvalsToInTime M.step (initList M ((fixed ++ List.ofFn x).map input.symm))
      (some d) ticks) (halt : d.l = none) (out : d.stk M.k₁ = [output.symm bit]) :
    (FiniteControl.restrict M input output).Runs ticks fixed x bit := FiniteControl.simulate M input output fixed x bit d run halt out

open TodaExistential.Timed in
theorem timedPortGenerator (p q : Polynomial Nat) :
    ∃ G : SATQueryCertificate.Generator, ∀ w a b c : List Bool,
      a.length = p.eval w.length → b.length = q.eval w.length →
      G.generate (Ports.raw w a b c) = Ports.pack w a b c := Ports.generator p q

open TodaExistential.Timed in
theorem timedFourPortCompiler (V : ThreeBlockTime.Verifier) (accept : Bool) (p q r clock : Polynomial Nat) :
    ∃ (W : Verifier) (time : Polynomial Nat), ∀ (w a b c : List Bool) (bit : Bool)
      {n : Nat} (x : Transcript n), a.length = p.eval w.length → b.length = q.eval w.length →
      c.length = r.eval w.length → List.ofFn x = a ++ (b ++ c) → V.runs clock w a b c bit →
      W.Runs (time.eval w.length) (fixedInput w) x (bit == accept) := Ports.compile V accept p q r clock

open TodaExistential TodaExistential.Timed in
theorem timedAllAssignments (q : Quantifiers) : Function.Surjective (Word.flat q) := flat_surjective q

open TodaExistential.Timed in
theorem timedThreeBlocksInPH {L : List Bool → Prop} {e : Bool}
    (h : ThreeBlockTime.Defines e (BitOracleTime.characteristic L)) : InPH L := three_in_ph h

open TodaExistential.Timed in
theorem timedAdaptiveSATInPH {L : List Bool → Prop} (h : BitOracleReplay.BPPWithSAT L) :
    InPH L := sat_bpp_in_ph h

open TodaExistential.Timed in
theorem timedSATPortEvaluator (w : List Bool) (x : Transcript w.length) :
    SATPorts.verifier.runs SATPorts.clock w (List.ofFn x) [] []
      ((RawSATBatch.paddedCircuit w.length w).eval x) := SATPorts.evaluate w x

open TodaExistential.Timed in
theorem timedSATInNP : InNP CircuitSATGeneratorTM.SAT := sat_in_np

open TodaExistential.Timed in
theorem timedBPPNPIffSAT {L : List Bool → Prop} :
    InBPPNP L ↔ BitOracleReplay.BPPWithSAT L := bpp_np_iff_sat

open TodaExistential.Timed in
theorem timedBPPNPUpper {L : List Bool → Prop} (h : InBPPNP L) :
    InSigmaThree L ∧ InPiThree L := randomized_upper h

open TodaExistential.Timed in
theorem timedEventualNPIffSAT {L : List Bool → Prop} :
    EventuallyDecideNP L ↔ BitOracleFinite.EventuallyBPPWithSAT L := eventual_np_iff_sat

open TodaExistential.Timed in
theorem timedEventualCountIffSAT :
    EventuallyExactNP TodaCountLift.exactCount ↔ BitOracleCount.EventuallyCount := eventual_exact_iff_sat

open TodaExistential.Timed BitOracleFinite BitOracleCount in
theorem h1SATCollapse (h : EventuallyCount ∨ EventuallyBPPWithSAT parityLanguage) :
    InPH = InBPPNP ∧ InBPPNP = InSigmaThree ∧ InSigmaThree = InPiThree := h1_parity h

open TodaExistential.Timed in
theorem h1ParityCollapse (h : InBPPNP BitOracleCount.parityLanguage) :
    InPH = InBPPNP ∧ InBPPNP = InSigmaThree ∧ InSigmaThree = InPiThree := h1_all_lengths h

open TodaExistential.Timed in
theorem h1EventualCollapse (h : EventuallyExactNP TodaCountLift.exactCount ∨
    EventuallyDecideNP BitOracleCount.parityLanguage) :
    InPH = InBPPNP ∧ InBPPNP = InSigmaThree ∧ InSigmaThree = InPiThree := h1_np h

open BitQuerySubstitution in
theorem timedOneTranslatedCall (G : SATQueryCertificate.Generator) (O : List Bool → Bool) :
    TracedAnswers (GeneratedBitQuery.machine G) O G.generate (GeneratedBitQuery.time G) := GeneratedBitQuery.traced G O

open BitOracleTime BitQuerySubstitution in
theorem timedBatchTraceSubstitution {M B : Machine} {O : List Bool → Bool} {T : List Bool → List Bool}
    {q : Polynomial Nat} (ans : TracedAnswers B O T q) {raw out : List Bool} {n : Nat}
    {inputSize p : Polynomial Nat} (size : raw.length = inputSize.eval n) {qs : List (List Bool)}
    (orig : TracedReturns M (O ∘ T) raw out (p.eval n) qs) :
    TracedReturns (substitute M B) O raw out
      ((p * (BitOracleReplace.stepClock q).comp
        (inputSize + p * Polynomial.C (BitOracleReplace.pushBound M)) + Polynomial.C 1).eval n)
      (qs.map T) := replay_trace ans size orig

open TodaExistential.Timed BitOracleTime BitQuerySubstitution RawSATBatch in
theorem timedBatchCompiler (A : PolynomialSATBatchDecision) (G : SATQueryCertificate.Generator) :
    ∃ (B : Machine) (time : Polynomial Nat),
      ∀ (w : List Bool) (r : Transcript (A.coins.eval w.length)) (O : List Bool → Bool),
        TracedReturns B O (beforeInput w r) [A.output (O ∘ G.generate) w r]
          (time.eval w.length) ((A.batch w r).map G.generate) := translate_batch A G

open TodaExistential.Timed in
theorem timedBatchNPIffSAT {L : List Bool → Prop} :
    InBPPNPBatch L ↔ RawSATBatch.BPPWithSATBatch L := batch_np_iff_sat

open TodaExistential.Timed in
theorem timedBatchInAdaptive {L : List Bool → Prop} (h : InBPPNPBatch L) : InBPPNP L := batch_upper h

open TodaExistential.Timed in
theorem h2BatchEqualities (h : InBPPNPBatch BitOracleCount.parityLanguage) :
    InPH = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP := batch_equalities h

open TodaExistential.Timed in
theorem h2EventualBatchEqualities (h : BitOracleFinite.EventuallyBatch BitOracleCount.parityLanguage) :
    InPH = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP := batch_eventual h

open TodaExistential.Timed.PaddedBatch RawSATBatch in
theorem timedBatchOutputAgrees (A : PolynomialSATBatchDecision) {O F : List Bool → Bool}
    (w : List Bool) (r : Transcript (A.coins.eval w.length))
    (same : ∀ u ∈ A.batch w r, O u = F u) : A.output O w r = A.output F w r := output_agrees A w r same

open TodaExistential.Timed.PaddedBatch RawSATBatch in
theorem timedBatchLimits (A : PolynomialSATBatchDecision) (N : Nat) (w : List Bool) (hw : w.length ≤ N)
    (r : Transcript (A.coins.eval w.length)) :
    (A.batch w r).length < slots A N ∧ ∀ u ∈ A.batch w r, u.length ≤ width A N := batch_bounds A N w hw r

open TodaExistential.Timed.PaddedBatch RawSATBatch in
theorem timedPaddedResponse (A : PolynomialSATBatchDecision) (N : Nat)
    (w : List Bool) (hw : w.length ≤ N) (r : Transcript (A.coins.eval N)) (O : List Bool → Bool) :
    (simulator A N).output w r (fun i => O ((simulator A N).query w r i)) =
      A.output O w (tape A N w r) := response A N w hw r O

open TodaExistential.Timed TodaExistential.Timed.PaddedBatch RawSATBatch in
theorem h2SelectedAdvice (h : InBPPNPBatch BitOracleCount.parityLanguage) :
    ∃ A : PolynomialSATBatchDecision, Accurate A ∧ ∀ n, SelectedAdvice A n := parity_advice h

open TodaExistential.Timed.PaddedBatch in
theorem h2FieldEncodings : Nonempty (∀ n, FieldEncoding n) := fields_exist

open TodaExistential.Timed.PaddedBatch RawSATBatch in
theorem h2AdviceSize (A : PolynomialSATBatchDecision) (n : Nat) :
    Fintype.card (Advice A n) ≤ 2 ^ adviceBits A n := advice_size A n

open TodaExistential.Timed.PaddedBatch RawSATBatch in
theorem h2WitnessSize (A : PolynomialSATBatchDecision) (n : Nat) :
    Fintype.card (ProofTable A n) = 2 ^ proofBits A n := proof_size A n

open TodaExistential.Timed.PaddedBatch RawSATBatch BinaryResidue in
theorem h2JointAdvice (A : PolynomialSATBatchDecision) (F : ∀ n, FieldEncoding n)
    (hA : Accurate A) (n : Nat) :
    ∃ a : Advice A n, ∀ (w : ParityAdviceAddress n) b,
      (∃ p, verify A F a w b p = true) ↔ b = wordCircuitParity w.val := joint_advice A F hA n

open TodaExistential.Timed TodaExistential.Timed.PaddedBatch RawSATBatch BinaryResidue in
theorem h2FixedChecker (h : InBPPNPBatch BitOracleCount.parityLanguage) :
    ∃ A : PolynomialSATBatchDecision, Accurate A ∧
      ∀ (F : ∀ n, FieldEncoding n) (length : Nat),
      ∃ tapes : Fin (rounds A length) → ParityAdviceTape length,
        ∀ w : ParityAdviceAddress length, w.val.length ≤ length → ∀ b,
          Checked A F tapes w b ↔ b = wordCircuitParity w.val := batch_checker h

open TodaExistential.Timed.PaddedBatch BinaryResidue in
theorem h2GuardedQueryBound {n : Nat} (w : ParityAdviceAddress n) (tape : ParityAdviceTape n)
    (f : ParityAdviceAddress n → Bool) :
    ((boundedParityDecision n w tape).trace f).length ≤ wordParityQueryCountBound n := path_bound w tape f

set_option synthInstance.maxSize 512 in
open TodaExistential.Timed.PaddedBatch RawSATBatch in
theorem h2FirstBlockSize (A : PolynomialSATBatchDecision) (n : Nat) :
    Fintype.card (Claim A n) ≤ 2 ^ claimBits A n := claim_size A n

open TodaExistential.Timed.PaddedBatch RawSATBatch in
theorem h2SecondBlockSize (A : PolynomialSATBatchDecision) (n : Nat) :
    Fintype.card (Challenge A n) ≤ 2 ^ challengeBits A n := challenge_size A n

open TodaExistential.Timed TodaExistential.Timed.PaddedBatch RawSATBatch BinaryResidue in
theorem h2FiniteTwoBlocks (h : InBPPNPBatch BitOracleCount.parityLanguage) :
    ∃ B : PolynomialSATBatchDecision, Accurate B ∧ ∀ (F : ∀ m, FieldEncoding m) (n : Nat),
      ∃ tapes : Fin (rounds B n) → ParityAdviceTape n, TwoBlocks B F n tapes := parity_two_blocks h

open TodaExistential.Timed.PaddedBatch RawSATBatch BinaryResidue in
theorem h2PolynomialQueryBounds :
    Poly wordParityQueryLengthBound ∧ Poly wordParityQueryCountBound ∧ Poly wordParityCoinCountBound := ⟨Poly.query_length,Poly.query_count,Poly.coins⟩

open TodaExistential.Timed.PaddedBatch RawSATBatch RawParityWitnessVerifierTM in
theorem h2PolynomialFieldBounds :
    Poly (fun n => 2 ^ selectedParityFieldWidth n) ∧ Poly selectedParityFieldWidth ∧ Poly limit := ⟨Poly.field_card,Poly.field_width,Poly.coordinate_length⟩

open TodaExistential.Timed.PaddedBatch RawSATBatch in
theorem h2PolynomialBatchPositions (A : PolynomialSATBatchDecision) :
    Poly (positions A) ∧ Poly (fun n => width A (limit n)) := ⟨Poly.position_count A,Poly.query_width A⟩

open TodaExistential.Timed.PaddedBatch RawSATBatch in
theorem h2PolynomialTables (A : PolynomialSATBatchDecision) :
    Poly (adviceBits A) ∧ Poly (proofBits A) := ⟨Poly.advice A,Poly.certificates A⟩

open TodaExistential.Timed.PaddedBatch RawSATBatch in
theorem h2PolynomialBlocks (A : PolynomialSATBatchDecision) :
    Poly (fixedBits A) ∧ Poly (claimBits A) ∧ Poly (challengeBits A) := ⟨Poly.fixed A,Poly.first A,Poly.second A⟩

open TodaExistential.Timed.PaddedBatch RawSATBatch in
theorem h2DecodeBoundedWord (n : Nat) : Function.Surjective (Decode.address n) := Decode.address_onto n

open TodaExistential.Timed.PaddedBatch RawSATBatch in
theorem h2DecodeTables (A : PolynomialSATBatchDecision) (n : Nat) :
    Function.Surjective (Decode.advice A n) ∧ Function.Surjective (Decode.certificates A n) := ⟨Decode.advice_onto A n,Decode.certificates_onto A n⟩

open TodaExistential.Timed.PaddedBatch RawSATBatch in
theorem h2DecodeBlocks (A : PolynomialSATBatchDecision) (n : Nat) :
    Function.Surjective (Decode.tapes A n) ∧ Function.Surjective (Decode.claim A n) ∧
      Function.Surjective (Decode.challenge A n) := ⟨Decode.tapes_onto A n,Decode.claim_onto A n,Decode.challenge_onto A n⟩

open TodaExistential.Timed.PaddedBatch RawSATBatch TodaExistential.Timed in
theorem h2BitBlocks (h : InBPPNPBatch BitOracleCount.parityLanguage) :
    ∃ (B : PolynomialSATBatchDecision) (layout : Layout B), Accurate B ∧
      ∀ (fields : ∀ m, FieldEncoding m) (n : Nat), ∃ t, layout.Correct fields n t := parity_bit_blocks h

open TodaExistential.Timed.PaddedBatch RawSATBatch in
theorem h2RawReduction (S : Source) {n : Nat} (x : Transcript n) (t : Transcript (S.coins.eval n)) :
    (S.ask x t).val = S.gen.generate (beforeInput (List.ofFn x) t) := S.ask_exact x t

open TodaExistential.Timed.PaddedBatch RawSATBatch in
theorem h2SimultaneousPHSeeds (S : Source) {L : List Bool → Prop} (h : S.Reduces L) (n : Nat) :
    ∃ s : S.Seeds n, S.Wins L n s := S.simultaneous h n

open TodaExistential.Timed.PaddedBatch RawSATBatch in
theorem h2PHDirectTest (S : Source) (A : PolynomialSATBatchDecision) (F : ∀ m, FieldEncoding m)
    {L : List Bool → Prop} (hS : S.Reduces L) (hA : Accurate A) : S.CertifiesBoth A F L := S.both A F hS hA

open TodaExistential.Timed.PaddedBatch RawSATBatch in
theorem h2PHCheckedTest (S : Source) {A : PolynomialSATBatchDecision} (F : ∀ m, FieldEncoding m)
    (D : Layout A) {L : List Bool → Prop} (hS : S.Reduces L) (hA : Accurate A) :
    S.CheckedBoth D F L := S.checked_both F D hS hA

open TodaExistential.Timed.PaddedBatch RawSATBatch TodaExistential.Timed in
theorem h2PHCertificates (h : InBPPNPBatch BitOracleCount.parityLanguage) :
    ∃ (B : PolynomialSATBatchDecision) (layout : Layout B), Accurate B ∧
      ∀ K, InPH K → ∃ R : Source, R.Reduces K ∧
        (Poly (R.directBits B) ∧ Poly (R.guessBits (proofBits B))) ∧
        (Poly (R.checkedBits layout) ∧ Poly (R.guessBits layout.size.eval) ∧
          Poly (R.refuteBits layout)) ∧
        ∀ fields, R.CertifiesBoth B fields K ∧ R.CheckedBoth layout fields K := Source.batch_ph_certificates h

open PrefixSearch in
theorem h2PrefixRequest (R : PrefixSearch.Task) (w : List Bool) {k : Nat} {s : List Bool}
    (h : k+1+s.length = R.width w) :
    R.extendible (PrefixSearch.Task.request w k s) ↔ R.Extends w k (false :: s) := R.request_iff w h

open PrefixSearch in
theorem h2PrefixQuerySizes (R : PrefixSearch.Task) (w : List Bool) (O : List Bool → Bool) :
    ((R.tree w).eval O).length = R.width w ∧ ((R.tree w).trace O).length = R.width w ∧
    ∀ q ∈ (R.tree w).trace O, q.length = R.size w := R.tree_size w O

open PrefixSearch in
theorem h2PrefixExact (R : PrefixSearch.Task) (w : List Bool) {b : Bool}
    (total : R.Total w) (sound : R.Sound w b) :
    R.trial w (BitOracleTime.characteristic R.extendible) = some b := R.complete w total sound

open PrefixSearch in
theorem h2PrefixSafety (R : PrefixSearch.Task) (w : List Bool) {b : Bool}
    (sound : R.Sound w b) (O : List Bool → Bool) :
    R.trial w O = none ∨ R.trial w O = some b := R.safe w sound O

open PrefixSearch in
theorem h2PrefixFailure (R : PrefixSearch.Task) (w : List Bool) {b : Bool}
    {Ω : Type} [Fintype Ω] (total : R.Total w) (sound : R.Sound w b)
    (simulate : Ω → List Bool → Bool)
    (h : ∀ a : List Bool, a.length = R.size w →
      3 * R.width w * eventCount Ω (fun z => simulate z a ≠ BitOracleTime.characteristic R.extendible a) ≤ Fintype.card Ω) :
    3 * eventCount Ω (fun z => R.trial w (simulate z) = none) ≤ Fintype.card Ω := R.failure w total sound simulate h

open PrefixSearch in
theorem h2PrefixAmplification (R : PrefixSearch.Task) (h : BitOracleReplay.BPPWithSAT R.extendible) :
    ∃ A : Tester, A.Runs ∧ A.Accurate R := Tester.amplified R h

open PrefixSearch BitOracleRepeat RawSATBatch in
theorem h2PrefixResources (P : Tester) (R : PrefixSearch.Task) (h : P.Runs) (w : List Bool)
    (t : Transcript (P.coins.eval (R.size w))) :
    let O := P.oracle (n := R.size w) t
    let queries := (R.tree w).trace O
    P.coins.eval (R.size w) = (P.randomBits R).eval w.length ∧
    (queries.map fun q => P.time.eval q.length).sum = (P.subroutineTime R).eval w.length ∧
    ∀ q ∈ queries, DecidesOn P.machine answerBit (beforeInput q t) (P.time.eval (R.size w)) (O q) := P.resources R h w t

open PrefixSearch TodaExistential.Timed in
theorem h2PrefixTester (R : PrefixSearch.Task) (h : InBPPNPBatch BitOracleCount.parityLanguage)
    (hp : InPH R.extendible) {L : List Bool → Prop} (d : R.Defines L) :
    ∃ A : Tester, A.Runs ∧ A.Accurate R ∧ A.Reliable R L := Tester.of_batch_parity R h hp d

open PrefixSearch in
theorem h2RetryFailure {Ω : Type} [Fintype Ω] (run : Ω → Option Bool) (k : Nat) :
    eventCount (Fin k → Ω) (fun t => retry run k t = none) =
      eventCount Ω (fun t => run t = none) ^ k := failure_count run k

open PrefixSearch in
theorem h2RetryExpectation {Ω : Type} [Fintype Ω] [Nonempty Ω] (run : Ω → Option Bool)
    (h : 3 * eventCount Ω (fun t => run t = none) ≤ Fintype.card Ω) :
    ExpectedAtMost run (3 / 2) := expected_attempts run h

open PrefixSearch in
theorem h2PrefixRestart (P : Tester) (R : PrefixSearch.Task) {L : List Bool → Prop}
    (h : P.Reliable R L) (w : List Bool) :
    ExpectedAtMost (P.attempt R w) (3/2) ∧
    ∀ k t, retry (P.attempt R w) k t = none ∨
      retry (P.attempt R w) k t = some (BitOracleTime.characteristic L w) := P.restart R h w

open PrefixSearch in
theorem h2ZeroErrorCutoff (s : Nat → ℝ) (nonneg : ∀ n, 0 ≤ s n) (decreasing : Antitone s)
    {c : ℝ} (total : HasSum s c) (t : Nat) (bound : c ≤ t) :
    3 * s (3*t) ≤ 1 := PrefixSearch.cutoff s nonneg decreasing total t bound

open BitOracleTime BitOracleSequence BitQuerySubstitution in
theorem timedSATSequence (A B : Machine) (O : List Bool → Bool) (sep : Separate A)
    {x y z : List Bool} {p q : Nat} (h : Clean A O x y p) (g : Returns B O y z q) :
    Returns (sequence A B) O x z (p + q + 2 * y.length + 4) := BitOracleSequence.run A B O sep h g

open PrefixSearch TodaExistential.Timed in
theorem h2TimedCertificateSearch (R : PrefixSearch.Task)
    (h : InBPPNPBatch BitOracleCount.parityLanguage) (hp : InPH R.extendible)
    {L : List Bool → Prop} (d : R.Defines L) :
    ∃ (M : BitOracleTime.Machine) (coins time : Polynomial Nat), Finds R M coins time := Loop.search R h hp d

open PrefixSearch in
theorem h2ExactCertificateVerdict {L : List Bool → Prop} {R : PrefixSearch.Task}
    (h : R.Defines L) {w c : List Bool} (hc : c.length = R.width w) :
    verdict R w c = if R.check w c then some (BitOracleTime.characteristic L w) else none := checked_verdict h hc

open PrefixSearch in
theorem h2VerifiedCandidate {R : PrefixSearch.Task} {L : List Bool → Prop}
    (h : R.Defines L) (hv : Verifiable R) {M : BitOracleTime.Machine} {p q : Polynomial Nat}
    (finder : Finds R M p q) : RestartSAT L := verify_candidate h hv finder

open PrefixSearch TodaExistential.Timed in
theorem h2BatchRestart {L : List Bool → Prop} (h : InBPPNPBatch BitOracleCount.parityLanguage)
    (d : PrefixSearch.Certified L) : RestartSAT L := batch_restart h d

open PrefixSearch BitOracleTime BitQuerySubstitution RawSATBatch in
theorem h2RestartMachine {L : List Bool → Prop} (h : RestartSAT L) :
    ∃ (M : Machine) (coins time : Polynomial Nat), ∀ w : List Bool,
      ∃ result : Transcript (coins.eval w.length) → Option Bool,
        (∀ t, Returns M answerBit (beforeInput w t) (result t).toList (time.eval w.length)) ∧
        ExpectedAtMost result (3/2) ∧
        ∀ k t, retry result k t = none ∨ retry result k t = some (characteristic L w) := restart_runs h

open PrefixSearch in
theorem h2RestartBounded {L : List Bool → Prop} (h : RestartSAT L) : TodaExistential.Timed.InBPPNP L := restart_bounded h

open PrefixSearch in
theorem h2RestartPH {L : List Bool → Prop} (h : RestartSAT L) : TodaExistential.Timed.InPH L := restart_ph h

open PrefixSearch TodaExistential.Timed in
theorem h2RestartUnderCertificates (h : InBPPNPBatch BitOracleCount.parityLanguage)
    (cert : ∀ K, InPH K → PrefixSearch.Certified K) :
    InPH = RestartSAT ∧ RestartSAT = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP := restart_iff_ph h cert

open TodaExistential.Timed SATQueryCertificate in
theorem timedPHExists (p : Polynomial Nat) {L : List Bool → Prop} (h : InPH L) :
    InPH (fun w => ∃ x : Transcript (p.eval w.length), L (frame w (List.ofFn x))) := ph_exists p h

open TodaExistential.Timed SATQueryCertificate in
theorem timedPHForall (p : Polynomial Nat) {L : List Bool → Prop} (h : InPH L) :
    InPH (fun w => ∀ x : Transcript (p.eval w.length), L (frame w (List.ofFn x))) := ph_forall p h

open TodaExistential.Timed in
theorem timedPNPInPH {L : List Bool → Prop} (h : InPNP L) : InPH L := pnp_ph h

open TodaExistential.Timed in
theorem timedPNPComplement {L : List Bool → Prop} (h : InPNP L) : InPNP (fun w => ¬L w) := pnp_neg h

open TodaExistential.Timed in
theorem timedSigmaTwoInPH {L : List Bool → Prop} (h : InSigmaTwo L) : InPH L := sigma_two_ph h

open TodaExistential.Timed in
theorem timedPiTwoInPH {L : List Bool → Prop} (h : InPiTwo L) : InPH L := pi_two_ph h

open TodaExistential.Timed BitOracleReplay in
theorem timedBPPAnswerLanguage {L : List Bool → Prop} (h : BPPWithSAT L) :
    BPPWithSAT (answerLanguage L) := answer_bpp h

open PrefixSearch TodaExistential.Timed in
theorem h2ExtensionSigmaTwo {R : PrefixSearch.Task} {L : List Bool → Prop}
    (hd : R.Defines L) (hv : Verifiable R) : InSigmaTwo R.extendible := PrefixSearch.Extension.extension_sigma hd hv

open PrefixSearch TodaExistential.Timed in
theorem h2ExtensionPH {R : PrefixSearch.Task} {L : List Bool → Prop}
    (hd : R.Defines L) (hv : Verifiable R) : InPH R.extendible := PrefixSearch.Extension.extension_ph hd hv

open PrefixSearch TodaExistential.Timed in
theorem h2VerifiedSearch {R : PrefixSearch.Task} {L : List Bool → Prop}
    (h : InBPPNPBatch BitOracleCount.parityLanguage) (d : R.Defines L) (v : Verifiable R) :
    RestartSAT L := verified_search h d v

open TodaExistential.Timed in
theorem h2AnswerCertificates {L : List Bool → Prop} (h : InSigmaTwo (answerLanguage L)) :
    PrefixSearch.Certified L := PrefixSearch.SecondLevel.certificates h

open TodaExistential.Timed in
theorem h2SecondLevelCertificates {L : List Bool → Prop}
    (h : InBPPNPBatch BitOracleCount.parityLanguage) (lower : ∀ K, InPH K → InSigmaTwo K)
    (hl : InPH L) : PrefixSearch.Certified L := second_certificates h lower hl

open PrefixSearch TodaExistential.Timed in
theorem h2RestartFromSecondLevel (h : InBPPNPBatch BitOracleCount.parityLanguage)
    (lower : ∀ K, InPH K → InSigmaTwo K) :
    InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo ∧ InPiTwo = RestartSAT ∧
    RestartSAT = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP := second_restart h lower

open BitOracleReplay SATQueryCertificate in
theorem timedBPPPreimage {K : List Bool → Prop} (h : BPPWithSAT K) (G : Generator) :
    BPPWithSAT (fun q => K (G.generate q)) := AdaptiveBit.preimage h G

open BitOracleTime BitOracleReplay in
theorem timedAdaptiveBPPClosure {K L : List Bool → Prop} (hk : BPPWithSAT K)
    (M : Machine) (time : Polynomial Nat)
    (hm : ComputesIn M K time (fun w => [characteristic L w])) : BPPWithSAT L := AdaptiveBit.closed hk M time hm

theorem countDecodedDigit (xs : List Bool) (i : Nat) :
    (BitOracleCount.decode xs).testBit i = xs.reverse[i]?.getD false := CountDigit.decoded xs i

open BitQuerySubstitution in
theorem countSelectRun (M : BitOracleTime.Machine) (O : List Bool → Bool)
    {s xs : List Bool} {p : Nat} (i : Nat) (h : Returns M O s xs p) :
    Returns (CountDigit.machine M) O (ThresholdEncoding.unary i ++ s)
      [(BitOracleCount.decode xs).testBit i] (i+1+p+(xs.length+1+(i+1))) := CountDigit.select_run M O i h

open BitOracleTime TodaExistential.Timed in
theorem sharpBitQuery (f : List Bool → Nat) (i : Nat) (w : List Bool) :
    characteristic (CountAccess.bit f) (ThresholdEncoding.unary i ++ w) = (f w).testBit i := CountAccess.bit_query f i w

open BitOracleReplay TodaExistential.Timed in
theorem countDigitBPP (h : BitOracleCount.EventuallyCount) :
    BPPWithSAT (CountAccess.bit TodaCountLift.exactCount) := CountAccess.count_bpp h

open BitOracleTime TodaExistential.Timed in
theorem sharpBitReduction {f : List Bool → Nat} (hf : InSharpP f) :
    ∃ G : SATQueryCertificate.Generator, ∀ q,
      characteristic (CountAccess.bit TodaCountLift.exactCount) (G.generate q) =
        characteristic (CountAccess.bit f) q := count_bit_reduction hf

open BitOracleReplay TodaExistential.Timed in
theorem sharpDigitBPP {f : List Bool → Nat} (h : BitOracleCount.EventuallyCount) (hf : InSharpP f) :
    BPPWithSAT (CountAccess.bit f) := sharp_bit_bpp h hf

open TodaExistential.Timed in
theorem h1SharpBitsSimulation {L : List Bool → Prop} (h : EventuallyExactNP TodaCountLift.exactCount)
    (hl : InPSharpBits L) : InBPPNP L := sharp_bits_simulation h hl

open TodaExistential.Timed in
theorem h1SharpBitsPH {L : List Bool → Prop} (h : EventuallyExactNP TodaCountLift.exactCount)
    (hl : InPSharpBits L) : InPH L := sharp_bits_ph h hl

open TodaExistential.Timed in
theorem sharpWidthBound {f : List Bool → Nat} (h : InSharpP f) :
    ∃ p : Polynomial Nat, ∀ q : List Bool, f q < 2 ^ p.eval q.length := CountAccess.width_exists h

open TodaExistential.Timed in
theorem sharpReplyLength {p : Polynomial Nat} {f : List Bool → Nat}
    (fits : ∀ q : List Bool, f q < 2 ^ p.eval q.length) (q : List Bool) :
    (CountAccess.reply f q).length ≤ p.eval q.length := CountAccess.reply_length fits q

open BitOracleReplay TodaExistential.Timed in
theorem sharpStreamBPP {f : List Bool → Nat} (h : BPPWithSAT (CountAccess.bit f))
    (p : Polynomial Nat) : BPPWithSAT (CountAccess.stream p f) := CountAccess.stream_bpp h p

open BitOracleTime TodaExistential.Timed in
theorem sharpValueCompiler (M : BitValueOracleTime.Machine) (p : Polynomial Nat) (f : List Bool → Nat)
    (fits : ∀ w : List Bool, f w < 2 ^ p.eval w.length) {time : Polynomial Nat}
    {L : List Bool → Prop} (h : CountAccess.Decides M f time L) :
    ∃ clock : Polynomial Nat, ComputesIn (CountReplay.machine M) (CountAccess.stream p f) clock
      (fun w => [characteristic L w]) := CountReplay.compile M p f fits h

open TodaExistential.Timed in
theorem h1SharpValueSimulation {L : List Bool → Prop} (h : EventuallyExactNP TodaCountLift.exactCount)
    (hl : InPSharpP L) : InBPPNP L := sharp_p_simulation h hl

open TodaExistential.Timed in
theorem h1SharpValuePH {L : List Bool → Prop} (h : EventuallyExactNP TodaCountLift.exactCount)
    (hl : InPSharpP L) : InPH L := sharp_p_ph h hl

open BitEmit BinaryResidue in
theorem todaRawWitnessTest {A : Type} {s w : A → List Bool}
    {x : (a : A) → Transcript (w a).length}
    (hw : Writes s w) (hx : Writes s (fun a => List.ofFn (x a))) :
    Tests s (fun a => rawParityWitness (w a) (x a)) := TodaExistential.Timed.RawPorts.check hw hx

open TodaVote in
theorem todaValidTrials (m b : Nat) :
    eventCount (Trial m b) valid = 1 + 2^m * 2^(b+1) := valid_count m b

open TodaVote in
theorem todaSuccessTrials {m : Nat} (V : Transcript m → Bool) (b : Nat) :
    eventCount (Trial m b) (fun a => valid a ∧ hit V a = true) =
      eventCount (Transcript m) (fun x => V x = true) := hit_count V b

theorem todaThresholdDivisible {A : Type} [Fintype A] (ok : A → Prop) (v : A → Bool)
    (even : 2 ∣ eventCount A (fun a => ok a ∧ v a = true)) (n k : Nat) :
    2^k ∣ eventCount (Fin n → A) (fun x => (∀ i, ok (x i)) ∧ k ≤ ∑ i, (v (x i)).toNat) := TodaVote.divisible ok v even n k

open TodaVote in
theorem todaMajorityResidue {m : Nat} (V : Transcript m → Bool) (b : Nat) :
    eventCount (Samples m b) (accept V) % 2^(b+1) =
      (eventCount (Transcript m) (fun x => V x = true) % 2) % 2^(b+1) := local_count V b

theorem todaRecoverOddFibers {b m : Nat} (V : Transcript b → Transcript m → Bool) :
    TodaVote.votes V % 2^(b+1) = eventCount (Transcript b) (fun r =>
      eventCount (Transcript m) (fun x => V r x = true) % 2 = 1) := TodaVote.recover V

open BinaryResidue in
theorem todaPaddedWitnessCount {m : Nat} (w : List Bool) (hw : w.length ≤ m) :
    eventCount (Transcript m) (fun x =>
      (rawParityWitness w (fun i => (List.ofFn x)[i.val]?.getD false) &&
        ((List.ofFn x).drop w.length).all (!·)) = true) = rawParityWitnessCount w := TodaVote.padded_count w hw

open TodaExistential.Timed BitEmit in
theorem todaSharpOfTests (p : Polynomial Nat) (n : List Bool → Nat)
    (hn : ∀ w, p.eval w.length = n w) (test : (w : List Bool) → Transcript (n w) → Bool)
    (ht : Tests (fun a : (Σ w : List Bool, Transcript (n w)) => RawSATBatch.beforeInput a.1 a.2)
      (fun a => test a.1 a.2)) :
    InSharpP (fun w => eventCount _ (fun x => test w x = true)) := TodaVote.sharp_of_tests p n hn test ht

theorem todaReadMajority {b : Nat} (f : Transcript b → Bool) (ans : Bool)
    (error : 3 * eventCount _ (fun x => f x ≠ ans) ≤ Fintype.card (Transcript b)) :
    TodaVote.read (eventCount _ (fun x => f x = true)) b = ans := TodaVote.decide_majority f ans error

open TodaExistential.Timed BitOracleTime in
theorem todaRandomParityToCount {L : List Bool → Prop}
    (h : RandomQuery.RandomReduction L BitOracleCount.parityLanguage) :
    ∃ f, InSharpP f ∧ ∃ b : Polynomial Nat, ∀ w : List Bool,
      TodaVote.read (f w) (b.eval w.length) = characteristic L w := TodaVote.one_count h

open TodaExistential.Timed BitOracleTime in
theorem todaOneCountingQuery {L : List Bool → Prop} (h : InPH L) :
    ∃ f, InSharpP f ∧ ∃ (M : BitValueOracleTime.Machine) (p : Polynomial Nat),
      ∀ w : List Bool, ∃ d : M.Config,
        TraceWithin (M.step (CountAccess.reply f)) (CountAccess.asked M)
          (Turing.initList M.toFinTM2 (w.map M.inputAlphabet.symm)) d (p.eval w.length) [w] ∧
        w.length ≤ p.eval w.length ∧ d.l = none ∧
        (d.stk M.k₁).map M.outputAlphabet = [characteristic L w] := ph_single_count h

open TodaExistential.Timed in
theorem todaPHCounting {L : List Bool → Prop} (h : InPH L) : InPSharpP L := ph_sharp h

open TodaExistential.Timed in
theorem h1CountingEquality (h : EventuallyExactNP TodaCountLift.exactCount) :
    InPSharpP = InPH := h1_count_equality h

open TodaExistential.Timed in
theorem h1ExactCollapse (h : EventuallyExactNP TodaCountLift.exactCount) :
    InPSharpP = InPH ∧ InPH = InBPPNP ∧ InBPPNP = InSigmaThree ∧ InSigmaThree = InPiThree := h1_exact h

open TodaExistential.Timed BitEmit RawSATBatch SATQueryCertificate in
theorem npInPNP {L : List Bool → Prop} (h : InNP L) : InPNP L := UniformTwo.np_pnp h

open TodaExistential.Timed BitEmit RawSATBatch SATQueryCertificate in
theorem npFromUniformTests (p : Polynomial Nat) (test : (w : List Bool) → Transcript (p.eval w.length) → Bool)
    (ht : Tests (fun a : (Σ w : List Bool, Transcript (p.eval w.length)) => beforeInput a.1 a.2)
      (fun a => test a.1 a.2)) :
    InNP (fun w => ∃ x, test w x = true) := UniformTwo.np_of_tests p test ht

open TodaExistential.Timed BitEmit RawSATBatch SATQueryCertificate in
theorem sigmaTwoFromGenerator (G : Generator) (q : Polynomial Nat) {L : List Bool → Prop} (p : Polynomial Nat)
    (h : ∀ w : List Bool, L w ↔ ∃ x : Transcript (p.eval w.length),
      ∀ y : Transcript (q.eval w.length),
        (G.generate (frame (beforeInput w x) (List.ofFn y))).headD false = true) :
    InSigmaTwo L := UniformTwo.compile G q p h

open TodaExistential.Timed BitEmit RawSATBatch SATQueryCertificate in
theorem sigmaTwoFromUniformTests (q : Polynomial Nat) {L : List Bool → Prop} (p : Polynomial Nat)
    (test : (w : List Bool) → Transcript (p.eval w.length) → Transcript (q.eval w.length) → Bool)
    (ht : Tests (fun a : (Σ w : List Bool, Transcript (p.eval w.length) ×
        Transcript (q.eval w.length)) => beforeInput (beforeInput a.1 a.2.1) a.2.2)
      (fun a => test a.1 a.2.1 a.2.2))
    (h : ∀ w, L w ↔ ∃ x, ∀ y, test w x y = true) :
    InSigmaTwo L := UniformTwo.from_tests q p test ht h

open NondeterministicTime TodaExistential.Timed in
theorem polynomialWitnessesIffNP (L : List Bool → Prop) : HasPolynomialWitnesses L ↔ InNP L := Certificates.witnesses_iff_np L

open NondeterministicTime TodaExistential.Timed in
theorem npPreimage {L K : List Bool → Prop} (red : PolyReduces L K) (h : InNP K) : InNP L := Certificates.np_preimage red h

open NondeterministicTime TodaExistential.Timed in
theorem coNPInNEXP {L : List Bool → Prop} (h : InNP L) : NEXP₂ (fun w => ¬L w) := Diagonal.conp_in_nexp h

open NondeterministicTime TodaExistential.Timed in
theorem npBranchingMachine {L : List Bool → Prop} (h : InNP L) :
    ∃ (M : Machine) (p : Polynomial Nat), ∀ (x : List Bool) (ticks : Nat),
      p.eval x.length ≤ ticks → (L x ↔ M.acceptsWithin x ticks) := Branch.polynomial_branch h

open NondeterministicTime TodaExistential.Timed in
theorem exponentialDominatesPolynomial (p : Polynomial Nat) :
    ∃ N, ∀ n : Nat, N ≤ n → p.eval n ≤ 2^n := Diagonal.dominates p

open NondeterministicTime TodaExistential.Timed NondeterministicTime.Diagonal GridTiling in
theorem diagonalUniformTiling : PolyReduces Universal TilingLanguage := Diagonal.uniform

open NondeterministicTime TodaExistential.Timed NondeterministicTime.Diagonal GridTiling in
theorem diagonalSelfInput (M : Machine) (N : Nat) :
    ∃ x : List Bool, N ≤ x.length ∧ (Universal x ↔ M.acceptsWithin x (2^x.length)) := Diagonal.universal M N

open NondeterministicTime TodaExistential.Timed NondeterministicTime.Diagonal in
theorem npEventualClock {L : List Bool → Prop} (h : InNP L) :
    ∃ (M : Machine) (N : Nat), ∀ x : List Bool, N ≤ x.length →
      (L x ↔ M.acceptsWithin x (2^x.length)) := Diagonal.eventual_machine h

open NondeterministicTime TodaExistential.Timed NondeterministicTime.Diagonal in
theorem diagonalOppositeNotNP : ¬ InNP Opposite := Diagonal.opposite_not_np

open NondeterministicTime TodaExistential.Timed NondeterministicTime.Diagonal in
theorem diagonalUniversalGlobal : PolyReduces Universal GlobalRankEncoding.Language := Diagonal.universal_global

open NondeterministicTime TodaExistential.Timed NondeterministicTime.Diagonal in
theorem npStrictNEXP :
    (∀ L, InNP L → NEXP₂ L) ∧ ∃ L, NEXP₂ L ∧ ¬ InNP L := Diagonal.np_strict

open NondeterministicTime TodaExistential.Timed NondeterministicTime.Diagonal in
theorem nexpHardNotNP {L : List Bool → Prop} (h : NEXP₂Hard L) : ¬ InNP L := h.no_np

open NondeterministicTime TodaExistential.Timed NondeterministicTime.Diagonal in
theorem nexpHardNoShortWitnesses {L : List Bool → Prop} (h : NEXP₂Hard L) :
    ¬ HasPolynomialWitnesses L := h.no_short

open NondeterministicTime TodaExistential.Timed NondeterministicTime.Diagonal in
theorem t4NoPolynomialWitnesses :
    ¬ HasPolynomialWitnesses GlobalRankEncoding.Language ∧
    ¬ HasPolynomialWitnesses ActualRankEncoding.Language ∧
    ¬ HasPolynomialWitnesses CircuitSATGeneratorTM.RankLanguage := rank_no_short

open OracleDiagonal OracleDiagonal.Relative in
theorem q4RunLocal {C : Type} (step : C → Action C) (s t r : Nat) (c : C) :
    LengthLocal s (fun O => Relative.run step s O t r c) := run_local step s t r c

open OracleDiagonal OracleDiagonal.Relative in
theorem q4Compile (q : Nat) (bg : Oracle) (s : Nat) {r m : Nat}
    {C : Type} (step : C → Action C) (t : Nat) (c : C) (hm : r*s ≤ m) :
    Fits q bg r m (r*(s*s)+t) (fun O => Relative.run step s O t r c) := Relative.compile q bg s step t c hm

open OracleDiagonal OracleDiagonal.Relative in
theorem q4Fresh (p : Polynomial Nat) (floor : Nat) :
    ∃ q > floor, 48 * (p.eval q * p.eval q + p.eval q + 1) ≤ 2^q := fresh p floor

open OracleDiagonal OracleDiagonal.Relative in
theorem q4FreshFailure (A : Trial) (q : Nat) (bg : Oracle)
    (big : 48 * (A.clock.eval q * A.clock.eval q + A.clock.eval q + 1) ≤ 2^q) :
    ∃ (i : Fin ((2^q-1)+1)) (z : Marks q),
      A.success q (patched q bg (OrderedWitness.active i) z) < 2/3 := A.fails q bg big

open OracleDiagonal OracleDiagonal.Relative in
theorem q4Diagonal (seq : Nat → Trial) :
    ∃ O : Oracle, ∀ m floor, ∃ q ≥ floor, (seq m).success q O < 2/3 := defeat seq

open OracleDiagonal OracleDiagonal.Relative in
theorem q4Enumeration : Function.Surjective Relative.enumerate := Relative.covers

open OracleDiagonal OracleDiagonal.Relative in
theorem q4InfinitelyManyFailures :
    ∃ O : Oracle, ∀ M : Relative.Machine, ∀ floor, ∃ q ≥ floor,
      M.trial.success q O < 2/3 := infinitely_many_failures

open OracleDiagonal OracleDiagonal.Relative in
theorem q4OutsideBatch : ∃ O : Oracle, ¬InSingleBatch O (Relative.language O) := Relative.outside

open OracleDiagonal OracleDiagonal.Relative in
theorem q4Threshold (O : Oracle) (q cut : Nat) (lo : 0 < cut) (hi : cut < 2^q) :
    (Search.mark.query (Search.request q cut)).answer O = layerThreshold q cut O := Search.verify O q cut lo hi

open OracleDiagonal OracleDiagonal.Relative in
theorem q4Search (O : Oracle) (w : Word) :
    Search.search.deterministic O w = Relative.language O w := Search.deterministic O w

open OracleDiagonal OracleDiagonal.Relative in
theorem q4Adaptive (O : Oracle) : InAdaptive O (Relative.language O) := Relative.adaptive O

open OracleDiagonal OracleDiagonal.Relative in
theorem q4Separation :
    ∃ (O : Oracle) (L : Word → Bool), InAdaptive O L ∧ ¬ InSingleBatch O L := Relative.separation

open OracleDiagonal OracleDiagonal.Relative OracleDiagonal.Relative.Coherent
    OracleDiagonal.QuantumOracleCircuit QuantumQuery.GateCircuit in
theorem m7VerifierClock (V : Relative.Verifier) (O : Oracle) {s t k m : Nat}
    (space : s ≤ t) (time : k ≤ m) (c : Relative.State) :
    ClockedVerifier.accepts (resume V) O t m ⟨s,k,c⟩ ↔
      ClockedVerifier.accepts (verifierStep V.code s) O s k c := Coherent.preserve V O space time c

open OracleDiagonal OracleDiagonal.Relative OracleDiagonal.Relative.Coherent
    OracleDiagonal.QuantumOracleCircuit QuantumQuery.GateCircuit in
theorem m7BasisQuery (V : Relative.Verifier) (O : Oracle) {G : Type}
    {lib : Library G} {n : Nat} (s : Stage lib Unit n) (x : Bits s.layout.addressBits) :
    (s.question (Coherent.library V) x).answer O =
      match s.kind with
      | .direct => O (decodeAddress x)
      | .verifier _ => (V.query (decodeAddress x)).answer O := stage_gate V O s x

open OracleDiagonal OracleDiagonal.Relative OracleDiagonal.Relative.Coherent
    OracleDiagonal.QuantumOracleCircuit QuantumQuery.GateCircuit in
theorem m7GenerationTicks (M : Coherent.Generator) (w : Word) :
    (∑ _ : M.Index w, M.size w) = (M.size w + 1)^3 * M.size w := M.table_ticks w

open OracleDiagonal OracleDiagonal.Relative OracleDiagonal.Relative.Coherent
    OracleDiagonal.QuantumOracleCircuit QuantumQuery.GateCircuit in
theorem m7GateResources (M : Coherent.Generator) (w : Word) {G : Type} [Encodable G] (lib : Library G) :
    (M.initial w).length ≤ M.size w ∧ (M.circuit w lib).stages.length ≤ M.size w ∧
      (M.circuit w lib).gateCount ≤ M.size w + M.size w * M.size w := ⟨M.wires w,M.stages w lib,M.gate_count w lib⟩

open OracleDiagonal OracleDiagonal.Relative OracleDiagonal.Relative.Coherent
    OracleDiagonal.QuantumOracleCircuit QuantumQuery.GateCircuit in
theorem m7StageBounds (M : Coherent.Generator) (w : Word) {G : Type} [Encodable G] (lib : Library G)
    (t : Nat) (ht : t < (M.circuit w lib).stages.length) :
    let u := (M.circuit w lib).stage t
    u.layout.width ≤ M.size w ∧ u.layout.addressBits ≤ M.size w ∧
      u.budget (Coherent.library M.verifier) ≤ 1 + M.verifier.clock.eval (M.size w) ∧
      u.clock (Coherent.library M.verifier) ≤ M.size w + M.verifier.clock.eval (M.size w) := M.stage_bounds w lib t ht

open OracleDiagonal OracleDiagonal.Relative OracleDiagonal.Relative.Coherent
    OracleDiagonal.QuantumOracleCircuit QuantumQuery.GateCircuit in
theorem m7PolynomialClock (M : Coherent.Generator) {G : Type} [Encodable G] (lib : Library G) :
    ∃ d N : Nat, ∀ x : Word, N ≤ x.length →
      let p := M.circuit x lib
      let bound := (x.length+1)^d
      (∑ _ : M.Index x, M.size x) ≤ bound ∧
      p.gateCount ≤ bound ∧ p.stages.length ≤ bound ∧ (M.initial x).length ≤ bound ∧
      ∀ t < p.stages.length,
        (p.stage t).layout.width ≤ bound ∧
        (p.stage t).budget (Coherent.library M.verifier) ≤ bound ∧
        (p.stage t).clock (Coherent.library M.verifier) ≤ bound := M.polynomial lib

open OracleDiagonal OracleDiagonal.Relative OracleDiagonal.Relative.Coherent
    OracleDiagonal.QuantumOracleCircuit QuantumQuery.GateCircuit in
theorem m7ReplacementLoss {B : Type} [Fintype B] (trial : LayerTrial B) (q H : Nat)
    (hr : trial.stages ≤ H)
    (hb : ∀ t < trial.stages, (trial.batch t).width ≤ H ∧ (trial.batch t).budget ≤ H) :
    trial.replacementLoss q ≤ 2 * (H : ℝ)^2 / 2^(2*q) := Coherent.loss_bound trial q H hr hb

open OracleDiagonal OracleDiagonal.Relative OracleDiagonal.Relative.Coherent
    OracleDiagonal.QuantumOracleCircuit QuantumQuery.GateCircuit in
theorem m7AdversaryCost (M : Coherent.Generator) {G : Type} [Encodable G] (lib : Library G) :
    ∃ d N : Nat, ∀ q ≥ N, ∀ (bg : Oracle) (ε : ℝ), 0 ≤ ε → ε ≤ 1/2 →
      (∀ i : Fin ((2^q-1)+1), (1-ε) + 2 * (((q+1)^d : Nat) : ℝ)^2 / 2^(2*q) ≤
        ∑ z : Marks q, uniformPrior _ z * M.success (List.replicate q true) lib
          (patched q bg (OrderedWitness.active i) z) (parityLabel i)) →
      let p := M.circuit (List.replicate q true) lib
      (1-2*Real.sqrt (ε*(1-ε))) * OrderedAdversary.initialWeight (2^q-1) /
        (2*(Real.pi+1)) ≤ ∑ t ∈ Finset.range p.stages.length,
        (Nat.clog 2 ((if (p.stage t).direct then 0 else (p.stage t).layout.width) + 1) : ℝ) := M.cost lib

open OracleDiagonal OracleDiagonal.Relative OracleDiagonal.Relative.Coherent
    OracleDiagonal.QuantumOracleCircuit QuantumQuery.GateCircuit in
theorem m7Enumerable : Countable Coherent.Generator := Coherent.Generator.countable

open OracleDiagonal OracleDiagonal.Relative OracleDiagonal.Relative.Coherent
    OracleDiagonal.QuantumOracleCircuit QuantumQuery.GateCircuit in
theorem m7SingleFew {G : Type} [Encodable G] (lib : Library G) (M : Coherent.Generator) (one : M.OneBatch lib) :
    M.FewBatches lib := Coherent.Generator.few_of_one lib M one

open OracleDiagonal OracleDiagonal.Relative OracleDiagonal.Relative.Coherent
    OracleDiagonal.QuantumOracleCircuit QuantumQuery.GateCircuit in
theorem m7UniformFailures {G : Type} [Encodable G] (lib : Library G) :
    ∃ O : Oracle, ∀ M : Coherent.Generator, M.FewBatches lib → ∀ floor : Nat, ∃ q ≥ floor,
      M.success (List.replicate q true) lib O (orderedLayerLabel q O) < 2/3 := Coherent.failures lib

open OracleDiagonal OracleDiagonal.Relative OracleDiagonal.Relative.Coherent
    OracleDiagonal.QuantumOracleCircuit QuantumQuery.GateCircuit in
theorem m7UniformSeparation {G : Type} [Encodable G] (lib : Library G) :
    ∃ O : Oracle, InAdaptive O (Relative.language O) ∧
      ¬ Coherent.InBQP lib (fun M => M.FewBatches lib) O (Relative.language O) ∧
      ¬ Coherent.InBQP lib (fun M => M.OneBatch lib) O (Relative.language O) := Coherent.separation lib

open BitEmit BinaryResidue BinaryResidue.Uniform BinaryIrreducible
    LocalArithmetization.BinarySumCheckField in
theorem h2CeilingLog {A : Type} {s : A → List Bool} {n : A → Nat} (hn : Counts s n) :
    Counts s (fun a => Nat.clog 2 (n a)) := hn.clog

open BitEmit BinaryResidue BinaryResidue.Uniform BinaryIrreducible
    LocalArithmetization.BinarySumCheckField in
theorem h2BoundedPower {A : Type} {s : A → List Bool} {n : A → Nat} {m : A → Nat} (hn : Counts s n) (hm : Counts s m)
    (fit : ∀ a, 2^n a ≤ m a) : Counts s (fun a => 2^n a) := hn.binaryPower hm fit

open BitEmit BinaryResidue BinaryResidue.Uniform BinaryIrreducible
    LocalArithmetization.BinarySumCheckField in
theorem h2WriteDigits {A : Type} {s : A → List Bool} {n : A → Nat} {m : A → Nat} (hn : Counts s n) (size : Counts s (fun a => 2^n a))
    (hm : Counts s m) : Writes s (fun a => List.ofFn (binaryTranscript (n a) (m a))) := Writes.binary hn size hm

open BitEmit BinaryResidue BinaryResidue.Uniform BinaryIrreducible
    LocalArithmetization.BinarySumCheckField in
theorem h2CoefficientOrder (n : Nat) :
    coefficientVectors n = (List.range (2^n)).map (BinaryResidue.Uniform.entry n) := BinaryResidue.Uniform.order n

open BitEmit BinaryResidue BinaryResidue.Uniform BinaryIrreducible
    LocalArithmetization.BinarySumCheckField in
theorem h2FactorTest {A : Type} {s : A → List Bool} {n : A → Nat} {u : ∀ a, Coefficients (n a)}
    (hn : Counts s n) (size : Counts s (fun a => 2^n a)) (hu : Writes s (fun a => coeffs (u a))) :
    Tests s (fun a => passesFactorTest (u a)) := BinaryResidue.Uniform.factors hn size hu

open BitEmit BinaryResidue BinaryResidue.Uniform BinaryIrreducible
    LocalArithmetization.BinarySumCheckField in
theorem h2SelectModulus {A : Type} {s : A → List Bool} {n : A → Nat} (hn : Counts s n) (size : Counts s (fun a => 2^n a)) :
    Writes s (fun a => ((findMonicIrreducible (n a)).map coeffs).getD []) := choose_modulus hn size

open BitEmit BinaryResidue BinaryResidue.Uniform BinaryIrreducible
    LocalArithmetization.BinarySumCheckField in
theorem h2FieldParameters {A : Type} {s : A → List Bool} {r d : A → Nat} (hr : Counts s r) (hd : Counts s d) :
    Counts s (fun a => width (r a) (d a)) ∧ Counts s (fun a => 2^width (r a) (d a)) := BinaryResidue.Uniform.field_size hr hd

open BitEmit BinaryResidue BinaryResidue.Uniform BinaryIrreducible
    LocalArithmetization.BinarySumCheckField in
theorem h2ConstructField {A : Type} {s : A → List Bool} {r d : A → Nat} (hr : Counts s r) (hd : Counts s d) :
    Writes s (fun a => ((checkerModulus (r a) (d a)).map coeffs).getD [] ++
      (List.finRange (d a + 1)).flatMap (fun i =>
        coeffs (selectNonzeroNodes (width (r a) (d a)) (d a) i))) := field_writer hr hd

open BitEmit BinaryResidue BinaryResidue.Uniform BinaryIrreducible
    LocalArithmetization.BinarySumCheckField in
theorem h2ResidueAdd {A : Type} {s : A → List Bool} {n : A → Nat}
    {x y : ∀ a, Coefficients (n a)} (hn : Counts s n)
    (hx : Writes s (fun a => coeffs (x a))) (hy : Writes s (fun a => coeffs (y a))) :
    Writes s (fun a => coeffs (BinaryResidue.add (x a) (y a))) := BinaryResidue.Uniform.add_writer hn hx hy

open BitEmit BinaryResidue BinaryResidue.Uniform BinaryIrreducible
    LocalArithmetization.BinarySumCheckField in
theorem h2ResidueSubtract {A : Type} {s : A → List Bool} {n : A → Nat}
    {x y : ∀ a, Coefficients (n a)} (hn : Counts s n)
    (hx : Writes s (fun a => coeffs (x a))) (hy : Writes s (fun a => coeffs (y a))) :
    Writes s (fun a => coeffs (subtract (x a) (y a))) := subtract_writer hn hx hy

open BitEmit BinaryResidue BinaryResidue.Uniform BinaryIrreducible
    LocalArithmetization.BinarySumCheckField in
theorem h2ResidueEqual {A : Type} {s : A → List Bool} {n : A → Nat}
    {x y : ∀ a, Coefficients (n a)} (hn : Counts s n)
    (hx : Writes s (fun a => coeffs (x a))) (hy : Writes s (fun a => coeffs (y a))) :
    Tests s (fun a => equalCodes (x a) (y a)) := BinaryResidue.Uniform.equal_writer hn hx hy

open BitEmit BinaryResidue BinaryResidue.Uniform BinaryIrreducible
    LocalArithmetization.BinarySumCheckField in
theorem h2ResidueMultiply {A : Type} {s : A → List Bool} {n : A → Nat}
    {p x y : ∀ a, Coefficients (n a)}
    (hn : Counts s n) (size : Counts s (fun a => 2^n a)) (pos : ∀ a, 0 < n a)
    (hp : Writes s (fun a => coeffs (p a))) (hx : Writes s (fun a => coeffs (x a)))
    (hy : Writes s (fun a => coeffs (y a))) :
    Writes s (fun a => coeffs (multiply (p a) (x a) (y a))) := multiply_writer hn size pos hp hx hy

open BitEmit BinaryResidue BinaryResidue.Uniform BinaryIrreducible
    LocalArithmetization.BinarySumCheckField in
theorem h2ResidueInverse {A : Type} {s : A → List Bool} {n : A → Nat}
    {p x : ∀ a, Coefficients (n a)}
    (hn : Counts s n) (size : Counts s (fun a => 2^n a)) (pos : ∀ a, 0 < n a)
    (hp : Writes s (fun a => coeffs (p a))) (hx : Writes s (fun a => coeffs (x a))) :
    Writes s (fun a => coeffs (inverse (p a) (x a))) := BinaryResidue.Uniform.inverse_writer hn size pos hp hx

open BitEmit in
theorem h2ClockedIteration {A : Type} {s : A → List Bool} {n : A → Nat}
    (hn : Counts s n) (v : A → Nat → List Bool)
    (start : Writes s (fun a => v a 0))
    (step : Writes (fun z : Rows n => v z.1 z.2.val) (fun z => v z.1 (z.2.val+1)))
    (bound : ∀ a i, i < n a → (v a (i+1)).length ≤ (v a i).length) :
    Writes s (fun a => v a (n a)) := Writes.iterate hn v start step bound

open BitEmit in
theorem h2ClockedFoldRight {A : Type} {s : A → List Bool} {n : A → Nat} {V : A → Type}
    (hn : Counts s n) (enc : ∀ a, V a → List Bool)
    (width : ∀ a x y, (enc a x).length = (enc a y).length)
    (op : ∀ a, V a → V a → V a) (seed : ∀ a, V a) (f : ∀ a, Fin (n a) → V a)
    (init : Writes s (fun a => enc a (seed a)))
    (read : Writes (rowInput s n) (fun z => enc z.1 (f z.1 z.2)))
    (combine : ∀ (u : Rows n → List Bool) (x y : ∀ z : Rows n, V z.1),
      Writes u (fun z => s z.1) → Writes u (fun z => enc z.1 (x z)) →
      Writes u (fun z => enc z.1 (y z)) → Writes u (fun z => enc z.1 (op z.1 (x z) (y z)))) :
    Writes s (fun a => enc a ((List.ofFn (f a)).foldr (op a) (seed a))) := Writes.foldRight hn enc width op seed f init read combine

open BitEmit BinaryResidue BinaryResidue.Uniform LocalArithmetization
    LocalArithmetization.BinarySumCheckField RawParityWitnessVerifierTM in
theorem h2ResidueSum {A : Type} {s : A → List Bool} {n k : A → Nat}
    (hn : Counts s n) (hk : Counts s k)
    (f : ∀ a, Fin (k a) → Coefficients (n a))
    (hf : Writes (rowInput s k) (fun z => coeffs (f z.1 z.2))) :
    Writes s (fun a => coeffs (sumCodes (List.ofFn (f a)))) := BinaryResidue.Uniform.sum_codes_writer hn hk f hf

open BitEmit BinaryResidue BinaryResidue.Uniform LocalArithmetization
    LocalArithmetization.BinarySumCheckField RawParityWitnessVerifierTM in
theorem h2ResidueProduct {A : Type} {s : A → List Bool} {n k : A → Nat} {p : ∀ a, Coefficients (n a)}
    (hn : Counts s n) (size : Counts s (fun a => 2^n a)) (pos : ∀ a, 0 < n a)
    (hp : Writes s (fun a => coeffs (p a))) (hk : Counts s k)
    (f : ∀ a, Fin (k a) → Coefficients (n a))
    (hf : Writes (rowInput s k) (fun z => coeffs (f z.1 z.2))) :
    Writes s (fun a => coeffs (productCodes (p a) (List.ofFn (f a)))) := BinaryResidue.Uniform.product_codes_writer hn size pos hp hk f hf

open BitEmit BinaryResidue BinaryResidue.Uniform LocalArithmetization
    LocalArithmetization.BinarySumCheckField RawParityWitnessVerifierTM in
theorem h2ResidueInterpolation {A : Type} {s : A → List Bool} {n d : A → Nat}
    {p x : ∀ a, Coefficients (n a)}
    (hn : Counts s n) (size : Counts s (fun a => 2^n a)) (pos : ∀ a, 0 < n a)
    (hp : Writes s (fun a => coeffs (p a))) (hd : Counts s d)
    (nodes samples : ∀ a, Fin (d a+1) → Coefficients (n a))
    (hnodes : Writes (rowInput s (fun a => d a+1)) (fun z => coeffs (nodes z.1 z.2)))
    (hsamples : Writes (rowInput s (fun a => d a+1)) (fun z => coeffs (samples z.1 z.2)))
    (hx : Writes s (fun a => coeffs (x a))) :
    Writes s (fun a => coeffs (interpolateValue (p a) (nodes a) (samples a) (x a))) := BinaryResidue.Uniform.interpolation_writer hn size pos hp hd nodes samples hnodes hsamples hx

open BitEmit BinaryResidue BinaryResidue.Uniform LocalArithmetization
    LocalArithmetization.BinarySumCheckField RawParityWitnessVerifierTM in
theorem h2SelectedModulus {A : Type} {s : A → List Bool} {r d : A → Nat}
    (hr : Counts s r) (hd : Counts s d)
    (modulus : ∀ a, Coefficients (width (r a) (d a)))
    (chosen : ∀ a, checkerModulus (r a) (d a) = some (modulus a)) :
    Writes s (fun a => coeffs (modulus a)) := BinaryResidue.Uniform.selected_modulus hr hd modulus chosen

open BitEmit BinaryResidue BinaryResidue.Uniform LocalArithmetization
    LocalArithmetization.BinarySumCheckField RawParityWitnessVerifierTM in
theorem h2SelectedNodes {A : Type} {s : A → List Bool} {r d : A → Nat}
    (hr : Counts s r) (hd : Counts s d) :
    Writes (rowInput s (fun a => d a+1)) (fun z =>
      coeffs (selectNonzeroNodes (width (r z.1) (d z.1)) (d z.1) z.2)) := BinaryResidue.Uniform.selected_nodes hr hd

open BitEmit BinaryResidue BinaryResidue.Uniform LocalArithmetization
    LocalArithmetization.BinarySumCheckField RawParityWitnessVerifierTM in
theorem h2AffinePoint {A : Type} {s : A → List Bool} {h n : A → Nat} {p v : ∀ a, Coefficients (h a)}
    (hh : Counts s h) (size : Counts s (fun a => 2^h a)) (pos : ∀ a, 0 < h a)
    (hp : Writes s (fun a => coeffs (p a))) (x : ∀ a, Transcript (n a))
    (hx : Writes s (fun a => List.ofFn (x a))) (hv : Writes s (fun a => coeffs (v a)))
    (direction : ∀ a, Fin (n a) → Coefficients (h a))
    (hd : Writes (rowInput s n) (fun z => coeffs (direction z.1 z.2))) :
    Writes (rowInput s n) (fun z =>
      coeffs (affinePointCode (p z.1) (x z.1) (v z.1) (direction z.1) z.2)) := BinaryResidue.Uniform.affine_point hh size pos hp x hx hv direction hd

open BitEmit BinaryResidue BinaryResidue.Uniform LocalArithmetization
    LocalArithmetization.BinarySumCheckField RawParityWitnessVerifierTM in
theorem h2AffineOutput {A : Type} {s : A → List Bool} {h n : A → Nat} {p : ∀ a, Coefficients (h a)}
    (hh : Counts s h) (size : Counts s (fun a => 2^h a)) (pos : ∀ a, 0 < h a)
    (hp : Writes s (fun a => coeffs (p a))) (hd : Counts s (fun a => degreeBound (parityConstraints (n a))))
    (nodes : ∀ a, Fin (degreeBound (parityConstraints (n a)) + 1) → Coefficients (h a))
    (hnodes : Writes (rowInput s (fun a => degreeBound (parityConstraints (n a))+1))
      (fun z => coeffs (nodes z.1 z.2)))
    (answers : ∀ a, Transcript ((degreeBound (parityConstraints (n a)) + 1) * h a))
    (ha : Writes s (fun a => List.ofFn (answers a))) :
    Tests s (fun a => parityAffineOutput (n a) (p a) (nodes a) (answers a)) := BinaryResidue.Uniform.affine_output hh size pos hp hd nodes hnodes answers ha

open BitEmit BinaryResidue BinaryResidue.Uniform LocalArithmetization
    LocalArithmetization.BinarySumCheckField RawParityWitnessVerifierTM in
theorem h2LocalValueCode {A : Type} {s : A → List Bool} {h : A → Nat} {k : Nat} {p : ∀ a, Coefficients (h a)}
    (hh : Counts s h) (size : Counts s (fun a => 2^h a)) (pos : ∀ a, 0 < h a)
    (hp : Writes s (fun a => coeffs (p a))) (valid : A → (Fin k → Bool) → Bool)
    (hv : ∀ b, Tests s (fun a => valid a b)) (args : ∀ a, Fin k → Coefficients (h a))
    (ha : ∀ i, Writes s (fun a => coeffs (args a i))) :
    Writes s (fun a => coeffs (localValueCode (p a) (valid a) (args a))) := BinaryResidue.Uniform.local_writer hh size pos hp valid hv args ha

open BitEmit BinaryResidue BinaryResidue.Uniform LocalArithmetization
    LocalArithmetization.BinarySumCheckField RawParityWitnessVerifierTM in
theorem h2ConstraintDegree {A : Type} {s : A → List Bool} {cs : A → List Constraint}
    (hc : GateRows s cs) : Counts s (fun a => degreeBound (cs a)) := BinaryResidue.Uniform.GateRows.degree hc

open BitEmit BinaryResidue BinaryResidue.Uniform LocalArithmetization
    LocalArithmetization.BinarySumCheckField RawParityWitnessVerifierTM in
theorem h2RawQueryWriter {A : Type} {s : A → List Bool} {h w : A → Nat}
    {p : ∀ a, Coefficients (h a)} {cs : A → List Constraint} {history : ∀ a, List (Coefficients (h a))}
    (hw : Counts s w) (hh : Counts s h)
    (size : Counts s (fun a => 2^h a)) (pos : ∀ a, 0 < h a)
    (hp : Writes s (fun a => coeffs (p a))) (hist : Prefix s history)
    (gates : GateRows s cs) (i : ∀ a, Fin (h a)) (hi : Counts s (fun a => (i a).val)) :
    Writes s (fun a => rawResidueQuery (w a) (p a) (i a) (cs a) (history a)) := BinaryResidue.Uniform.raw_query_writer hw hh size pos hp hist gates i hi

open BitEmit BinaryResidue BinaryResidue.Uniform LocalArithmetization
    LocalArithmetization.BinarySumCheckField RawParityWitnessVerifierTM in
theorem h2ParityAffineQueries {A : Type} {s : A → List Bool} {h n : A → Nat} {p : ∀ a, Coefficients (h a)}
    (hn : Counts s n) (hh : Counts s h)
    (size : Counts s (fun a => 2^h a)) (pos : ∀ a, 0 < h a)
    (hp : Writes s (fun a => coeffs (p a))) (gates : GateRows s (fun a => parityConstraints (n a)))
    (nodes : ∀ a, Fin (degreeBound (parityConstraints (n a))+1) → Coefficients (h a))
    (hnodes : Writes (rowInput s (fun a => degreeBound (parityConstraints (n a))+1))
      (fun z => coeffs (nodes z.1 z.2)))
    (source : ∀ a, Transcript (n a)) (hx : Writes s (fun a => List.ofFn (source a)))
    (direction : ∀ a, Fin (n a) → Coefficients (h a))
    (hd : Writes (rowInput s n) (fun z => coeffs (direction z.1 z.2))) :
    Writes (rowInput s (fun a => (degreeBound (parityConstraints (n a))+1) * h a)) (fun z =>
      parityAffineQueries (n z.1) (p z.1) (nodes z.1) (source z.1) (direction z.1) z.2) := BinaryResidue.Uniform.parity_queries hn hh size pos hp gates nodes hnodes source hx direction hd

open BitEmit in
theorem h2ClockedState {A : Type} {s : A → List Bool} {m n : A → Nat}
    (hn : Counts s n) (hm : Counts s m) (v : A → Nat → List Bool)
    (start : Writes s (fun a => v a 0))
    (step : ∀ (u : Rows n → List Bool), Writes u (fun z => s z.1) →
      Counts u (fun z => z.2.val) → Writes u (fun z => v z.1 z.2.val) →
      Writes u (fun z => v z.1 (z.2.val+1)))
    (bound : ∀ a i, i ≤ n a → (v a i).length ≤ m a) :
    Writes s (fun a => v a (n a)) := Writes.boundedSteps hn hm v start step bound

open LocalArithmetization LocalArithmetization.BoundedFanInCompiler BinaryResidue.Uniform BitEmit ThresholdEncoding in
theorem h2UniformConstraints {A : Type} {s : A → List Bool} {n : A → Nat}
    (hn : Counts s n) (C : ∀ a, BooleanCircuit (n a))
    (hg : Counts s (fun a => (C a).gateCount)) (l : Nat) (small : ∀ a i, ((C a).gate i).size ≤ l)
    (gates : Writes (rowInput s (fun a => (C a).gateCount)) (fun z => encodeFormula ((C z.1).gate z.2)))
    (output : Counts s (fun a => (C a).output.val)) :
    GateRows s (fun a => (lowerCircuit (C a)).constraints) := LocalArithmetization.UniformLower.constraints hn C hg l small gates output

open RawParityWitnessVerifierTM BitEmit BinaryResidue.Uniform in
theorem h2ParityConstraintTable {A : Type} {s : A → List Bool} {n : A → Nat}
    (hn : Counts s n) :
    GateRows s (fun a => parityConstraints (n a)) := RawParityWitnessVerifierTM.parity_constraints_writer hn

open RawParityWitnessVerifierTM.UniformLine in
theorem h2AffineTimed : Timed := RawParityWitnessVerifierTM.UniformLine.timed

open BinaryResidue RawParityWitnessVerifierTM.UniformLine in
theorem h2AffinePackedCorrect (w : List Bool) (tape : Transcript (coins w.length)) :
    output w.length (fun j => wordCircuitParity (query w.length w.get tape j)) = wordCircuitParity w := RawParityWitnessVerifierTM.UniformLine.correct w tape

open BinaryResidue RawParityWitnessVerifierTM.UniformLine in
theorem h2AffinePackedMarginal {Tape Q : Type} [Fintype Tape] (n : Nat) (x y : Transcript n) (j : Fin (slots n))
    (observe : List Bool → Tape → Q) (event : Q → Prop) :
    eventCount (Transcript (coins n) × Tape) (fun s => event (observe (query n x s.1 j) s.2)) =
      eventCount (Transcript (coins n) × Tape) (fun s => event (observe (query n y s.1 j) s.2)) := RawParityWitnessVerifierTM.UniformLine.marginal n x y j observe event

open BitEmit BinaryResidue BinaryResidue.Uniform LocalArithmetization in
theorem h2ResidueTraceWriter {A : Type} {s : A → List Bool} {h : A → Nat}
    {p : ∀ a, Coefficients (h a)} {cs : A → List Constraint} {history : ∀ a, List (Coefficients (h a))}
    (hh : Counts s h) (size : Counts s (fun a => 2^h a)) (pos : ∀ a, 0 < h a)
    (hp : Writes s (fun a => coeffs (p a))) (gates : GateRows s cs) (hist : Prefix s history) :
    Writes s (fun a => coeffs (traceCode (p a) (cs a) (history a))) := BinaryResidue.Uniform.trace_writer hh size pos hp gates hist

open BinaryResidue BinaryResidue.Rounds LocalArithmetization in
theorem h2SumCheckBatchEq {h r : Nat} (modulus : Coefficients h) (cs : List Constraint)
    (nodes : Fin (degreeBound cs+1) → Coefficients h)
    (provide : List (Coefficients h) → Nat → Fin (degreeBound cs+1) → Coefficients h)
    (history : List (Coefficients h)) (tape : Fin r → Coefficients h) (claim : Coefficients h) :
    verify modulus cs nodes history tape (messages provide history tape) claim =
      passesSamples modulus cs nodes provide history tape claim := BinaryResidue.Rounds.verify_eq modulus cs nodes provide history tape claim

open BinaryResidue BinaryResidue.Rounds LocalArithmetization in
theorem h2SumCheckBatchOracle {h r : Nat} (p : Coefficients h) (cs : List Constraint)
    (nodes : Fin (degreeBound cs+1) → Coefficients h) (history : List (Coefficients h))
    (tape : Fin r → Coefficients h) (claim : Coefficients h) (candidate : List Bool → Bool) :
    verify p cs nodes history tape (answer (fun i j k =>
      candidate (question p cs nodes history tape i j k))) claim =
    passesSamples p cs nodes (fun prev remaining j =>
      queryResidueSample p cs (wordParityOracle candidate) prev remaining (nodes j)) history tape claim := BinaryResidue.Rounds.eval_batch p cs nodes history tape claim candidate

open BinaryResidue RawParityWitnessVerifierTM.UniformCheck in
theorem h2ProgramCheckComplete (w : List Bool) (candidate : List Bool → Bool)
    (honest : ∀ q, candidate q = wordCircuitParity q) (tape : Transcript (coins w.length)) :
    RawParityWitnessVerifierTM.UniformCheck.run w candidate tape = true := RawParityWitnessVerifierTM.UniformCheck.complete w candidate honest tape

open BinaryResidue RawParityWitnessVerifierTM.UniformCheck in
theorem h2ProgramCheckSound (w : List Bool) (candidate : List Bool → Bool)
    (wrong : candidate w ≠ wordCircuitParity w) :
    (∑ t : Transcript (coins w.length), uniformPrior _ t *
      ((indicator (RawParityWitnessVerifierTM.UniformCheck.run w candidate t = true) 1 : Nat) : ℝ)) ≤ 1 / 4 := RawParityWitnessVerifierTM.UniformCheck.sound w candidate wrong

theorem h2ProgramCheckTimed : RawParityWitnessVerifierTM.UniformCheck.Timed := RawParityWitnessVerifierTM.UniformCheck.timed

open BitEmit RawSATBatch in
theorem h2BatchTraceWriter {X : Type} {s w : X → List Bool} (A : PolynomialSATBatchDecision)
    (hw : Writes s w) (r : ∀ a, Transcript (A.coins.eval (w a).length))
    (hr : Writes s (fun a => List.ofFn (r a))) :
    Writes s (fun a => (A.batch (w a) (r a)).flatMap (fun u => SATQueryCertificate.frame u [])) ∧
    Counts s (fun a => (A.batch (w a) (r a)).length) := BitOracleReplay.Batch.batch_writer A hw r hr

open BitEmit RawSATBatch TodaExistential.Timed.PaddedBatch in
theorem h2PaddedSimulatorQuery {X : Type} {s w : X → List Bool} {n : X → Nat}
    (A : PolynomialSATBatchDecision) (hn : Counts s n) (hw : Writes s w)
    (r : ∀ a, Transcript (A.coins.eval (n a))) (hr : Writes s (fun a => List.ofFn (r a)))
    (i : ∀ a, Fin (slots A (n a))) (hi : Counts s (fun a => (i a).val)) :
    Writes s (fun a => TodaExistential.Timed.PaddedBatch.query A (n a) (w a) (r a) (i a)) := TodaExistential.Timed.PaddedBatch.query_writer A hn hw r hr i hi

open BitEmit RawSATBatch TodaExistential.Timed.PaddedBatch in
theorem h2PaddedSimulatorOutput {X : Type} {s w : X → List Bool} {n : X → Nat}
    (A : PolynomialSATBatchDecision) (hn : Counts s n) (hw : Writes s w)
    (r : ∀ a, Transcript (A.coins.eval (n a))) (hr : Writes s (fun a => List.ofFn (r a)))
    (bits : ∀ a, Transcript (slots A (n a))) (hb : Writes s (fun a => List.ofFn (bits a))) :
    Tests s (fun a => (simulator A (n a)).output (w a) (r a) (bits a)) := TodaExistential.Timed.PaddedBatch.simulator_writer A hn hw r hr bits hb

open BitEmit RawSATBatch in
theorem h2SATCertificateEval {X : Type} {s w : X → List Bool} {k : X → Nat}
    (hw : Writes s w) (x : ∀ a, Transcript (k a)) (hx : Writes s (fun a => List.ofFn (x a)))
    (le : ∀ a, (w a).length ≤ k a) :
    Tests s (fun a => (paddedCircuit (k a) (w a)).eval (x a)) := TodaExistential.Timed.SATPorts.padded_writer hw x hx le

open BitEmit RawSATBatch TodaExistential.Timed.PaddedBatch in
theorem h2AdviceSizeWriter {X : Type} {s : X → List Bool} {n : X → Nat}
    (A : PolynomialSATBatchDecision) (hn : Counts s n) :
    Counts s (fun a => rowBits A (n a)) ∧ Counts s (fun a => evidenceBits A (n a)) := TodaExistential.Timed.PaddedBatch.advice_size_writer A hn

open RawSATBatch TodaExistential.Timed.PaddedBatch in
theorem h2AdviceRowExact (A : PolynomialSATBatchDecision) (n : Nat) (selected : SelectedAdvice A n) :
    ∃ row, ∀ (x : Transcript n) guess,
      (∃ ev, Uniform.verifyBits A n x row guess ev = true) ↔
        guess = BinaryResidue.wordCircuitParity (List.ofFn x) := TodaExistential.Timed.PaddedBatch.Uniform.correct A n selected

open RawSATBatch TodaExistential.Timed.PaddedBatch in
theorem h2AdviceVerifier (A : PolynomialSATBatchDecision) : Uniform.RowClock A := TodaExistential.Timed.PaddedBatch.Uniform.timed A

open TodaExistential.Timed in
theorem h2ParityTwoSidedAdvice (h : InBPPNPBatch BitOracleCount.parityLanguage) :
    TwoSidedAdvice BitOracleCount.parityLanguage := TodaExistential.Timed.PaddedBatch.Uniform.two_sided h

open TodaExistential.Timed in
theorem h2AdviceTableExact {P : AdviceTable} {L : List Bool → Prop}
    (ok : P.Correct L) (m : Nat) : ∃ a, P.Exact L m a := TodaExistential.Timed.AdviceTable.exists_exact ok m

open TodaExistential.Timed in
theorem h2AdviceTableStrong {P : AdviceTable} {L : List Bool → Prop} {m : Nat} {a : P.RowsAt m}
    (ok : P.Exact L m a) : OracleDecision.NoConflictingAnswers (P.check m a) := TodaExistential.Timed.AdviceTable.Exact.strong ok

open BinaryResidue TodaExistential.Timed RawParityWitnessVerifierTM.UniformCheck in
theorem h2CheckerLengthCap : ∃ p : Polynomial Nat, RawParityWitnessVerifierTM.UniformCheck.Covers p.eval := RawParityWitnessVerifierTM.UniformCheck.covers

open BinaryResidue TodaExistential.Timed RawParityWitnessVerifierTM.UniformCheck in
theorem h2CheckerWrongCount (w : List Bool) (candidate : List Bool → Bool)
    (wrong : candidate w ≠ wordCircuitParity w) :
    4 * eventCount (Transcript (coins w.length))
      (fun t => RawParityWitnessVerifierTM.UniformCheck.run w candidate t = true) ≤
      Fintype.card (Transcript (coins w.length)) := RawParityWitnessVerifierTM.UniformCheck.wrong_count w candidate wrong

open BinaryResidue TodaExistential.Timed RawParityWitnessVerifierTM.UniformCheck in
theorem h2CheckedPathError {P : AdviceTable} {m : Nat} {a : P.RowsAt m} {w : List Bool} {b : Bool}
    (strong : OracleDecision.NoConflictingAnswers (P.check m a))
    (start : ∃ y, P.check m a w b y = true) (wrong : b ≠ wordCircuitParity w) :
    4 * eventCount (Transcript (coins w.length)) (Pass P m a w b) ≤
      Fintype.card (Transcript (coins w.length)) := RawParityWitnessVerifierTM.UniformCheck.false_accepts strong start wrong

open BinaryResidue TodaExistential.Timed RawParityWitnessVerifierTM.UniformCheck in
theorem h2CheckedBlockIff (P : AdviceTable) (m : Nat) (w : List Bool) (b : Bool)
    (t : Transcript (publicBits P m w.length)) :
    Accepted P m w b t ↔ ∃ a, Survives P m a w b (AdaptiveSATBlocks.readTable t) := RawParityWitnessVerifierTM.UniformCheck.accepted_iff P m w b t

open BinaryResidue TodaExistential.Timed RawParityWitnessVerifierTM.UniformCheck in
theorem h2CheckedBlockTime (P : AdviceTable) (cap : Polynomial Nat) :
    MatrixClock P cap.eval := RawParityWitnessVerifierTM.UniformCheck.matrix_clock P cap

open BinaryResidue TodaExistential.Timed RawParityWitnessVerifierTM.UniformCheck in
theorem h2CheckedBlockPerfect {P : AdviceTable} {cap : Polynomial Nat}
    (ok : P.Correct BitOracleCount.parityLanguage) (good : RawParityWitnessVerifierTM.UniformCheck.Covers cap.eval)
    (w : List Bool) (t : Transcript (publicBits P (cap.eval w.length) w.length)) :
    Accepted P (cap.eval w.length) w (wordCircuitParity w) t := RawParityWitnessVerifierTM.UniformCheck.always_accepts ok good w t

open BinaryResidue TodaExistential.Timed RawParityWitnessVerifierTM.UniformCheck in
theorem h2CheckedBlockError (P : AdviceTable) (m : Nat) (w : List Bool) (b : Bool)
    (wrong : b ≠ wordCircuitParity w) :
    2^(P.length m + 2*w.length + 4) * eventCount (Transcript (publicBits P m w.length))
      (Accepted P m w b) ≤ Fintype.card (Transcript (publicBits P m w.length)) := RawParityWitnessVerifierTM.UniformCheck.matrix_error P m w b wrong

open BinaryResidue TodaExistential.Timed RawParityWitnessVerifierTM.UniformCheck in
theorem h2CheckedBlockCommonTape (h : InBPPNPBatch BitOracleCount.parityLanguage) :
    ∃ (P : AdviceTable) (cap : Polynomial Nat), P.Correct BitOracleCount.parityLanguage ∧
      RawParityWitnessVerifierTM.UniformCheck.Covers cap.eval ∧ MatrixClock P cap.eval ∧
    ∀ n, ∃ t : Transcript (publicBits P (cap.eval n) n),
    ∀ (w : List Bool) (e : w.length = n) (b : Bool),
      Accepted P (cap.eval n) w b (e.symm ▸ t) ↔ b = wordCircuitParity w := RawParityWitnessVerifierTM.UniformCheck.fixed_matrix h

open TodaExistential.Timed TodaExistential.Timed.PaddedBatch in
theorem h2PHUniformTable (S : Source) (P : AdviceTable) {L : List Bool → Prop}
    (hs : S.Reduces L) (ok : P.Correct BitOracleCount.parityLanguage) :
    S.Valid P L := TodaExistential.Timed.PaddedBatch.Source.valid S P hs ok

open TodaExistential.Timed in
theorem h2PHTwoSidedAdvice (h : InBPPNPBatch BitOracleCount.parityLanguage)
    {L : List Bool → Prop} (hl : InPH L) : TwoSidedAdvice L := PaddedBatch.Source.ph_advice h hl

open TodaExistential.Timed SATQueryCertificate in
theorem h2ShiftClock (G : Generator) (p : Polynomial Nat) : (ShiftBatch.reduce G p).Clocked := ShiftBatch.clocked G p

open TodaExistential.Timed in
theorem h2ShiftReduction {L O : List Bool → Prop} (h : RandomQuery.RandomReduction L O) :
    ∃ B : ShiftBatch, B.Clocked ∧ B.Both O L := ShiftBatch.of_random h

open TodaExistential.Timed in
theorem h2PHShiftBatch {L : List Bool → Prop} (hl : InPH L) :
    ∃ B : ShiftBatch, B.Clocked ∧ B.Both BitOracleCount.parityLanguage L := ShiftBatch.of_ph hl

open BitEmit TodaExistential.Timed in
theorem sigmaTwoPaddedTests {L : List Bool → Prop} {p q : Nat → Nat}
    (hp : Counts (id : List Bool → List Bool) (fun w => p w.length))
    (hq : Counts (id : List Bool → List Bool) (fun w => q w.length))
    (test : (w : List Bool) → Transcript (p w.length) → Transcript (q w.length) → Bool)
    (ht : ∀ {A : Type} {s : A → List Bool} (w : A → List Bool)
      (x : ∀ a, Transcript (p (w a).length)) (y : ∀ a, Transcript (q (w a).length)),
      Writes s w → Writes s (fun a => List.ofFn (x a)) → Writes s (fun a => List.ofFn (y a)) →
        Tests s (fun a => test (w a) (x a) (y a)))
    (h : ∀ w, L w ↔ ∃ x, ∀ y, test w x y = true) : InSigmaTwo L := UniformTwo.padded hp hq test ht h

open TodaExistential.Timed in
theorem h2ShiftQueryCap {B : ShiftBatch} (clock : B.Clocked) :
    ∃ cap : Polynomial Nat, B.permitted cap.eval := ShiftBatch.permitted_bound clock

open TodaExistential.Timed BitOracleTime in
theorem h2ShiftSimulation {P : AdviceTable} {B : ShiftBatch} {L O : List Bool → Prop}
    {cap : Nat → Nat} (red : B.Both O L) (fit : B.permitted cap)
    (ok : P.Correct O) (all : ShiftBatch.Covering P O) (w : List Bool) (b : Bool) :
    b = characteristic L w ↔ ∃ u, ∀ v, ShiftBatch.simulate P B cap b w u v = true := ShiftBatch.simulated red fit ok all w b

open TodaExistential.Timed in
theorem h2ShiftEliminate {P : AdviceTable} {B : ShiftBatch} {L O : List Bool → Prop}
    (clock : B.Clocked) (red : B.Both O L) (ok : P.Correct O) (all : ShiftBatch.Covering P O) :
    InSigmaTwo L ∧ InPiTwo L := ShiftBatch.two_sides clock red ok all

open TodaExistential.Timed PrefixSearch BitOracleCount in
theorem h2RestartFromCovering {P : AdviceTable} (h : InBPPNPBatch parityLanguage)
    (ok : P.Correct parityLanguage) (all : ShiftBatch.Covering P parityLanguage) :
    InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo ∧ InPiTwo = RestartSAT ∧
    RestartSAT = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP := ShiftBatch.restart h ok all

open TodaExistential.Timed BitOracleCount OracleDecision in
theorem h2SingleValuedCovering {P : AdviceTable} (ok : P.Correct parityLanguage)
    (single : ∀ m a, NoConflictingAnswers (P.check m a)) :
    ∃ R : AdviceTable, R.Correct parityLanguage ∧ ShiftBatch.Covering R parityLanguage := RawParityWitnessVerifierTM.UniformCheck.covering ok single

open TodaExistential.Timed PrefixSearch BitOracleCount OracleDecision in
theorem h2RestartFromSingleValued {P : AdviceTable} (h : InBPPNPBatch parityLanguage)
    (ok : P.Correct parityLanguage)
    (single : ∀ m a, NoConflictingAnswers (P.check m a)) :
    InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo ∧ InPiTwo = RestartSAT ∧
    RestartSAT = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP := RawParityWitnessVerifierTM.UniformCheck.restart_single h ok single

open RankTruncation BitOracleTime RawSATBatch TodaExistential.Timed in
theorem a3ExactBatch (c p : Polynomial Nat) (D : Family c.eval)
    (clock : Clocked D) (valid : Valid D)
    (bound : ∀ w t, ¬overflow D p.eval w t) :
    ∃ O, InNP O ∧ ∃ A : PolynomialSATBatchDecision,
      (∀ n, A.coins.eval n = c.eval n) ∧ ∀ w : List Bool,
      ∃ e : Transcript (A.coins.eval w.length) ≃ Transcript (c.eval w.length),
      ∀ t, (A.batch w t).length = p.eval w.length ∧
        A.output (characteristic O) w t = actual D w (e t) := RankTruncation.exact_batch c p D clock valid bound

open RankTruncation BitOracleTime RawSATBatch TodaExistential.Timed in
theorem a3ExactBatchBPP (c p : Polynomial Nat) (D : Family c.eval)
    (clock : Clocked D) (valid : Valid D)
    (bound : ∀ w t, ¬overflow D p.eval w t) {L : List Bool → Prop}
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length))) :
    InBPPNPBatch L := RankTruncation.exact_batch_bpp c p D clock valid bound err

open RankTruncation BitOracleTime RawSATBatch TodaExistential.Timed in
theorem a3TailBatch (c p : Polynomial Nat) (D : Family c.eval) (L : List Bool → Prop)
    (clock : Clocked D) (valid : Valid D)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length)))
    (tail : ∀ w : List Bool, 6 * eventCount (Transcript (c.eval w.length))
      (overflow D p.eval w) ≤ Fintype.card (Transcript (c.eval w.length))) :
    InBPPNPBatch L := RankTruncation.tail_batch c p D L clock valid err tail

open ProjectionBucket in
theorem p2ZeroBucket {n k m : Nat} {W : Type}
    (R : Transcript n → W → Prop)
    (hash : Transcript (k * n) → Transcript m) :
    ((power (projected R) k).filter fun x => hash x = fun _ => false).Nonempty ↔
      ∃ (rows : Fin k → Transcript n) (w : Fin k → W),
        (∀ i, R (rows i) (w i)) ∧ hash ((blocks k n).symm rows) = fun _ => false := ProjectionBucket.zeroBucket_nonempty_iff R hash

open ProjectionBucket Complexity Complexity.ApproximateCounting Complexity.ApproximateCounting.Relative in
theorem p2RelativeError {n : Nat} {W : Type}
    (R : Transcript n → W → Prop) (p f : Nat) (hp : 0 < p) :
    2^f * eventCount (Transcript (seedWidth n p f)) (fun s =>
      ¬ IsRelativeApproximation p (projected R).card (hashingEstimate p f (projected R) s)) ≤
      Fintype.card (Transcript (seedWidth n p f)) := ProjectionBucket.projected_error R p f hp

open RankTruncation BitOracleTime TodaExistential.Timed in
theorem a3FirstBatch (c k p : Polynomial Nat) (D : Family c.eval) (L : List Bool → Prop)
    (clock : Clocked D) (valid : Valid D)
    (ok : ∀ w t, ¬overflow D p.eval w t → actual D w t = characteristic L w)
    (enough : ∀ w : List Bool, Fintype.card (Transcript (c.eval w.length)) ≤
      k.eval w.length * eventCount _ (fun t => ¬overflow D p.eval w t)) :
    InBPPNPBatch L := RankTruncation.first_batch c k p D L clock valid ok enough

open Complexity in
theorem p2NonemptyLower {n m s : Nat}
    (h : PairwiseIndependentHash n m s)
    (S : Finset (BitString n)) (t : BitString m) :
    let a := (S.card : ℚ) / 2 ^ m
    a / (1 + a) ≤ eventProb (h.nonemptyCellEvent S t) := ProjectionBucket.mean_div_one_add_le_prob h S t

open ProjectionBucket BitEmit TodaExistential.Timed BitOracleTime in
theorem p3ExclusiveBatch (n p l : Polynomial Nat)
    (R : (w : List Bool) → Bool → Transcript (n.eval w.length) → Transcript (l.eval w.length) → Prop)
    (check : ∀ {X : Type} {t : X → List Bool} (w : X → List Bool) (b : X → Bool)
      (x : ∀ i, Transcript (n.eval (w i).length)) (y : ∀ i, Transcript (l.eval (w i).length)),
      Writes t w → Tests t b → Writes t (fun i => List.ofFn (x i)) →
      Writes t (fun i => List.ofFn (y i)) → Checks t (fun i => R (w i) (b i) (x i) (y i)))
    (L : List Bool → Prop) (cut : Nat)
    (gap : ∀ w : List Bool, cut ≤ w.length →
      let b := characteristic L w
      let a := projected (R w b)
      let z := projected (R w (!b))
      0 < p.eval w.length ∧ (a ∪ z).Nonempty ∧
        p.eval w.length * z.card + 4 * (a ∪ z).card ≤ p.eval w.length * a.card) :
    InBPPNPBatch L := ProjectionBucket.exclusive_batch n p l R check L cut gap

open ProjectionBucket BitEmit TodaExistential.Timed BitOracleTime in
theorem p3RatioBatch (n p l : Polynomial Nat)
    (R : (w : List Bool) → Bool → Transcript (n.eval w.length) → Transcript (l.eval w.length) → Prop)
    (check : ∀ {X : Type} {t : X → List Bool} (w : X → List Bool) (b : X → Bool)
      (x : ∀ i, Transcript (n.eval (w i).length)) (y : ∀ i, Transcript (l.eval (w i).length)),
      Writes t w → Tests t b → Writes t (fun i => List.ofFn (x i)) →
      Writes t (fun i => List.ofFn (y i)) → Checks t (fun i => R (w i) (b i) (x i) (y i)))
    (L : List Bool → Prop) (cut : Nat)
    (gap : ∀ w : List Bool, cut ≤ w.length →
      let b := characteristic L w
      let a := projected (R w b)
      let z := projected (R w (!b))
      0 < p.eval w.length ∧ a.Nonempty ∧
        (p.eval w.length+1)*z.card ≤ p.eval w.length*a.card) :
    InBPPNPBatch L := ProjectionBucket.ratio_batch n p l R check L cut gap

open ProjectionBucket Complexity.ApproximateCounting.Relative in
theorem p2SeedBudget (n p f : Nat) :
    let d := 8*p*n
    let q := (d+4)*(12*(d+2+f)+1)
    probes n p f = q ∧ seedWidth n p f ≤ q*((d+3)*(d+1)) := ProjectionBucket.seed_budget n p f

open ProjectionBucket Complexity.ApproximateCounting.Relative Complexity in
theorem p2ExactZero {n p f : Nat} (S : Finset (BitString n))
    (s : BitString (seedWidth n p f)) (hp : 0 < p) :
    hashingEstimate p f S s = 0 ↔ S = ∅ := ProjectionBucket.estimate_zero S s hp

open ProjectionBucket BitEmit in
theorem p2UniformProjectionCounter (n p l f : Polynomial Nat) (pos : ∀ i, 0 < p.eval i)
    (R : (w : List Bool) → Transcript (n.eval w.length) → Transcript (l.eval w.length) → Prop)
    (check : ∀ {X : Type} {t : X → List Bool} (w : X → List Bool)
      (x : ∀ i, Transcript (n.eval (w i).length)) (y : ∀ i, Transcript (l.eval (w i).length)),
      Writes t w → Writes t (fun i => List.ofFn (x i)) →
      Writes t (fun i => List.ofFn (y i)) → Checks t (fun i => R (w i) (x i) (y i))) :
    Counter n p f (fun w => projected (R w)) := ProjectionBucket.count_projection n p l f pos R check

open ScoreBatch BitOracleTime RawSATBatch TodaExistential.Timed BitEmit in
theorem p1SeparatedBatch {c n l : Polynomial Nat} (D : Family c n l) (L : List Bool → Prop)
    (k : Polynomial Nat) (h : Clocked D) (pos : ∀ i, 0 < k.eval i)
    (gap : ∀ w : List Bool,
      let b := characteristic L w
      Fintype.card (Transcript (c.eval w.length)) +
        k.eval w.length * eventCount _ (fun t => (D w t).separates (!b)) ≤
        k.eval w.length * eventCount _ (fun t => (D w t).separates b)) :
    InBPPNPBatch L := ScoreBatch.separated_batch D L k h pos gap

open ScoreBatch BitOracleTime RawSATBatch TodaExistential.Timed BitEmit in
theorem p1CanonicalBatch {c n l : Polynomial Nat} (D : Family c n l) (L : List Bool → Prop)
    (k : Polynomial Nat) (h : Clocked D) (pos : ∀ i, 0 < k.eval i)
    (canonical : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (best : ∀ w t, (D w t).maximum (canonical w t))
    (gap : ∀ w : List Bool,
      let b := characteristic L w
      Fintype.card (Transcript (c.eval w.length)) +
        k.eval w.length * eventCount _ (fun t => canonical w t ≠ b) ≤
        k.eval w.length * eventCount _ (fun t => canonical w t = b ∧ (D w t).separates b)) :
    InBPPNPBatch L := ScoreBatch.canonical_batch D L k h pos canonical best gap

open ScoreBatch BitOracleTime RawSATBatch TodaExistential.Timed BitEmit in
theorem p1GridBatch {c n l : Polynomial Nat} (D : Family c n l) (k bits : Polynomial Nat)
    (pos : ∀ i, 0 < k.eval i)
    (grid : ∀ w t i, (D w t).cut i = ((2*k.eval w.length+1)^i.val - 1) / (2*k.eval w.length)^i.val)
    (fit : ∀ w t y, (D w t).score y < 2^bits.eval w.length)
    (machine : ∀ {X : Type} {s : X → List Bool} (w : X → List Bool)
      (t : ∀ x, Transcript (c.eval (w x).length)) (y : ∀ x, Transcript (l.eval (w x).length)),
      Writes s w → Writes s (fun x => List.ofFn (t x)) → Writes s (fun x => List.ofFn (y x)) →
      Checks s (fun x => (D (w x) (t x)).certified (y x)) ∧
      Writes s (fun x => List.ofFn (fun j : Fin (bits.eval (w x).length) => ((D (w x) (t x)).score (y x)).testBit j.val)) ∧
      Tests s (fun x => (D (w x) (t x)).out (y x)))
    (size : ∀ i, 2 * k.eval i * bits.eval i ≤ n.eval i)
    (L : List Bool → Prop) (canonical : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (margin : ∀ w t, let I := D w t
                     ∃ y bad, I.certified y ∧ I.score y + 1 < 2^bits.eval w.length ∧
                       (∀ x, I.certified x → I.out x ≠ canonical w t → I.score x < bad) ∧
                       k.eval w.length * bad + (I.score y+1) ≤ k.eval w.length * (I.score y+1))
    (err : ∀ w : List Bool, 3 * eventCount _ (fun t => canonical w t ≠ characteristic L w) ≤
      Fintype.card (Transcript (c.eval w.length))) :
    ∃ O, InNP O ∧ ∃ A : PolynomialSATBatchDecision,
      (∀ w : List Bool, ∃ e : Transcript (A.coins.eval w.length) ≃ Transcript (c.eval w.length),
        ∀ t, (A.batch w t).length = n.eval w.length * 3 ∧
          A.output (characteristic O) w t = canonical w (e t)) ∧
      ∀ w : List Bool, 3 * eventCount _ (fun t => A.output (characteristic O) w t ≠ characteristic L w)
        ≤ Fintype.card (Transcript (A.coins.eval w.length)) := ScoreBatch.grid_batch D k bits pos grid fit machine size L canonical margin err

open ScoreBatch BitOracleTime RawSATBatch TodaExistential.Timed BitEmit in
theorem p1VectorBatch {u c n l : Polynomial Nat} (D : VectorFamily u c n l)
    (h : VectorClocked D) :
    ∃ O, InNP O ∧ ∃ ask post,
      WordBatch c (fun i => u.eval i * (n.eval i * 3)) ask post ∧
      ∀ w t, post w t (fun i => characteristic O (ask w t i)) =
        vectorWord (fun j => (D w j t).replies) := ScoreBatch.vector_batch D h

open RankTruncation RankTruncation.Vector RawSATBatch BitOracleTime TodaExistential.Timed in
theorem a3ExactVector (c d p : Polynomial Nat) (D : Positions c d → Program)
    (clock : Uniform (input c d) D)
    (valid : ∀ z, (D z).Valid)
    (bound : ∀ z, ¬(D z).reaches (p.eval z.1.1.length + 1)) :
    WordBatch c (fun n => d.eval n * p.eval n) (ask c d p) (finish c d p D) ∧
    ∃ O, InNP O ∧ ∀ w t,
      finish c d p D w t (fun i => characteristic O (ask c d p w t i)) =
        List.ofFn fun i : Fin (d.eval w.length) => (D ⟨⟨w,t⟩,i⟩).answer := RankTruncation.Vector.exact_vector c d p D clock valid bound

open Baseline BitEmit in
theorem baselinePublicCoin {n l : Polynomial Nat}
    (R : (w : List Bool) → Bool → Transcript (n.eval w.length) → Transcript (l.eval w.length) → Prop)
    (clock : Clocked R) (truth : List Bool → Bool)
    (k : Polynomial Nat) (cut : List Bool → Nat) (a : List Bool → ℝ)
    (hc : Counts id cut) (pos : ∀ i, 0 < k.eval i)
    (threshold : ∀ w : List Bool, ∀ j : Nat, cut w ≤ j ↔
      a w * ((3*(k.eval w.length)^2 : Nat) : ℝ) ≤ (j : ℝ))
    (high : ∀ w : List Bool, a w + 1 / ((k.eval w.length : Nat) : ℝ) ≤ rate (R w (truth w)))
    (low : ∀ w : List Bool, rate (R w (!(truth w))) ≤ a w - 1 / ((k.eval w.length : Nat) : ℝ)) :
    PublicCoin truth := Baseline.clocked_two_sided R clock truth k cut a hc pos threshold high low

open Baseline BitEmit in
theorem baselineAdvisedCoin {n l : Polynomial Nat}
    (R : (w : List Bool) → Bool → Transcript (n.eval w.length) → Transcript (l.eval w.length) → Prop)
    (clock : Clocked R) (truth : List Bool → Bool) (k : Polynomial Nat)
    (cut : Nat → Nat) (a : Nat → ℝ) (pos : ∀ i, 0 < k.eval i)
    (bounded : ∀ i, cut i ≤ 3*(k.eval i)^2)
    (threshold : ∀ i j : Nat, cut i ≤ j ↔ a i * ((3*(k.eval i)^2 : Nat) : ℝ) ≤ (j : ℝ))
    (high : ∀ w : List Bool, a w.length + 1 / ((k.eval w.length : Nat) : ℝ) ≤ rate (R w (truth w)))
    (low : ∀ w : List Bool, rate (R w (!(truth w))) ≤ a w.length - 1 / ((k.eval w.length : Nat) : ℝ)) :
    AdvisedCoin truth := Baseline.advised_two_sided R clock truth k cut a pos bounded threshold high low

open RankTruncation in
theorem c4WeightBits {n : Nat} {G : SignedDAG n} {w : Fin n → Nat}
    (hw : WeightEquation G w) : total w < 2^n := weight_width hw

open ScoreMachine RankTruncation RawSATBatch TodaExistential.Timed BitOracleTime in
theorem c4ScoreBatch {c m : Polynomial Nat} {D : Family c.eval} (g : Output c m D)
    (p : Polynomial Nat) (clock : Clocked D) (out : OutputClock g) (valid : Valid D)
    (bound : ∀ w t, total (pathWeight (D w t).graph) ≤ p.eval w.length) :
    ∃ O, InNP O ∧ ∃ ask post,
      WordBatch c (size p m) ask post ∧
      ∀ w t, post w t (fun i => characteristic O (ask w t i)) =
        List.ofFn (g w t (run (D w t).system)) := ScoreMachine.compile g p clock out valid bound

open ScoreMachine RankTruncation RawSATBatch TodaExistential.Timed BitOracleTime in
theorem c4CappedBatch {c m : Polynomial Nat} {D : Family c.eval} (g : Output c m D)
    (p : Polynomial Nat) (clock : Clocked D) (out : OutputClock g) (valid : Valid D) :
    ∃ O, InNP O ∧ ∃ ask post,
      WordBatch c (size p m) ask post ∧
      ∀ w t, post w t (fun i => characteristic O (ask w t i)) =
        if total (pathWeight (D w t).graph) ≤ p.eval w.length then
          true :: List.ofFn (g w t (run (D w t).system)) else [false] := ScoreMachine.capped g p clock out valid

open RankTruncation BitOracleTime TodaExistential.Timed BitOracleCount in
theorem a3EventualTail {c : Polynomial Nat} (D : Family c.eval) (L : List Bool → Prop)
    (clock : Clocked D) (valid : Valid D)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length)))
    (p : Polynomial Nat) (cut : Nat)
    (tail : ∀ w : List Bool, cut ≤ w.length → 6 * eventCount (Transcript (c.eval w.length))
      (overflow D p.eval w) ≤ Fintype.card (Transcript (c.eval w.length))) :
    InBPPNPBatch L := RankTruncation.eventual_tail D L clock valid err p cut tail

open RankTruncation BitOracleTime TodaExistential.Timed BitOracleCount in
theorem a3FrequentOverflow {c : Polynomial Nat} (D : Family c.eval) (L : List Bool → Prop)
    (clock : Clocked D) (valid : Valid D)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length)))
    (hard : ¬InBPPNPBatch L) (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (overflow D p.eval w) := RankTruncation.frequent_overflow D L clock valid err hard p cut

open RankTruncation BitOracleTime TodaExistential.Timed BitOracleCount in
theorem a3FrequentGlobal {c : Polynomial Nat} (D : Family c.eval) (L : List Bool → Prop)
    (clock : Clocked D) (valid : Valid D)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length)))
    (hard : ¬InBPPNPBatch L) (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (fun t =>
        RankAtLeast (D w t).graph (D w t).output (topSystem (D w t).q) (p.eval w.length+1)) := RankTruncation.frequent_global D L clock valid err hard p cut

open RankTruncation BitOracleTime TodaExistential.Timed BitOracleCount in
theorem h2ParityOverflowFromBPPSeparation {c : Polynomial Nat} (D : Family c.eval) (clock : Clocked D) (valid : Valid D)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic parityLanguage w) ≤ Fintype.card (Transcript (c.eval w.length)))
    (sep : InPH ≠ InBPPNP) (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (overflow D p.eval w) := RankTruncation.parity_overflow D clock valid err sep p cut

open RankTruncation.OracleMachine RankTruncation TodaExistential.Timed RawSATBatch BitOracleTime SATQueryCertificate in
theorem ordinaryNPCompiler {A : Type} (s : A → List Bool) (M : A → OracleMachine)
    {L : List Bool → Prop} (np : InNP L) (T : Timed s M) :
    ∃ (S : Generator) (width : A → Nat), Uniform s (fun a => (M a).compile S (width a)) ∧
      ∀ a, ((M a).compile S (width a)).system = (M a).system L := RankTruncation.OracleMachine.uniform s M np T

open RankTruncation.OracleMachine RankTruncation TodaExistential.Timed RawSATBatch BitOracleTime BitEmit in
theorem ordinaryRankThreshold {A : Type} {s : A → List Bool} {M : A → OracleMachine}
    {O : List Bool → Prop} (np : InNP O) (clock : Timed s M)
    (valid : ∀ a, Respects (M a).graph ((M a).system O)) {r : A → Nat} (hr : Counts s r) :
    ∃ L, InNP L ∧ ∀ a, L (s a) ↔ (M a).reaches O (r a) := RankTruncation.OracleMachine.threshold np clock valid hr

open RankTruncation.OracleMachine RankTruncation TodaExistential.Timed RawSATBatch BitOracleTime in
theorem ordinaryExactBatch (c p : Polynomial Nat) (M : Inputs c.eval) {O : List Bool → Prop}
    (np : InNP O) (clock : Clock M) (valid : RespectsGraph M O)
    (bound : ∀ w t, ¬(M w t).reaches O (p.eval w.length+1)) :
    ∃ L, InNP L ∧ ∃ A : PolynomialSATBatchDecision,
      (∀ n, A.coins.eval n = c.eval n) ∧ ∀ w : List Bool,
      ∃ e : Transcript (A.coins.eval w.length) ≃ Transcript (c.eval w.length),
      ∀ t, (A.batch w t).length = p.eval w.length ∧
        A.output (characteristic L) w t = (M w (e t)).answer O := RankTruncation.OracleMachine.exact_batch c p M np clock valid bound

open RankTruncation.OracleMachine RankTruncation TodaExistential.Timed RawSATBatch BitOracleTime in
theorem ordinaryTailBatch (c p : Polynomial Nat) (M : Inputs c.eval) {O : List Bool → Prop}
    (np : InNP O) (clock : Clock M) (valid : RespectsGraph M O)
    (L : List Bool → Prop)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => (M w t).answer O ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length)))
    (tail : ∀ w : List Bool, 6 * eventCount (Transcript (c.eval w.length))
      (fun t => (M w t).reaches O (p.eval w.length+1)) ≤ Fintype.card (Transcript (c.eval w.length))) :
    InBPPNPBatch L := RankTruncation.OracleMachine.tail_batch c p M np clock valid L err tail

open RankTruncation.OracleMachine RankTruncation TodaExistential.Timed RawSATBatch BitOracleTime RankTruncation.Vector SignedTree BitEmit in
theorem c4AncestorBatch (c d p : Polynomial Nat) (M : Positions c d → OracleMachine)
    (O : List Bool → Prop) (np : InNP O) (clock : OracleMachine.Timed (input c d) M)
    (valid : ∀ z, Respects (M z).graph ((M z).system O))
    (J : ∀ z, Transcript (M z).q) (mask : Writes (input c d) (fun z => List.ofFn (J z)))
    (reads : ∀ z v w, (∀ i, J z i = true → v i = w i) → (M z).output v = (M z).output w)
    (budget : ∀ z, Ancestor.cost (M z).graph (fun i =>
      @decide (∃ j, J z j = true ∧ Reaches (M z).graph i j) (Classical.propDecidable _))
      ≤ p.eval z.1.1.length) :
    ∃ L, InNP L ∧ ∃ post, WordBatch c (fun n => d.eval n * p.eval n) (ask c d p) post ∧
      ∀ w t, post w t (fun i => characteristic L (ask c d p w t i)) =
        List.ofFn fun i : Fin (d.eval w.length) => (M ⟨⟨w,t⟩,i⟩).answer O := RankTruncation.Vector.oracle_projected c d p M O np clock valid J mask reads budget

open Ancestor in
theorem c4AncestorInvariant {n m : Nat} {G : SignedDAG n} {H : SignedDAG m}
    {A : Transcript n} {B : Transcript m} {e : Kept A ≃ Kept B}
    (h : Matches G H A B e) : cost G A = cost H B := Ancestor.invariant h

open AntichainCost in
theorem a4AntichainUpdate {n : Nat} {i : Fin n} (G : SignedDAG n) (cmp : History i → History i → Bool)
    (correct : ∀ x y, cmp x y = true ↔ LocalLE G i x y)
    (p : History i) (xs : List (History i)) (hm : Minimal G xs) :
    Minimal G (update cmp p xs).1 ∧
    (∀ q, Covers G (update cmp p xs).1 q ↔ Covers G xs q ∨ LocalLE G i p q) ∧
    (update cmp p xs).2 ≤ 2 * xs.length ∧
    (Covers G xs p → update cmp p xs = (xs, (lookup cmp p xs).2)) := AntichainCost.update_spec G cmp correct p xs hm

open AntichainCost in
theorem a4AntichainBitCost {n : Nat} {i : Fin n} (G : SignedDAG n) 
    [DecidablePred (G.pos i)] [DecidablePred (G.neg i)]
    (js : List (Parent G i)) (all : ∀ j, j ∈ js) (nd : js.Nodup)
    (p : History i) (xs : List (History i)) (hm : Minimal G xs) :
    (4 * js.length) * (lookup (compareParents G js) p xs).2 ≤
      4 * Fintype.card (Parent G i) * xs.length ∧
    (4 * js.length) * (update (compareParents G js) p xs).2 ≤
      4 * Fintype.card (Parent G i) * (2 * xs.length) := AntichainCost.bit_tests G js all nd p xs hm

open ActivationChoice in
theorem a4BestIndex {n : Nat} (x : Transcript n) (score : Fin n → Nat) :
    let r := scan x score (List.finRange n)
    r.visits = n ∧ (r.index = none ↔ ∀ i, x i ≠ false) ∧
    (∀ i, r.index = some i → x i = false ∧ r.value = score i ∧
      ∀ j, x j = false → score j ≤ score i) := ActivationChoice.choose_spec x score

open RankTruncation.OracleMachine TodaExistential.Timed in
theorem rankClassBatch (L : List Bool → Prop) : Small L ↔ InBPPNPBatch L := RankTruncation.OracleMachine.small_iff L

open RankTruncation.OracleMachine TodaExistential.Timed in
theorem rankClassTail (L : List Bool → Prop) : SmallTail L ↔ InBPPNPBatch L := RankTruncation.OracleMachine.small_tail_iff L

open RankTruncation.OracleMachine TodaExistential.Timed in
theorem rankClassDeterministic (L : List Bool → Prop) : SmallDeterministic L ↔ DeterministicBatch L := RankTruncation.OracleMachine.deterministic_iff L

open ComponentGrid ComponentGrid.Memo in
theorem componentGridCost {I : Type} [DecidableEq I] [Fintype I] (g : (I → Bool) → Bool)
    (a : Point I) :
    Fintype.card (Cell a) = ∏ i, (a i + 1) ∧
    (solve g a).writes = ∏ i, (a i + 1) ∧
    (solve g a).reads = ∑ x : Cell a, (inputs x).card ∧
    (solve g a).reads ≤ (∏ i, (a i + 1)) * Fintype.card I := ComponentGrid.Memo.cost g a

open LinearSeparation in
theorem linearVersusExponential (L : Nat) (hl : 0 < L) :
    (∀ i, SignedTree.Reaches (graph L) i (Fin.last (2*L))) ∧
    2^L ≤ total (pathWeight (graph L)) ∧
    2^(2*L) ≤ ∑ i, 2 ^ Fintype.card (Parent (graph L) i) ∧
    ∃ a, IsRank (graph L) (fun x => x (Fin.last (2*L))) (topSystem _) a ∧
      a ≤ 16*L-11 := LinearSeparation.separation L hl

open EmptyIndependent in
theorem emptyIndependentThreshold {n : Nat} (H : Graph n) (k : Nat) :
    (∃ s, independent H s = true ∧ k ≤ s.card) ↔
    RankAtLeast (empty (n * 2)) (output H) (topSystem _) (2 * k) := EmptyIndependent.independent_iff H k

open EmptyIndependent in
theorem emptyIndependentRank {n : Nat} (H : Graph n) (s : Finset (Fin n)) (hs : independent H s)
    (best : ∀ t, independent H t = true → t.card ≤ s.card) :
    IsRank (empty (n * 2)) (output H) (topSystem _) (2 * s.card) := EmptyIndependent.exact_rank H s hs best

open RankTruncation.OracleMachine BitOracleTime TodaExistential.Timed in
theorem ordinaryFrequentRank {c : Polynomial Nat} (M : Inputs c.eval) (O L : List Bool → Prop)
    (np : InNP O) (clock : Clock M) (valid : RespectsGraph M O)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => (M w t).answer O ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length)))
    (hard : ¬InBPPNPBatch L) (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (fun t => (M w t).reaches O (p.eval w.length+1)) := RankTruncation.OracleMachine.frequent M O L np clock valid err hard p cut

open RankTruncation.OracleMachine BitOracleTime TodaExistential.Timed in
theorem ordinaryLargeGraph {c : Polynomial Nat} (M : Inputs c.eval) (O L : List Bool → Prop)
    (np : InNP O) (clock : Clock M) (valid : RespectsGraph M O)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => (M w t).answer O ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length)))
    (hard : ¬InBPPNPBatch L) (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ ∃ t,
      let B := M w t
      RankAtLeast B.graph B.output (topSystem B.q) (p.eval w.length+1) := RankTruncation.OracleMachine.large_graph M O L np clock valid err hard p cut

open EmptyIndependent TodaExistential.Timed in
theorem emptyIndependentNP :
    ∃ O, InNP O ∧ ∀ a : Instance, O (encode a) ↔
      RankAtLeast (empty (a.size * 2)) (output a.graph) (topSystem _) a.threshold := EmptyIndependent.threshold_np

open NegativeSharp TodaExistential.Timed in
theorem negativeRankSharpP (D : Output) (U : Uniform D) : InSharpP (flips D) := NegativeSharp.sharp D U

open NegativeSharp in
theorem negativeRankValue (D : Output) (w : List Bool) :
    IsRank (CompleteNegative (D.width w)) (D.eval w) (topSystem _) (flips D w) := NegativeSharp.rank D w

open ExactFamilies in
theorem positiveVertexRank {n : Nat} (G : SignedDAG n) (h : ∀ i j, ¬ G.neg i j) (r : Fin n) :
    IsRank G (fun x => x r) (topSystem _) 1 := ExactFamilies.positive G h r

open ExactFamilies in
theorem signedPathRank (n : Nat) (s : Nat → Bool) :
    IsRank (path n s) (fun x => x (Fin.last n)) (topSystem _) (2*negatives n s + 1) := ExactFamilies.signed_path n s

open ExactFamilies in
theorem negativeCompleteRank (n : Nat) :
    IsRank (CompleteNegative (n+1)) (fun x => x (Fin.last n)) (topSystem _) (2^(n+1)-1) := ExactFamilies.complete_rank n

open ExactFamilies in
theorem negativeCompleteWeight (n : Nat) : total (pathWeight (CompleteNegative n)) = 2^n-1 := ExactFamilies.complete_weight n

open ExactFamilies in
theorem negativeChainRankWeight (n : Nat) :
    IsRank (path n (fun _ => true)) (fun x => x (Fin.last n)) (topSystem _) (2*n+1) ∧
    total (pathWeight (path n (fun _ => true))) = (n+1)*(n+2)/2 := ExactFamilies.negative_path n

open NegativeSharp SATQueryCertificate TodaExistential.Timed BitOracleCount in
theorem negativeSharpMetric :
    InSharpP (flips NegativeRaw.D0) ∧
    ∀ f, InSharpP f → ∃ G : Generator, ∀ w,
      flips NegativeRaw.D0 (G.generate w) = 2 * f w ∧
      flips NegativeRaw.D0 (G.generate w) / 2 = f w := NegativeSharp.metric

open NegativeSharp SATQueryCertificate TodaExistential.Timed BitOracleCount in
theorem negativeMetricMachine (f : List Bool → Nat) (hf : InSharpP f) :
    ∃ G H : Generator, ∀ w,
      (BinaryResidue.readParityCircuit (G.generate w)).isSome = true ∧
      ∀ bits, decode bits = flips NegativeRaw.D0 (G.generate w) →
        decode (H.generate bits) = f w := NegativeSharp.metric_bits f hf

open NegativeSharp SATQueryCertificate TodaExistential.Timed BitOracleCount in
theorem negativeCircuitThreshold {w : List Bool} {q : Σ n, BooleanCircuit n}
    (h : BinaryResidue.readParityCircuit w = some q) (bits : List Bool) :
    threshold NegativeRaw.D0 (frame w bits) ↔
      RankAtLeast (CompleteNegative q.1) q.2.eval (topSystem q.1) (decode bits) := NegativeSharp.circuit_threshold h bits

open NegativeSharp SATQueryCertificate TodaExistential.Timed BitOracleCount in
theorem negativeThresholdPPComplete :
    InPP (threshold NegativeRaw.D0) ∧
    ∀ L, InPP L → ∃ G : Generator, ∀ w, L w ↔ threshold NegativeRaw.D0 (G.generate w) := NegativeSharp.complete

open EmptyIndependent.Raw TodaExistential.Timed in
theorem emptyRankRawNP : InNP language := EmptyIndependent.Raw.language_np

open EmptyIndependent.Raw in
theorem emptyRankRejectMalformed {bits : List Bool} (h : decode bits = none) : ¬ language bits := EmptyIndependent.Raw.reject_invalid h

open NegativeSharp in
theorem negativeRawRank {w : List Bool} {q : Σ n, BooleanCircuit n}
    (h : BinaryResidue.readParityCircuit w = some q) :
    IsRank (CompleteNegative q.1) q.2.eval (topSystem q.1) (flips NegativeRaw.D0 w) := NegativeSharp.exact_value h

open NegativeSharp in
theorem negativeInvalidZero {w : List Bool} (h : BinaryResidue.readParityCircuit w = none) :
    flips NegativeRaw.D0 w = 0 := NegativeSharp.invalid_value h

open EmptyRaw TodaExistential.Timed SATQueryCertificate in
theorem emptyCircuitNP : InNP language := EmptyRaw.language_np

open EmptyRaw TodaExistential.Timed SATQueryCertificate in
theorem emptyCircuitHard {L : List Bool → Prop} (np : InNP L) :
    ∃ R : Generator, ∀ w, language (R.generate w) ↔ L w := EmptyRaw.hard np

open EmptyIndependent EmptySearch in
theorem positiveCubeEquivalence {n k : Nat} {G : SignedDAG n} {g : Transcript n → Bool}
    (h : ∀ i j, ¬ G.neg i j) :
    RankAtLeast G g (topSystem _) k ↔ RankAtLeast (empty n) g (topSystem _) k := EmptySearch.positive_global h

open EmptyIndependent EmptySearch in
theorem emptyLogQueries {n : Nat} {F : System n} (hf : Respects (empty n) F) (g : Transcript n → Bool) :
    ((search n).trace (threshold g F)).length = n.log2+1 ∧
    IsRank (empty n) g F ((search n).eval (threshold g F)) := EmptySearch.recover hf g

open BitOracleReplay BitOracleTime in
theorem paddedNoAfterHalt (M : BitOracleTime.Machine) (O : List Bool → Prop)
    (input : List Bool) (n : Nat) (pre : List Bool) (b : Bool)
    (tail : List Bool) (eq : replies M O input n = pre ++ b :: tail)
    (halt : (replay M input pre).l = none) : b = false := BitOracleReplay.guarded_after_halt M O input n pre b tail eq halt

open BitOracleReplay BitOracleTime in
theorem paddedTraceExact (M : BitOracleTime.Machine) (O : List Bool → Prop)
    (input : List Bool) (n : Nat) {c : M.base.Cfg} {qs : List (List Bool)}
    (log : TraceWithin (M.step (characteristic O)) M.queryAt (initial M input) c n qs)
    (halt : c.l = none) :
    replay M input (replies M O input n) = c ∧ actualCalls M O input n = qs := BitOracleReplay.guarded_within M O input n log halt

open BitOracleReplay RankTruncation BitOracleTime RawSATBatch TodaExistential.Timed BitQuerySubstitution in
theorem compileAdaptiveHistory (M : BitOracleTime.Machine) {c p : Polynomial Nat} (G : Graphs c p) (O : List Bool → Prop)
    (np : InNP O) (signs : SignsClock G)
    (valid : ∀ w t, Respects (G w t) (guarded M O (beforeInput w t) (p.eval w.length))) :
    ∃ D : Family c.eval, Clocked D ∧ Valid D ∧ ∀ w t,
      (D w t).q = p.eval w.length ∧
      (∀ k, (D w t).reaches k ↔ RankAtLeast (G w t)
        (fun v => report M (replay M (beforeInput w t) (List.ofFn v)))
        (guarded M O (beforeInput w t) (p.eval w.length)) k) ∧
      ∀ b, Returns M (characteristic O) (beforeInput w t) [b] (p.eval w.length) →
        actual D w t = b := BitOracleReplay.compile_history M G O np signs valid

open BitOracleReplay RankTruncation BitOracleTime RawSATBatch TodaExistential.Timed BitQuerySubstitution in
theorem stepMachineRankBatch (M : BitOracleTime.Machine) {c p : Polynomial Nat} (G : Graphs c p) (O : List Bool → Prop)
    (np : InNP O) (signs : SignsClock G)
    (valid : ∀ w t, Respects (G w t) (guarded M O (beforeInput w t) (p.eval w.length)))
    (L : List Bool → Prop) (budget : Polynomial Nat)
    (out : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (ran : ∀ w t, Returns M (characteristic O) (beforeInput w t) [out w t] (p.eval w.length))
    (err : ∀ w : List Bool, 3 * eventCount _ (fun t => out w t ≠ characteristic L w) ≤
      Fintype.card (Transcript (c.eval w.length)))
    (tail : ∀ w : List Bool, 6 * eventCount (Transcript (c.eval w.length)) (fun t =>
      RankAtLeast (G w t) (fun v => report M (replay M (beforeInput w t) (List.ofFn v)))
        (guarded M O (beforeInput w t) (p.eval w.length)) (budget.eval w.length+1)) ≤
      Fintype.card (Transcript (c.eval w.length))) : InBPPNPBatch L := BitOracleReplay.bounded_rank_batch M G O np signs valid L budget out ran err tail

open BitOracleReplay RankTruncation BitOracleTime RawSATBatch TodaExistential.Timed BitQuerySubstitution in
theorem adaptiveHistoryRepresentation (L : List Bool → Prop) (h : InBPPNP L) :
    ∃ (c : Polynomial Nat) (D : Family c.eval), Clocked D ∧ Valid D ∧
      ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
        (fun t => actual D w t ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length)) := BitOracleReplay.adaptive_representation L h

open SignedUnary SATQueryCertificate TodaExistential.Timed in
theorem unarySignedComplete : InNP language ∧ ∀ L, InNP L →
    ∃ R : Generator, ∀ w, language (R.generate w) ↔ L w := SignedUnary.complete

open IndependentCircuit EmptyIndependent in
theorem independentCircuitEval {n : Nat} (H : Graph n) (x : Transcript (n*2)) :
    (compile H).eval x = output H x := IndependentCircuit.compile_eval H x

open IndependentCircuit EmptyIndependent in
theorem independentGateCount {n : Nat} (H : Graph n) : (compile H).gateCount = n*2+2 := IndependentCircuit.gate_count H

open IndependentCircuit EmptyIndependent in
theorem independentFormulaNodes {n : Nat} (H : Graph n) :
    (compile H).formulaNodes ≤ 9 * (n*2+1) + (3 + (n*2)*(n*2)*6) := IndependentCircuit.compile_nodes H

open EmptyIndependent SATQueryCertificate in
theorem independentReduction : ∃ G : Generator, ∀ w, Raw.language w ↔ EmptyRaw.language (G.generate w) := IndependentCircuit.reduce

open EmptyRaw BitOracleTime BitQuerySubstitution NegativeRaw ThresholdEncoding in
theorem emptyRankLogMachine :
    ∃ (M : Machine) (p : Polynomial Nat), ∀ w : List Bool, ∃ out qs,
      TracedReturns M (characteristic language) w out (p.eval w.length) qs ∧
      qs.length = rounds w ∧ out.length = rounds w ∧
      IsRank (EmptyIndependent.empty (D0.width w)) (D0.eval w) (topSystem _) (readNat out) := EmptyRaw.exact_machine

open EmptyRaw in
theorem emptyValueFPLogNP : Krentel.InFPLogNP exactBits := EmptyRaw.exactBits_mem

open EmptyRaw EmptyIndependent NegativeRaw ThresholdEncoding in
theorem emptyValueUniqueEncoding (w out : List Bool) :
    out = exactBits w ↔ out.length = rounds w ∧
      IsRank (empty (D0.width w)) (D0.eval w) (topSystem _) (readNat out) := EmptyRaw.exactBits_iff w out

open KrentelLayers EmptyIndependent in
theorem krentelLayerRank {k n : Nat} (V : Tests k n) :
    IsRank (empty (width k n)) (output V) (topSystem _) (2 * (sat V).card) := KrentelLayers.rank V

open BitEmit TodaExistential.Timed SATQueryCertificate in
theorem krentelParallelCount {k : List Bool → Nat} {K : List Bool → Prop}
    (np : InNP K) (hk : Counts id k) (u : ∀ w, Fin (k w) → List Bool)
    (hu : Writes (rowInput id k) (fun z => u z.1 z.2)) :
    ∃ G : Generator, ∀ w, BitOracleCount.decode (EmptyRaw.exactBits (G.generate w)) =
      2 * eventCount (Fin (k w)) (fun i => K (u w i)) := Krentel.count_queries np hk u hu

open Krentel in
theorem krentelMetricHard {f : List Bool → List Bool} (h : InFPLogNP f) :
    MetricReduction f EmptyRaw.exactBits := Krentel.hard h

open Krentel in
theorem emptyRankComplete : Complete EmptyRaw.exactBits := Krentel.empty_complete

open Krentel in
theorem positiveRankComplete (G : (w : List Bool) → SignedDAG (NegativeRaw.D0.width w))
    (signs : ∀ w i j, ¬(G w).neg i j) :
    ∃ f, Complete f ∧ ∀ w out, f w = out ↔ out.length = EmptyRaw.rounds w ∧
      IsRank (G w) (NegativeRaw.D0.eval w) (topSystem _) (ThresholdEncoding.readNat out) := Krentel.positive_complete G signs

open RandomCutSampling in
theorem q2FairApproximation {n a : Nat} {G : SignedDAG n} {g : Transcript n → Bool}
    (ha : IsRank G g (topSystem n) a) (rounds calls : Nat) {ε : ℝ} (he : 0 < ε) :
    let K := min a (balancedCapacity rounds calls - 1)
    let target : ℝ := if a = 0 then 1 else if (a-K)%2 = 0 then
      ((a-(a-K)/2 : Nat) : ℝ)/a else ((a+1-(a-K+1)/2 : Nat) : ℝ)/(a+1)
    ∃ width, ∃ plans : Transcript width → SystemBatchPlan G rounds calls, ∀ s,
      |prob (fun x => (plans x).eval s = g (run s.table)) - target| < ε := RandomCutSampling.q2 ha rounds calls he

open WitnessBreakpoint OracleDiagonal in
theorem q3BreakpointTruth (O : Oracle) (q b cut : Nat) :
    (query q b cut).truth O ↔ cut ≤ binaryValue (run (system O q b)) := WitnessBreakpoint.truth O q b cut

open WitnessBreakpoint OracleDiagonal in
theorem q3BreakpointCertificate (O : Oracle) (q b cut : Nat) :
    cut ≤ binaryValue (run (system O q b)) ↔
    ∃ (x : Transcript q) (z : Transcript (q*b)), accepts cut x (fun i => O (request x z i)) := WitnessBreakpoint.certificate O q b cut

open WitnessBreakpoint BitEmit in
theorem q3BreakpointRequests {A : Type} {s : A → List Bool} {m n : A → Nat}
    (hm : Counts s m) (hn : Counts s n)
    (x : ∀ a, Transcript (m a)) (z : ∀ a, Transcript (m a*n a))
    (hx : Writes s (fun a => List.ofFn (x a))) (hz : Writes s (fun a => List.ofFn (z a))) :
    Writes (rowInput s m) (fun a => request (x a.1) (z a.1) a.2) := WitnessBreakpoint.requests hm hn x z hx hz

open WitnessBreakpoint BitEmit in
theorem q3BreakpointVerifier {A : Type} {s : A → List Bool} {m : A → Nat}
    (hm : Counts s m) (cut x answers : ∀ a, Transcript (m a))
    (hc : Writes s (fun a => List.ofFn (cut a))) (hx : Writes s (fun a => List.ofFn (x a)))
    (ha : Writes s (fun a => List.ofFn (answers a))) :
    Checks s (fun a => accepts (binaryValue (cut a)) (x a) (answers a)) := WitnessBreakpoint.verifier hm cut x answers hc hx ha

open RankCutPlan BitEmit RankTruncation TodaExistential.Timed in
theorem q1UniformThresholdPlan {A : Type} {s : A → List Bool} {D : A → Program}
    (M : Uniform s D) (valid : ∀ x, (D x).Valid) :
    Tests s (fun x => (D x).bottom) ∧
    ∃ O, InNP O ∧
      (∀ x k, O (ThresholdEncoding.unary k ++ s x) ↔ (D x).reaches k) ∧
      ∀ a r m, a+1 ≤ balancedCapacity r m →
        ∃ (p : Plan a r m) (cut : Test a → Nat), realizes cut ∧
          ∀ x v, IsRank (D x).graph (D x).output (D x).system v → v ≤ a →
            (D x).answer = Bool.xor (D x).bottom (eval cut (reply O (s x)) p) := RankCutPlan.uniform_search M valid

open RandomCutSampling ProjectionBucket BitEmit in
theorem q2SampleWriter {X : Type} {s : X → List Bool} {b t d r : X → Nat}
    (hb : Counts s b) (ht : Counts s t)
    (hd : Writes s (fun a => lowBits (b a+1) (d a)))
    (size : ∀ a, d a + r a = 2 ^ b a) (pos : ∀ a, 0 < d a)
    (x : ∀ a, Transcript (t a * b a)) (hx : Writes s (fun a => List.ofFn (x a))) :
    Writes s (fun a => lowBits (b a)
      (sample (binaryBlock (size a)) ⟨0,pos a⟩ (t a) (x a)).val) := RandomCutSampling.sample_writer hb ht hd size pos x hx

open WitnessBreakpoint ProjectionBucket BitEmit in
theorem q3BreakpointClock {X : Type} {s : X → List Bool} {n : X → Nat}
    (hn : Counts s n) (r : X → Rotation)
    (ha : Writes s (fun x => lowBits (n x) (r x).a))
    (hm : Writes s (fun x => lowBits (n x) (r x).m))
    (hu : Writes s (fun x => lowBits (n x) (r x).u))
    (hd : Writes s (fun x => lowBits (n x) (r x).d))
    (fit : ∀ x, 2 * ((r x).a + 1) < 2 ^ n x)
    (j : X → Nat) (hj : Writes s (fun x => lowBits (n x) (j x)))
    (fj : ∀ x, j x < 2 ^ n x) :
    Writes s (fun x => lowBits (n x) (r x).count) ∧
    Writes s (fun x => lowBits (n x) ((r x).pick (j x))) ∧
    Tests s (fun x => (r x).prediction 0) := WitnessBreakpoint.breakpoint_clock hn r ha hm hu hd fit j hj fj

open WitnessBreakpoint in
theorem q3RotationCount (r : Rotation) :
    r.count = wordChanges (fun i : Fin (r.a+1) => r.prediction i.val) := WitnessBreakpoint.Rotation.count_eq r

open WitnessBreakpoint in
theorem q3RotationBudget (r : Rotation) :
    (r.m = r.a → r.count = r.a-r.d) ∧
    (r.m = r.a+1 → r.count ≤ r.a+1-r.d) := WitnessBreakpoint.Rotation.budget r

/-! ### A6 -/

open ComponentGrid ComponentGrid.Memo ComponentGrid.Runtime in
theorem componentGridMixedRadix {s : Nat} (a : Point (Fin s)) :
    0 < gridSize s a ∧
    (∀ c : Cell a, encodeCell a c < gridSize s a ∧ decodeCell a (encodeCell a c) = c) ∧
    (∀ k : Nat, k < gridSize s a → encodeCell a (decodeCell a k) = k) ∧
    decodeCell a 0 = (fun _ => 0) ∧
    decodeCell a (gridSize s a - 1) = last a ∧
    (∀ (x : Cell a) (i : Fin s), 0 < (x i).val →
      encodeCell a (prev x i) + stride a i = encodeCell a x ∧
      encodeCell a (prev x i) < encodeCell a x) :=
  mixedRadix_roundtrip a

open ComponentGrid ComponentGrid.Memo ComponentGrid.Runtime in
theorem componentGridBuildTable {s : Nat} (g : Transcript s → Bool) (a : Point (Fin s))
    {m : Nat} (hm : m ≤ gridSize s a) :
    buildTable g a m = (List.range m).map fun k => gridValue g (point (decodeCell a k)) :=
  buildTable_eq_map g a hm

open ComponentGrid ComponentGrid.Memo ComponentGrid.Runtime in
theorem componentGridExecuteCost {s : Nat} (g : Transcript s → Bool) (a : Point (Fin s)) :
    let st := execute g a
    st.table = solveTable g a ∧
    (∀ (k : Nat), k < gridSize s a →
      st.table[k]? = some (gridValue g (point (decodeCell a k)))) ∧
    solveValue g a = (solve g a).table (last a) ∧
    st.table.length = gridSize s a ∧
    st.writes = gridSize s a ∧
    st.decodes = gridSize s a ∧
    st.coordChecks = gridSize s a * s ∧
    st.reads = ∑ x : Cell a, (inputs x).card ∧
    st.reads = (solve g a).reads ∧
    st.reads ≤ gridSize s a * s ∧
    st.evals = st.reads + gridSize s a ∧
    st.evals ≤ gridSize s a * (s + 1) ∧
    (encodeTable st.table).length ≤ gridSize s a * (2 * totalBudget a + 1) ∧
    (encodeTable st.table).length ≤ gridSize s a * (2 * gridSize s a) :=
  execute_correct_and_cost g a

open ComponentGrid ComponentGrid.Memo ComponentGrid.Runtime BitEmit in
theorem componentGridVariableRuntime {X : Type} {inp : X → List Bool}
    (s : X → Nat) (a : ∀ x, Point (Fin (s x)))
    (g : ∀ x, Transcript (s x) → Bool)
    (hs : Counts inp s)
    (ha : Counts (rowInput inp s) (fun z => a z.1 z.2))
    (hsize : Counts inp (fun x => gridSize (s x) (a x)))
    (hg : OutputEvaluator inp s g) :
    Writes inp (fun x => encodeTable (buildTable (g x) (a x) (gridSize (s x) (a x)))) ∧
    Counts inp (fun x => gridValue (g x) (a x)) ∧
    Counts inp (fun x => (solve (g x) (a x)).table (last (a x))) ∧
    TimedCount inp (fun x => (solve (g x) (a x)).table (last (a x)))
      (fun x => (inp x).length) :=
  variable_runtime s a g hs ha hsize hg

open ComponentGrid ComponentGrid.Memo ComponentGrid.Runtime BitEmit in
theorem componentGridUniformRuntime {X : Type} {input : X → List Bool} {I : X → Runtime.Instance}
    (h : Uniform input I) :
    Writes input (fun x => encodeTable (solveTable (I x).output (I x).bound)) ∧
    Counts input (fun x => gridValue (I x).output (I x).bound) ∧
    Counts input (fun x => (solve (I x).output (I x).bound).table (last (I x).bound)) ∧
    TimedCount input
      (fun x => (solve (I x).output (I x).bound).table (last (I x).bound))
      (fun x => (input x).length) :=
  uniform_runtime h

open ComponentGrid ComponentGrid.Memo ComponentGrid.Runtime BitEmit in
theorem componentGridFixedRuntime {X : Type} {input : X → List Bool}
    (s : Nat) (a : X → Point (Fin s)) (g : X → Transcript s → Bool)
    (ha : ∀ i : Fin s, Counts input (fun x => a x i))
    (hg : OutputEvaluator input (fun _ => s) g) :
    Writes input (fun x => encodeTable (solveTable (g x) (a x))) ∧
    Counts input (fun x => (solve (g x) (a x)).table (last (a x))) ∧
    TimedCount input (fun x => (solve (g x) (a x)).table (last (a x)))
      (fun x => (input x).length) :=
  fixed_runtime s a g ha hg

open ComponentGrid ComponentGrid.Memo ComponentGrid.Runtime BitEmit SATQueryCertificate in
theorem componentGridFixedRankRuntime {X : Type} {input : X → List Bool}
    (s : Nat) (n : X → Fin s → Nat) (G : ∀ x (i : Fin s), SignedDAG (n x i))
    (vertex : ∀ x (i : Fin s), Fin (n x i))
    (a : X → Point (Fin s))
    (hrank : ∀ x i, IsRank (G x i) (fun t => t (vertex x i)) (topSystem (n x i)) (a x i))
    (ha : ∀ i : Fin s, Counts input (fun x => a x i))
    (g : X → Transcript s → Bool)
    (hg : OutputEvaluator input (fun _ => s) g) :
    ∃ M : Generator, ∀ x,
      M.generate (input x) =
        List.replicate ((solve (g x) (a x)).table (last (a x))) true ∧
      IsComponentRank (G x) (vertex x) (g x) (M.generate (input x)).length :=
  fixed_component_rank_runtime s n G vertex a hrank ha g hg

open ComponentGrid ComponentGrid.Memo ComponentGrid.Runtime BitEmit in
theorem componentGridPaddedRuntime {X : Type} {input : X → List Bool} {I : X → Runtime.Instance}
    (h : UniformRaw input I) :
    Writes (paddedInput input I)
      (fun x => encodeTable (solveTable (I x).output (I x).bound)) ∧
    Counts (paddedInput input I)
      (fun x => (solve (I x).output (I x).bound).table (last (I x).bound)) ∧
    TimedCount (paddedInput input I)
      (fun x => (solve (I x).output (I x).bound).table (last (I x).bound))
      (fun x => (input x).length + gridSize (I x).components (I x).bound) :=
  padded_runtime h

open ComponentGrid ComponentGrid.Memo ComponentGrid.Runtime SATQueryCertificate Turing in
theorem componentGridPaddedLayoutRankRuntime {X : Type} {input : X → List Bool}
    (I : X → Runtime.Instance) (h : UniformRaw input I)
    (n : ∀ x, Fin (I x).components → Nat) (N : X → Nat)
    (L : ∀ x, ComponentLayout (Fin (I x).components) (n x) (N x))
    (G : ∀ x (i : Fin (I x).components), SignedDAG (n x i))
    (vertex : ∀ x (i : Fin (I x).components), Fin (n x i))
    (hrank : ∀ x i,
      IsRank (G x i) (fun t => t (vertex x i)) (topSystem (n x i)) ((I x).bound i)) :
    ∃ (M : Generator) (P : Polynomial Nat), ∀ x,
      let r := (solve (I x).output (I x).bound).table (last (I x).bound)
      M.generate (paddedInput input I x) = List.replicate r true ∧
      IsRank ((L x).graph (G x)) ((L x).output (vertex x) (I x).output) (topSystem (N x)) r ∧
      Nonempty (TM2OutputsInTime M.machine
        (cast (congrArg List M.inputBool.symm) (paddedInput input I x))
        (some (cast (congrArg List M.outputBool.symm) (List.replicate r true)))
        (P.eval ((input x).length + gridSize (I x).components (I x).bound))) :=
  padded_layout_rank_runtime I h n N L G vertex hrank

open ComponentGrid ComponentGrid.Memo ComponentGrid.Runtime SATQueryCertificate in
theorem componentGridFixedEncodedRuntime (s : Nat) :
    let inp : Point (Fin s) × (Transcript s → Bool) → List Bool := fun p => encodeFixed p.1 p.2
    TimedCount inp
      (fun p => (solve p.2 p.1).table (last p.1))
      (fun p => totalBudget p.1) ∧
    ∃ M : Generator, ∀ (a : Point (Fin s)) (g : Transcript s → Bool),
      M.generate (encodeFixed a g) =
        List.replicate ((solve g a).table (last a)) true :=
  fixed_encoded_runtime s

/-! ### Q1 -/

section
open _root_.NPOracle.RankPlanGen
open RankTruncation RankCutPlan ThresholdEncoding SATQueryCertificate RawSATBatch BitEmit TodaExistential.Timed

theorem q1BalancedCapacitySucc (r m : Nat) :
    (batchSize (r + 1) m + 1) * balancedCapacity r (m - batchSize (r + 1) m) =
      balancedCapacity (r + 1) m := _root_.NPOracle.RankPlanGen.balancedCapacity_succ r m

theorem q1ScheduleSum (r m : Nat) : (schedule r m).sum = totalBudget r m := _root_.NPOracle.RankPlanGen.schedule_sum r m

theorem q1ScheduleProduct (r m : Nat) : ((schedule r m).map (· + 1)).prod = balancedCapacity r m := _root_.NPOracle.RankPlanGen.schedule_product r m

theorem q1FitsBudgetEq (len r m : Nat) :
    fitsBudget len r m = decide (len ≤ balancedCapacity r m) := _root_.NPOracle.RankPlanGen.fitsBudget_eq len r m

theorem q1BalancedCapacityClamp (a r m : Nat) (h : a + 1 ≤ balancedCapacity r m) :
    a + 1 ≤ balancedCapacity (min r (min m a)) (min m a) := _root_.NPOracle.RankPlanGen.balancedCapacity_clamp a r m h

theorem q1MinBudgetSpec {a r : Nat} (h : a = 0 ∨ 0 < r) :
    a + 1 ≤ balancedCapacity r (minBudget a r) ∧
    ∀ m, m < minBudget a r → balancedCapacity r m < a + 1 := _root_.NPOracle.RankPlanGen.minBudget_spec h

theorem q1MinBudgetExact {a r m : Nat} (h : a = 0 ∨ 0 < r) :
    a + 1 ≤ balancedCapacity r m ↔ minBudget a r ≤ m := _root_.NPOracle.RankPlanGen.minBudget_exact h

theorem q1RunExact (oracle : Nat → Bool) {a r m v : Nat}
    (hv : v ≤ a) (hcap : a + 1 ≤ balancedCapacity r m)
    (ho : ∀ c, c ≤ a + 1 → oracle c = decide (c ≤ v)) :
    (RankPlanGen.run oracle r (initState a r m)).lo = v ∧ (RankPlanGen.run oracle r (initState a r m)).len = 1 := _root_.NPOracle.RankPlanGen.run_exact oracle hv hcap ho

theorem q1CanonicalCutRealizes (a : Nat) : RankCutPlan.realizes (canonicalCut a) := _root_.NPOracle.RankPlanGen.canonicalCut_realizes a

theorem q1BuildPlanEval (a r m : Nat) (bottom : Bool) (oracle : Nat → Bool) :
    RankCutPlan.eval (canonicalCut a) oracle (buildPlan a r m bottom) =
      decideParity bottom (RankPlanGen.run oracle r (initState a r m)) := _root_.NPOracle.RankPlanGen.buildPlan_eval a r m bottom oracle

theorem q1BuildPlanParity (a r m : Nat) (bottom : Bool) (hcap : a + 1 ≤ balancedCapacity r m)
    (i : Fin (a + 1)) :
    (buildPlan a r m bottom).eval i = Bool.xor bottom (i.val % 2 == 1) := _root_.NPOracle.RankPlanGen.buildPlan_parity a r m bottom hcap i

end

section
open _root_.NPOracle.RankPlanGen
open RankTruncation RankCutPlan ThresholdEncoding SATQueryCertificate RawSATBatch BitEmit TodaExistential.Timed
variable {A : Type} {s : A → List Bool}

theorem q1ScheduleWriter :
    Writes (fun p : Nat × Nat => pairInput p.1 p.2)
      (fun p => encodeSchedule (schedule p.1 p.2)) := _root_.NPOracle.RankPlanGen.schedule_writer

theorem q1MinBudgetWriter :
    Counts (fun p : Nat × Nat => pairInput p.1 p.2) (fun p => minBudget p.1 p.2) := _root_.NPOracle.RankPlanGen.minBudget_writer

theorem q1FitsBudgetWriter :
    Tests (fun p : Nat × Nat × Nat => unary p.1 ++ unary p.2.1 ++ unary p.2.2)
      (fun p => fitsBudget p.1 p.2.1 p.2.2) := _root_.NPOracle.RankPlanGen.fitsBudget_writer

theorem q1CutWriter :
    Counts (fun q : Nat × Nat × Nat × Nat => cutInput q.1 q.2.1 q.2.2.1 q.2.2.2)
      (fun q => cut q.1 q.2.1 q.2.2.1 q.2.2.2) := _root_.NPOracle.RankPlanGen.cut_writer

theorem q1StepWriter :
    Writes (fun p : State × List Bool => stepInput p.1 p.2)
      (fun p => encodeState (p.1.step p.2)) := _root_.NPOracle.RankPlanGen.step_writer

theorem q1SlotQueryWriter :
    Writes
      (fun p : List Bool × Nat × Nat × Nat × List Bool × Nat × Nat =>
        slotInput p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
      (fun p =>
        thresholdQuery p.1
          ((runFlat p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1).cut p.2.2.2.2.2.2)) := _root_.NPOracle.RankPlanGen.slot_query_writer

theorem q1RoundBatchWriter :
    Writes
      (fun p : List Bool × Nat × Nat × Nat × List Bool × Nat =>
        roundInput p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (fun p =>
        (runFlat p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2).encodeBatch p.1) := _root_.NPOracle.RankPlanGen.round_batch_writer

theorem q1TraceParityWriter {X : Type} {inp : X → List Bool} {D : X → Program}
    (M : Uniform inp D) :
    Tests
      (fun p : X × Nat × Nat × Nat × List Bool =>
        traceInput (inp p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (fun p =>
        decideParity (D p.1).bottom
          (runFlat p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 p.2.2.1)) := _root_.NPOracle.RankPlanGen.trace_parity_writer M

end

section
open _root_.NPOracle.RankPlanGen
open RankTruncation RankCutPlan ThresholdEncoding SATQueryCertificate RawSATBatch BitEmit TodaExistential.Timed

theorem q1UniformBalancedPlan {A : Type} {inp : A → List Bool} {D : A → Program}
    {a r m : A → Nat}
    (M : Uniform inp D) (valid : ∀ x, (D x).Valid)
    (ha : Counts inp a) (hr : Counts inp r) (hm : Counts inp m)
    (hcap : ∀ x, a x + 1 ≤ balancedCapacity (r x) (m x)) :
    Counts inp (fun x => minBudget (a x) (r x)) ∧
    Writes inp (fun x => encodeSchedule (schedule (r x) (m x))) ∧
    Writes (fun p : (Nat × Nat) × A × List Bool =>
        unary p.1.2 ++ unary p.1.1 ++ frame (inp p.2.1) p.2.2)
      (fun p => thresholdQuery (inp p.2.1)
        ((runFlat (a p.2.1) (r p.2.1) (m p.2.1) p.2.2 p.1.1).cut p.1.2)) ∧
    Writes (fun p : Nat × A × List Bool => unary p.1 ++ frame (inp p.2.1) p.2.2)
      (fun p => (runFlat (a p.2.1) (r p.2.1) (m p.2.1) p.2.2 p.1).encodeBatch (inp p.2.1)) ∧
    Tests (fun p : A × List Bool => frame (inp p.1) p.2)
      (fun p => decideParity (D p.1).bottom (runFlat (a p.1) (r p.1) (m p.1) p.2 (r p.1))) ∧
    ∃ O, InNP O ∧
      (∀ x c, O (thresholdQuery (inp x) c) ↔ (D x).reaches c) ∧
      ∀ x,
        (schedule (r x) (m x)).length = r x ∧
        (schedule (r x) (m x)).sum = totalBudget (r x) (m x) ∧
        totalBudget (r x) (m x) ≤ m x ∧
        ((schedule (r x) (m x)).map (· + 1)).prod = balancedCapacity (r x) (m x) ∧
        RankCutPlan.realizes (canonicalCut (a x)) ∧
        (∀ (t : Fin (r x)) (j : Fin (roundBudget (r x) (m x) t.val)) (bits : List Bool),
          (runFlat (a x) (r x) (m x) bits t.val).cut j.val ≤ a x + 1) ∧
        ∀ v, IsRank (D x).graph (D x).output (D x).system v → v ≤ a x →
          let reply := RankCutPlan.reply O (inp x)
          let full := oracleTranscriptFlat (a x) (r x) (m x) reply
          (D x).answer = RankCutPlan.eval (canonicalCut (a x)) reply
            (buildPlan (a x) (r x) (m x) (D x).bottom) ∧
          (D x).answer = decideParity (D x).bottom
            (runFlat (a x) (r x) (m x) (List.ofFn full) (r x)) ∧
          ∀ t : Fin (r x),
            (runFlat (a x) (r x) (m x) (List.ofFn (oraclePast (a x) (r x) (m x) reply t.val)) t.val).cuts =
              (RankPlanGen.run reply t.val (initState (a x) (r x) (m x))).cuts := _root_.NPOracle.RankPlanGen.uniform_balanced_plan M valid ha hr hm hcap

theorem q1UniformOptimalBalancedPlan {A : Type} {inp : A → List Bool} {D : A → Program}
    {a r : A → Nat}
    (M : Uniform inp D) (valid : ∀ x, (D x).Valid)
    (ha : Counts inp a) (hr : Counts inp r)
    (hpos : ∀ x, a x = 0 ∨ 0 < r x) :
    let m := fun x => minBudget (a x) (r x)
    (∀ x, m x ≤ a x ∧ a x + 1 ≤ balancedCapacity (r x) (m x) ∧
      ∀ k, k < m x → balancedCapacity (r x) k < a x + 1) ∧
    Writes inp (fun x => encodeSchedule (schedule (r x) (m x))) ∧
    Writes (fun p : (Nat × Nat) × A × List Bool =>
        unary p.1.2 ++ unary p.1.1 ++ frame (inp p.2.1) p.2.2)
      (fun p => thresholdQuery (inp p.2.1)
        ((runFlat (a p.2.1) (r p.2.1) (m p.2.1) p.2.2 p.1.1).cut p.1.2)) ∧
    Writes (fun p : Nat × A × List Bool => unary p.1 ++ frame (inp p.2.1) p.2.2)
      (fun p => (runFlat (a p.2.1) (r p.2.1) (m p.2.1) p.2.2 p.1).encodeBatch (inp p.2.1)) ∧
    Tests (fun p : A × List Bool => frame (inp p.1) p.2)
      (fun p => decideParity (D p.1).bottom (runFlat (a p.1) (r p.1) (m p.1) p.2 (r p.1))) ∧
    ∃ O, InNP O ∧
      (∀ x c, O (thresholdQuery (inp x) c) ↔ (D x).reaches c) ∧
      ∀ x v, IsRank (D x).graph (D x).output (D x).system v → v ≤ a x →
        let reply := RankCutPlan.reply O (inp x)
        (D x).answer = RankCutPlan.eval (canonicalCut (a x)) reply
          (buildPlan (a x) (r x) (m x) (D x).bottom) ∧
        (D x).answer = decideParity (D x).bottom
          (runFlat (a x) (r x) (m x) (List.ofFn (oracleTranscriptFlat (a x) (r x) (m x) reply)) (r x)) := _root_.NPOracle.RankPlanGen.uniform_optimal_balanced_plan M valid ha hr hpos

end

section
open _root_.NPOracle.RankPlanCircuit
open Polynomial BoundedTM2 LayeredBooleanCircuit LocalArithmetization LocalArithmetization.BoundedFanInCompiler RankPlanGen RankTruncation RankCutPlan ThresholdEncoding SATQueryCertificate RawSATBatch BitEmit TodaExistential.Timed

theorem q1WordCircuitLowerEval {n width : Nat} (C : WordCircuit n width) (x : Transcript n) :
    C.lower.eval x = C.eval x := _root_.NPOracle.RankPlanCircuit.wordCircuit_lower_eval C x

theorem q1WordCircuitLowerGateCount {n width : Nat} (C : WordCircuit n width) :
    C.lower.gateCount ≤ 3 * C.formulaNodes := _root_.NPOracle.RankPlanCircuit.wordCircuit_lower_gateCount C

theorem q1BatchOracleCircuitLoweredEval {n r m : Nat} (C : BatchOracleCircuit n r m)
    (O : List Bool → Prop) (x : Transcript n) :
    C.lowered.eval O x = C.eval O x := _root_.NPOracle.RankPlanCircuit.batchOracleCircuit_lowered_eval C O x

theorem q1BatchOracleCircuitLoweredGates {n r m : Nat} (C : BatchOracleCircuit n r m) :
    C.lowered.totalGates = C.totalLoweredGates ∧ C.totalLoweredGates ≤ 3 * C.totalFormulaNodes := _root_.NPOracle.RankPlanCircuit.batchOracleCircuit_lowered_gates C

theorem q1GeneratorWordCircuitFamily (G : Generator) :
    ∃ (width : Nat → Nat) (C : (fixed : List Bool) → (n : Nat) → WordCircuit n (width (fixed.length + n)))
      (P : Polynomial Nat),
      (∀ fixed n,
        width (fixed.length + n) ≤ P.eval (fixed.length + n) ∧
        (C fixed n).gateCount ≤ P.eval (fixed.length + n) ∧
        (C fixed n).formulaNodes ≤ P.eval (fixed.length + n) ∧
        (C fixed n).lower.gateCount ≤ P.eval (fixed.length + n)) ∧
      (∀ fixed n (x : Transcript n),
        (C fixed n).eval x = G.generate (fixed ++ List.ofFn x) ∧
        (C fixed n).lower.eval x = G.generate (fixed ++ List.ofFn x)) ∧
      (∀ {B : Type} {s fixed : B → List Bool} {n : B → Nat},
        Writes s fixed → Counts s n →
        Writes s (fun b => (C (fixed b) (n b)).encode)) := _root_.NPOracle.RankPlanCircuit.generator_word_circuit_family G

theorem q1GeneratorBoolCircuitFamily (G : Generator) :
    ∃ (C : List Bool → (n : Nat) → BooleanCircuit n) (P : Polynomial Nat),
      (∀ fixed n,
        (C fixed n).gateCount ≤ P.eval (fixed.length + n) ∧
        (C fixed n).formulaNodes ≤ P.eval (fixed.length + n) ∧
        (lowerCircuit (C fixed n)).gateCount ≤ P.eval (fixed.length + n)) ∧
      (∀ fixed n (x : Transcript n) (b : Bool),
        G.generate (fixed ++ List.ofFn x) = [b] →
        (C fixed n).eval x = b ∧ (lowerCircuit (C fixed n)).toCircuit.eval x = b) ∧
      (∀ {B : Type} {s fixed : B → List Bool} {n : B → Nat},
        Writes s fixed → Counts s n →
        Writes s (fun b => ActualRankEncoding.encodeCircuit (C (fixed b) (n b)))) := _root_.NPOracle.RankPlanCircuit.generator_bool_circuit_family G

theorem q1ScheduleCircuitFamily :
    ∃ (width : Nat → Nat) (C : (n : Nat) → WordCircuit n (width n)) (P : Polynomial Nat),
      (∀ n, width n ≤ P.eval n ∧ (C n).gateCount ≤ P.eval n ∧
        (C n).formulaNodes ≤ P.eval n ∧ (C n).lower.gateCount ≤ P.eval n) ∧
      Writes (fun n : Nat => List.replicate n true) (fun n => (C n).encode) ∧
      ∀ r m,
        (C (pairInput r m).length).eval (pairInput r m).get = encodeSchedule (schedule r m) ∧
        (C (pairInput r m).length).lower.eval (pairInput r m).get = encodeSchedule (schedule r m) := _root_.NPOracle.RankPlanCircuit.schedule_circuit_family

theorem q1MinBudgetCircuitFamily :
    ∃ (width : Nat → Nat) (C : (n : Nat) → WordCircuit n (width n)) (P : Polynomial Nat),
      (∀ n, width n ≤ P.eval n ∧ (C n).gateCount ≤ P.eval n ∧
        (C n).formulaNodes ≤ P.eval n ∧ (C n).lower.gateCount ≤ P.eval n) ∧
      Writes (fun n : Nat => List.replicate n true) (fun n => (C n).encode) ∧
      ∀ a r,
        (C (pairInput a r).length).eval (pairInput a r).get = List.replicate (minBudget a r) true ∧
        (C (pairInput a r).length).lower.eval (pairInput a r).get = List.replicate (minBudget a r) true := _root_.NPOracle.RankPlanCircuit.minBudget_circuit_family

theorem q1FitsBudgetCircuitFamily :
    ∃ (C : (n : Nat) → BooleanCircuit n) (P : Polynomial Nat),
      (∀ n, (C n).gateCount ≤ P.eval n ∧ (C n).formulaNodes ≤ P.eval n ∧
        (lowerCircuit (C n)).gateCount ≤ P.eval n) ∧
      Writes (fun n : Nat => List.replicate n true) (fun n => ActualRankEncoding.encodeCircuit (C n)) ∧
      ∀ len r m,
        let w := unary len ++ unary r ++ unary m
        (C w.length).eval w.get = decide (len ≤ balancedCapacity r m) ∧
        (lowerCircuit (C w.length)).toCircuit.eval w.get = decide (len ≤ balancedCapacity r m) := _root_.NPOracle.RankPlanCircuit.fitsBudget_circuit_family

theorem q1CutCircuitFamily :
    ∃ (width : Nat → Nat) (C : (n : Nat) → WordCircuit n (width n)) (P : Polynomial Nat),
      (∀ n, width n ≤ P.eval n ∧ (C n).gateCount ≤ P.eval n ∧
        (C n).formulaNodes ≤ P.eval n ∧ (C n).lower.gateCount ≤ P.eval n) ∧
      Writes (fun n : Nat => List.replicate n true) (fun n => (C n).encode) ∧
      ∀ lo len k j,
        (C (cutInput lo len k j).length).eval (cutInput lo len k j).get =
          List.replicate (cut lo len k j) true ∧
        (C (cutInput lo len k j).length).lower.eval (cutInput lo len k j).get =
          List.replicate (cut lo len k j) true := _root_.NPOracle.RankPlanCircuit.cut_circuit_family

theorem q1StepCircuitFamily :
    ∃ (width : Nat → Nat) (C : (n : Nat) → WordCircuit n (width n)) (P : Polynomial Nat),
      (∀ n, width n ≤ P.eval n ∧ (C n).gateCount ≤ P.eval n ∧
        (C n).formulaNodes ≤ P.eval n ∧ (C n).lower.gateCount ≤ P.eval n) ∧
      Writes (fun n : Nat => List.replicate n true) (fun n => (C n).encode) ∧
      ∀ st answers,
        (C (stepInput st answers).length).eval (stepInput st answers).get =
          encodeState (st.step answers) ∧
        (C (stepInput st answers).length).lower.eval (stepInput st answers).get =
          encodeState (st.step answers) := _root_.NPOracle.RankPlanCircuit.step_circuit_family

theorem q1RoundBatchCircuitFamily :
    ∃ (width : Nat → Nat) (C : (n : Nat) → WordCircuit n (width n)) (P : Polynomial Nat),
      (∀ n, width n ≤ P.eval n ∧ (C n).gateCount ≤ P.eval n ∧
        (C n).formulaNodes ≤ P.eval n ∧ (C n).lower.gateCount ≤ P.eval n) ∧
      Writes (fun n : Nat => List.replicate n true) (fun n => (C n).encode) ∧
      ∀ word a r m bits t,
        let inp := roundInput word a r m bits t
        (C inp.length).eval inp.get = (runFlat a r m bits t).encodeBatch word ∧
        (C inp.length).lower.eval inp.get = (runFlat a r m bits t).encodeBatch word := _root_.NPOracle.RankPlanCircuit.round_batch_circuit_family

theorem q1SlotQueryCircuitFamily :
    ∃ (width : Nat → Nat) (C : (n : Nat) → WordCircuit n (width n)) (P : Polynomial Nat),
      (∀ n, width n ≤ P.eval n ∧ (C n).gateCount ≤ P.eval n ∧
        (C n).formulaNodes ≤ P.eval n ∧ (C n).lower.gateCount ≤ P.eval n) ∧
      Writes (fun n : Nat => List.replicate n true) (fun n => (C n).encode) ∧
      ∀ word a r m bits t j,
        let inp := slotInput word a r m bits t j
        (C inp.length).eval inp.get = thresholdQuery word ((runFlat a r m bits t).cut j) ∧
        (C inp.length).lower.eval inp.get = thresholdQuery word ((runFlat a r m bits t).cut j) := _root_.NPOracle.RankPlanCircuit.slot_query_circuit_family

theorem q1StateQueryCircuitFamily :
    ∃ (width : Nat → Nat) (C : (n : Nat) → WordCircuit n (width n)) (P : Polynomial Nat),
      (∀ n, width n ≤ P.eval n ∧ (C n).gateCount ≤ P.eval n ∧
        (C n).formulaNodes ≤ P.eval n ∧ (C n).lower.gateCount ≤ P.eval n) ∧
      Writes (fun n : Nat => List.replicate n true) (fun n => (C n).encode) ∧
      ∀ st j word,
        let inp := encodeState st ++ (unary j ++ word)
        (C inp.length).eval inp.get = thresholdQuery word (st.cut j) ∧
        (C inp.length).lower.eval inp.get = thresholdQuery word (st.cut j) := _root_.NPOracle.RankPlanCircuit.state_query_circuit_family

theorem q1TraceParityCircuitFamily {A : Type} {inp : A → List Bool} {D : A → Program}
    (M : Uniform inp D) :
    ∃ (C : (n : Nat) → BooleanCircuit n) (P : Polynomial Nat),
      (∀ n, (C n).gateCount ≤ P.eval n ∧ (C n).formulaNodes ≤ P.eval n ∧
        (lowerCircuit (C n)).gateCount ≤ P.eval n) ∧
      Writes (fun n : Nat => List.replicate n true) (fun n => ActualRankEncoding.encodeCircuit (C n)) ∧
      ∀ x a r m bits,
        let w := traceInput (inp x) a r m bits
        (C w.length).eval w.get = decideParity (D x).bottom (runFlat a r m bits r) ∧
        (lowerCircuit (C w.length)).toCircuit.eval w.get =
          decideParity (D x).bottom (runFlat a r m bits r) := _root_.NPOracle.RankPlanCircuit.trace_parity_circuit_family M

theorem q1BalancedBatchOracleCircuits {A : Type} {inp : A → List Bool} {D : A → Program}
    (M : Uniform inp D) (valid : ∀ x, (D x).Valid) :
    ∃ (O : List Bool → Prop)
      (C : (n a r m : Nat) → BatchOracleCircuit n r m)
      (P : Polynomial Nat),
      InNP O ∧
      (∀ x c, O (thresholdQuery (inp x) c) ↔ (D x).reaches c) ∧
      (∀ n a r m,
        (C n a r m).totalGates ≤ P.eval (n + a + r + m) ∧
        (C n a r m).totalFormulaNodes ≤ P.eval (n + a + r + m) ∧
        (C n a r m).totalLoweredGates ≤ P.eval (n + a + r + m) ∧
        ∀ (t : Fin r) (j : Fin (roundBudget r m t.val)),
          (C n a r m).width t j ≤ P.eval (n + a + r + m)) ∧
      Writes (fun p : Nat × Nat × Nat × Nat => quadInput p.1 p.2.1 p.2.2.1 p.2.2.2)
        (fun p => ActualRankEncoding.encodeCircuit (C p.1 p.2.1 p.2.2.1 p.2.2.2).output) ∧
      Writes
        (fun z : Σ p : Nat × Nat × Nat × Nat, Σ t : Fin p.2.2.1, Fin (roundBudget p.2.2.1 p.2.2.2 t.val) =>
          slotKeyInput z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2.1.val z.2.2.val)
        (fun z => ((C z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2).query z.2.1 z.2.2).encode) ∧
      (∀ n a r m (w : Transcript n) (t : Fin r) (j : Fin (roundBudget r m t.val))
          (past : Transcript (prefixBudget r m t.val)),
        ((C n a r m).query t j).eval (Fin.append w past) =
          thresholdQuery (List.ofFn w) ((runFlat a r m (List.ofFn past) t.val).cut j.val)) ∧
      (∀ x a r m v,
        a + 1 ≤ balancedCapacity r m →
        IsRank (D x).graph (D x).output (D x).system v →
        v ≤ a →
        (C (inp x).length a r m).eval O (inp x).get = (D x).answer ∧
        (C (inp x).length a r m).lowered.eval O (inp x).get = (D x).answer ∧
        (C (inp x).length a r m).trace O (inp x).get r =
          encodeTranscript (oracleTranscript a r m (RankCutPlan.reply O (inp x)))) := _root_.NPOracle.RankPlanCircuit.balanced_batch_oracle_circuits M valid

theorem q1PolyRankBudgetCircuits {A : Type} {inp : A → List Bool} {D : A → Program}
    {a r m : A → Nat}
    (M : Uniform inp D) (valid : ∀ x, (D x).Valid)
    (ha : Counts inp a) (hr : Counts inp r) (hm : Counts inp m)
    (hcap : ∀ x, a x + 1 ≤ balancedCapacity (r x) (m x)) :
    ∃ (O : List Bool → Prop)
      (C : (x : A) → BatchOracleCircuit (inp x).length (r x) (m x))
      (Q : Polynomial Nat),
      InNP O ∧
      (∀ x c, O (thresholdQuery (inp x) c) ↔ (D x).reaches c) ∧
      (∀ x,
        (C x).totalGates ≤ Q.eval (inp x).length ∧
        (C x).totalFormulaNodes ≤ Q.eval (inp x).length ∧
        (C x).totalLoweredGates ≤ Q.eval (inp x).length) ∧
      Writes inp (fun x => ActualRankEncoding.encodeCircuit (C x).output) ∧
      Writes
        (fun z : Σ x : A, Σ t : Fin (r x), Fin (roundBudget (r x) (m x) t.val) =>
          unary z.2.2.val ++ unary z.2.1.val ++ inp z.1)
        (fun z => ((C z.1).query z.2.1 z.2.2).encode) ∧
      ∀ x v, IsRank (D x).graph (D x).output (D x).system v → v ≤ a x →
        (C x).eval O (inp x).get = (D x).answer ∧
        (C x).lowered.eval O (inp x).get = (D x).answer := _root_.NPOracle.RankPlanCircuit.poly_rank_budget_circuits M valid ha hr hm hcap

theorem q1PolyOptimalRankBudgetCircuits {A : Type} {inp : A → List Bool} {D : A → Program}
    {a r : A → Nat}
    (M : Uniform inp D) (valid : ∀ x, (D x).Valid)
    (ha : Counts inp a) (hr : Counts inp r)
    (hpos : ∀ x, a x = 0 ∨ 0 < r x) :
    let m := fun x => minBudget (a x) (r x)
    (∀ x, m x ≤ a x ∧ a x + 1 ≤ balancedCapacity (r x) (m x) ∧
      ∀ k, k < m x → balancedCapacity (r x) k < a x + 1) ∧
    ∃ (O : List Bool → Prop)
      (C : (x : A) → BatchOracleCircuit (inp x).length (r x) (m x))
      (Q : Polynomial Nat),
      InNP O ∧
      (∀ x c, O (thresholdQuery (inp x) c) ↔ (D x).reaches c) ∧
      (∀ x,
        (C x).totalGates ≤ Q.eval (inp x).length ∧
        (C x).totalFormulaNodes ≤ Q.eval (inp x).length ∧
        (C x).totalLoweredGates ≤ Q.eval (inp x).length) ∧
      Writes inp (fun x => ActualRankEncoding.encodeCircuit (C x).output) ∧
      Writes
        (fun z : Σ x : A, Σ t : Fin (r x), Fin (roundBudget (r x) (m x) t.val) =>
          unary z.2.2.val ++ unary z.2.1.val ++ inp z.1)
        (fun z => ((C z.1).query z.2.1 z.2.2).encode) ∧
      ∀ x v, IsRank (D x).graph (D x).output (D x).system v → v ≤ a x →
        (C x).eval O (inp x).get = (D x).answer ∧
        (C x).lowered.eval O (inp x).get = (D x).answer := _root_.NPOracle.RankPlanCircuit.poly_optimal_rank_budget_circuits M valid ha hr hpos

theorem q1LengthIndexedOptimalCircuits {A : Type} {inp : A → List Bool} {D : A → Program}
    (M : Uniform inp D) (valid : ∀ x, (D x).Valid)
    (pa pr : Polynomial Nat) (hpos : ∀ n, pa.eval n = 0 ∨ 0 < pr.eval n) :
    let m := fun n => minBudget (pa.eval n) (pr.eval n)
    ∃ (O : List Bool → Prop)
      (C : (n : Nat) → BatchOracleCircuit n (pr.eval n) (m n))
      (Q : Polynomial Nat),
      InNP O ∧
      (∀ x c, O (thresholdQuery (inp x) c) ↔ (D x).reaches c) ∧
      (∀ n,
        (C n).totalGates ≤ Q.eval n ∧
        (C n).totalFormulaNodes ≤ Q.eval n ∧
        (C n).totalLoweredGates ≤ Q.eval n) ∧
      Writes (fun n : Nat => List.replicate n true)
        (fun n => ActualRankEncoding.encodeCircuit (C n).output) ∧
      Writes
        (fun z : Σ n : Nat, Σ t : Fin (pr.eval n), Fin (roundBudget (pr.eval n) (m n) t.val) =>
          unary z.2.2.val ++ unary z.2.1.val ++ List.replicate z.1 true)
        (fun z => ((C z.1).query z.2.1 z.2.2).encode) ∧
      ∀ x v, IsRank (D x).graph (D x).output (D x).system v → v ≤ pa.eval (inp x).length →
        (C (inp x).length).eval O (inp x).get = (D x).answer ∧
        (C (inp x).length).lowered.eval O (inp x).get = (D x).answer := _root_.NPOracle.RankPlanCircuit.length_indexed_optimal_circuits M valid pa pr hpos

end

/-! ### Q2Q3 -/

open MultiRoundSim BitOracleTime in
theorem multiRoundCompileMachine {A State : Type} {s : A → List Bool} {P : Protocol A State}
    (hP : P.Clocked s) :
    ∃ (M : Machine) (clock : Polynomial Nat), P.Simulates M clock s :=
  MultiRoundSim.compile_machine hP

open MultiRoundSim BitEmit ProjectionBucket WitnessBreakpoint in
theorem multiRoundBreakpointClocked {A : Type} (rounds calls : A → Nat) (rot : A → Rotation)
    (query : A → Nat → List Bool) (offset : A → Bool) {s : A → List Bool} {n : A → Nat}
    (hn : Counts s n) (hr : Counts s rounds) (hm : Counts s calls)
    (hrotA : Writes s (fun a => lowBits (n a) (rot a).a))
    (hrotM : Writes s (fun a => lowBits (n a) (rot a).m))
    (hrotU : Writes s (fun a => lowBits (n a) (rot a).u))
    (hrotD : Writes s (fun a => lowBits (n a) (rot a).d))
    (fit : ∀ a, 2 * ((rot a).a + 1) < 2 ^ n a)
    (hq : Writes
      (fun z : { p : A × Nat // 1 ≤ p.2 ∧ p.2 ≤ (rot p.1).a } =>
        SATQueryCertificate.frame (s z.val.1) (lowBits (n z.val.1) z.val.2))
      (fun z => query z.val.1 z.val.2))
    (hoff : Tests s offset) :
    (breakpointProtocol rounds calls rot query offset).Clocked s :=
  MultiRoundSim.breakpointProtocol_clocked rounds calls rot query offset
    hn hr hm hrotA hrotM hrotU hrotD fit hq hoff

open Q2Simulator MultiRoundSim BitOracleTime BitEmit RankTruncation RandomCutSampling
  TodaExistential.Timed in
theorem q2SimulatorMachine {A : Type} {s : A → List Bool} {D : A → Program} {a r m t : A → Nat}
    (M : Uniform s D) (valid : ∀ x, (D x).Valid)
    (ha : Counts s a) (hr : Counts s r) (hm : Counts s m) (ht : Counts s t) :
    ∃ (O : List Bool → Prop) (TM : Machine) (clock : Polynomial Nat),
      InNP O ∧
      (∀ x k, O (ThresholdEncoding.unary k ++ s x) ↔ (D x).reaches k) ∧
      (protocol s D a r m t).Simulates TM clock (encodeInput s) ∧
      (∀ x coins,
        ((protocol s D a r m t).batches (characteristic O) ⟨x, coins⟩).length = r x ∧
        (protocol s D a r m t).totalQueries (characteristic O) ⟨x, coins⟩ ≤ m x ∧
        ∀ w ∈ ((protocol s D a r m t).batches (characteristic O) ⟨x, coins⟩).flatten,
          ∃ k, 1 ≤ k ∧ k ≤ a x ∧ w = ThresholdEncoding.unary k ++ s x) ∧
      (∀ x v, IsRank (D x).graph (D x).output (D x).system v → v ≤ a x →
        |prob (fun coins : Transcript (coinWidth (a x) (r x) (m x) (t x)) =>
            (protocol s D a r m t).eval (characteristic O) ⟨x, coins⟩ = (D x).answer) -
            optimalSuccess (a x) (budgetK (a x) (r x) (m x))| ≤ (1 / 2 : ℝ) ^ (t x)) :=
  Q2Simulator.simulator_machine M valid ha hr hm ht

open Q2Simulator MultiRoundSim BitOracleTime BitEmit RankTruncation RandomCutSampling
  TodaExistential.Timed in
theorem q2SimulatorMachineInstanceClock {A : Type} {s : A → List Bool} {D : A → Program}
    {a r m t : A → Nat} (M : Uniform s D) (valid : ∀ x, (D x).Valid)
    (ha : Counts s a) (hr : Counts s r) (hm : Counts s m) (ht : Counts s t) :
    ∃ (O : List Bool → Prop) (TM : Machine) (clock : Polynomial Nat),
      InNP O ∧
      (∀ x k, O (ThresholdEncoding.unary k ++ s x) ↔ (D x).reaches k) ∧
      (∀ x coins, ∃ c,
        TraceWithin (TM.step (characteristic O)) TM.queryAt
          (Turing.initList TM.base ((encodeInput s ⟨x, coins⟩).map TM.inputAlphabet.symm)) c
          (clock.eval (s x).length)
          ((protocol s D a r m t).batches (characteristic O) ⟨x, coins⟩).flatten ∧
        c.l = none ∧
        (c.stk TM.base.k₁).map TM.outputAlphabet =
          [(protocol s D a r m t).eval (characteristic O) ⟨x, coins⟩]) ∧
      (∀ x coins,
        ((protocol s D a r m t).batches (characteristic O) ⟨x, coins⟩).length = r x ∧
        (protocol s D a r m t).totalQueries (characteristic O) ⟨x, coins⟩ ≤ m x) ∧
      (∀ x v, IsRank (D x).graph (D x).output (D x).system v → v ≤ a x →
        optimalSuccess (a x) (budgetK (a x) (r x) (m x)) - (1 / 2 : ℝ) ^ (t x) ≤
          prob (fun coins : Transcript (coinWidth (a x) (r x) (m x) (t x)) =>
            (protocol s D a r m t).eval (characteristic O) ⟨x, coins⟩ = (D x).answer)) :=
  Q2Simulator.simulator_machine_instance_clock M valid ha hr hm ht

open Q3Simulator MultiRoundSim BitOracleTime RandomCutSampling WitnessBreakpoint in
theorem q3SimulatorMachine :
    ∃ (TM : Machine) (clock : Polynomial Nat) (V : Machine) (vClock : Polynomial Nat),
      protocol.Simulates TM clock encodeInput ∧
      verifierProtocol.Simulates V vClock encodeVerifierInput ∧
      (∀ (O : OracleDiagonal.Oracle) {q : Nat} (w : Nat) (cut : Transcript q),
        (thresholdLanguage O (encodeQuery w cut) ↔ (query q w (binaryValue cut)).truth O) ∧
        (thresholdLanguage O (encodeQuery w cut) ↔
          ∃ (x : Transcript q) (z : Transcript (q * w)),
            verifierProtocol.eval O ⟨q, w, cut, x, z⟩ = true)) ∧
      (∀ (O : OracleDiagonal.Oracle) (q w r m t : Nat),
        let H := thresholdLanguage O
        let OH := characteristic H
        let a := maxRank q
        let K := budgetK q r m
        let rem := 2 ^ q - rotPeriod a K
        (∀ coins : Transcript (t * q),
          let z : Input := ⟨q, w, r, m, t, coins⟩
          (protocol.batches OH z).length = r ∧
          protocol.totalQueries OH z ≤ m ∧
          ∀ word ∈ (protocol.batches OH z).flatten,
            ∃ cut : Transcript q, word = encodeQuery w cut ∧ 1 ≤ binaryValue cut ∧
              (H word ↔ (query q w (binaryValue cut)).truth O)) ∧
        |prob (fun coins : Transcript (t * q) =>
            protocol.eval OH ⟨q, w, r, m, t, coins⟩ = lastBit q (run (system O q w))) -
            optimalSuccess a K| ≤ ((rem : ℝ) / (2 : ℝ) ^ q) ^ t ∧
        ((rem : ℝ) / (2 : ℝ) ^ q) ^ t ≤ (1 / 2 : ℝ) ^ t ∧
        rem = if q = 0 ∨ (a - K) % 2 ≠ 0 then 0 else 1) :=
  Q3Simulator.simulator_machine

/-! ### H2 -/

section
open _root_.NPOracle.H2Lowness
open Polynomial BitOracleTime BitOracleReplay BitEmit SATQueryCertificate RawSATBatch OracleDecision TodaExistential.Timed BitOracleCount BinaryResidue RawParityWitnessVerifierTM
open BitQuerySubstitution (Returns TracedReturns)
open AdaptiveSATBlocks (readPair readTable)

theorem h2CoveringLowSigmaTwo {O : List Bool → Prop} {P : AdviceTable}
    (ok : P.Correct O) (all : ShiftBatch.Covering P O) : LowForSigmaTwo O := _root_.NPOracle.H2Lowness.covering_low_sigma_two ok all

theorem h2AmToPerfect {L : List Bool → Prop} (h : InAM L) : InAMPerfect L := _root_.NPOracle.H2Lowness.am_to_perfect h

theorem h2AmPerfectToAm {L : List Bool → Prop} (h : InAMPerfect L) : InAM L := _root_.NPOracle.H2Lowness.am_perfect_to_am h

theorem h2AmInterCoamPerfect {L : List Bool → Prop} (h : InAMInterCoAM L) :
    InAMInterCoAMPerfect L := _root_.NPOracle.H2Lowness.am_inter_coam_perfect h

theorem h2AmInterCoamLowSigmaTwo {O : List Bool → Prop} (h : InAMInterCoAM O) :
    LowForSigmaTwo O := _root_.NPOracle.H2Lowness.am_inter_coam_low_sigma_two h

theorem h2ShiftBatchToSigmaTwoOracle {O L : List Bool → Prop} {B : ShiftBatch}
    (clock : B.Clocked) (both : B.Both O L) : InSigmaTwoOracle O L := _root_.NPOracle.H2Lowness.shift_batch_to_sigma_two_oracle clock both

theorem h2PhInSigmaTwoOracleParity {L : List Bool → Prop} (hl : InPH L) :
    InSigmaTwoOracle parityLanguage L := _root_.NPOracle.H2Lowness.ph_in_sigma_two_oracle_parity hl

theorem h2PublicCheckableToUniform {O : List Bool → Prop} (h : PublicCheckable O) :
    UniformCheckable O := _root_.NPOracle.H2Lowness.public_checkable_to_uniform h

theorem h2ParityPublicCheckable : PublicCheckable parityLanguage := _root_.NPOracle.H2Lowness.parity_public_checkable

theorem h2ParityUniformCheckable : UniformCheckable parityLanguage := _root_.NPOracle.H2Lowness.parity_uniform_checkable

end

section
open _root_.NPOracle.H2Lowness
open Polynomial BitOracleTime BitOracleReplay BitEmit SATQueryCertificate RawSATBatch TodaExistential.Timed BitOracleCount BinaryResidue ThresholdEncoding ActualRankEncoding RawParityWitnessVerifierTM

theorem h2PadParityLength (m : Nat) (w : List Bool) : (padParity m w).length = m + 15 := _root_.NPOracle.H2Lowness.padParity_length m w

theorem h2PadParityParity {m : Nat} {w : List Bool} (hle : w.length ≤ m) :
    wordCircuitParity (padParity m w) = wordCircuitParity w := _root_.NPOracle.H2Lowness.padParity_parity hle

theorem h2ParitySelfReducible : SelfReducible parityLanguage := _root_.NPOracle.H2Lowness.parity_self_reducible

end

section
open _root_.NPOracle.H2Lowness
open Polynomial BitOracleTime BitOracleReplay BitEmit SATQueryCertificate RawSATBatch OracleDecision TodaExistential.Timed BitOracleCount BinaryResidue RawParityWitnessVerifierTM PrefixSearch
open BitQuerySubstitution (Returns TracedReturns)
open AdaptiveSATBlocks (readPair readTable)

theorem h2NpsvCheckableAm {O : List Bool → Prop}
    (hchk : UniformCheckable O) (hnpsv : InNPSVPoly O) : InAMInterCoAM O := _root_.NPOracle.H2Lowness.npsv_checkable_am hchk hnpsv

theorem h2AkThm20Low {O : List Bool → Prop}
    (hchk : UniformCheckable O) (hnpsv : InNPSVPoly O) : LowForSigmaTwo O := _root_.NPOracle.H2Lowness.ak_thm20_low hchk hnpsv

theorem h2ParityNpsvCollapse (h : InBPPNPBatch parityLanguage)
    (hnpsv : InNPSVPoly parityLanguage) :
    InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo ∧ InPiTwo = RestartSAT ∧
    RestartSAT = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP := _root_.NPOracle.H2Lowness.parity_npsv_collapse h hnpsv

theorem h2AkThm16Low {O : List Bool → Prop}
    (hsr : SelfReducible O) (htot : InNPMVtPoly O) : LowForSigmaTwo O := _root_.NPOracle.H2Lowness.ak_thm16_low hsr htot

theorem h2ParityNpmvtCollapse (h : InBPPNPBatch parityLanguage)
    (htot : InNPMVtPoly parityLanguage) :
    InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo ∧ InPiTwo = RestartSAT ∧
    RestartSAT = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP := _root_.NPOracle.H2Lowness.parity_npmvt_collapse h htot

theorem h2TwoSidedHasSafeEmpty (O : List Bool → Prop) (h : TwoSidedAdvice O) :
    ∃ P : AdviceTable, P.Correct O ∧
      ∀ m : Nat, SafeAdvice P m (fun _ => false) ∧
        ∀ (w : List Bool) (b : Bool) (y : P.ProofAt m), P.check m (fun _ => false) w b y = false := _root_.NPOracle.H2Lowness.twoSided_has_safe_empty O h

theorem h2Ak02ClaimForcesAdviceFreeAmPerfect {P : AdviceTable} {A : List Bool → Prop}
    (hcl : AK02Page18Claim P A) (hsafe : ∀ m, SafeAdvice P m (fun _ => false)) :
    InAMInterCoAMPerfect A := _root_.NPOracle.H2Lowness.ak02_claim_forces_advice_free_am_perfect hcl hsafe

theorem h2Ak02ClaimForcesAdviceFreeAm {P : AdviceTable} {A : List Bool → Prop}
    (hcl : AK02Page18Claim P A) (hsafe : ∀ m, SafeAdvice P m (fun _ => false)) :
    InAMInterCoAM A := _root_.NPOracle.H2Lowness.ak02_claim_forces_advice_free_am hcl hsafe

theorem h2Ak02ClaimLiteralTrivial (P : AdviceTable) (A : List Bool → Prop) :
    AK02Page18ClaimLiteral P A := _root_.NPOracle.H2Lowness.ak02_claim_literal_trivial P A

theorem h2Ak02Lemma19ZeroOnEmptyAdvice {P : AdviceTable} {m : Nat} {a₀ : P.RowsAt m}
    (hempty : ∀ (w : List Bool) (b : Bool) (y : P.ProofAt m), P.check m a₀ w b y = false) :
    (∀ (q : List Bool) (next : Bool → OracleDecision (List Bool) Bool) (v : Bool),
      ¬ CertifiedOutput (P.check m a₀) (.ask q next) v) ∧
    (∀ (M : Machine) (T : Nat) (input : List Bool) (ans : Transcript T)
      (proofs : Transcript (T * P.proofSize.eval m)),
      (∃ j : Fin T, (M.queryAt (replay M input ((List.ofFn ans).take j.val))).isSome = true) →
      traceCertified M P m a₀ T input ans proofs = false) ∧
    (∀ (w : List Bool) (b : Bool) (rLen : Nat) (Q : Transcript rLen → Prop),
      eventCount (Transcript rLen) (fun r => (∃ y, P.check m a₀ w b y = true) ∧ Q r) = 0) ∧
    (∀ (w : List Bool) (b : Bool),
      eventCount (Transcript (UniformCheck.publicBits P m w.length))
        (fun t => ∃ u,
          (readPair (m := P.length m) (n := P.proofSize.eval m +
            UniformCheck.copies P m w.length * UniformCheck.pathLength P m w.length) u).1 = a₀ ∧
          ∀ v, UniformCheck.matrix P m w b t u v = true) = 0) := _root_.NPOracle.H2Lowness.ak02_lemma19_zero_on_empty_advice hempty

theorem h2ZeroCountRefutesPerfect {rLen : Nat} {Q : Transcript rLen → Prop}
    (hz : eventCount (Transcript rLen) Q = 0) : ¬ ∀ r, Q r := _root_.NPOracle.H2Lowness.zero_count_refutes_perfect hz

theorem h2ArvindKoblerImpliesParityPhSigmaTwo
    (hak : ArvindKoblerNPMVLowness) (h : InBPPNPBatch parityLanguage) :
    ∀ L : List Bool → Prop, InPH L → InSigmaTwo L := _root_.NPOracle.H2Lowness.arvind_kobler_implies_parity_ph_sigma_two hak h

end

section
open _root_.NPOracle.H2Lowness
open Polynomial BitOracleTime BitOracleReplay BitEmit SATQueryCertificate RawSATBatch OracleDecision TodaExistential.Timed BitOracleCount BinaryResidue BatchAdvice FiniteConcentration LocalArithmetization RawParityWitnessVerifierTM
open BitQuerySubstitution (Returns TracedReturns)
open AdaptiveSATBlocks (readPair readTable)

theorem h2ParityAmLogAdviceBoth (h : InBPPNPBatch parityLanguage) :
    ∃ (B c p : Polynomial Nat) (V : Generator) (adv : ∀ n, Fin (B.eval n)),
      ∀ (w : List Bool) (b : Bool),
        let acc := fun r : Transcript (c.eval w.length) =>
          ∃ y : Transcript (p.eval w.length),
            V.generate (frame w (frame (ThresholdEncoding.unary (adv w.length).val)
              (b :: frame (List.ofFn r) (List.ofFn y)))) = [true]
        (b = characteristic parityLanguage w →
          3 * eventCount (Transcript (c.eval w.length)) (fun r => ¬ acc r) ≤
            Fintype.card (Transcript (c.eval w.length))) ∧
        (b ≠ characteristic parityLanguage w →
          3 * eventCount (Transcript (c.eval w.length)) acc ≤
            Fintype.card (Transcript (c.eval w.length))) := _root_.NPOracle.H2Lowness.parity_am_log_advice_both h

theorem h2ParityInAmLogAdvice (h : InBPPNPBatch parityLanguage) :
    InAMInterCoAMLogAdvice parityLanguage := _root_.NPOracle.H2Lowness.parity_in_am_log_advice h

theorem h2PhInSigmaTwoLogAdvice (h : InBPPNPBatch parityLanguage)
    {L : List Bool → Prop} (hl : InPH L) : InSigmaTwoLogAdvice L := _root_.NPOracle.H2Lowness.ph_in_sigma_two_log_advice h hl

theorem h2PhInThetaThree (h : InBPPNPBatch parityLanguage)
    {L : List Bool → Prop} (hl : InPH L) : InThetaThree L := _root_.NPOracle.H2Lowness.ph_in_theta_three h hl

end

section
open _root_.NPOracle.H2Closure
open Polynomial BitOracleTime BitOracleReplay BitEmit SATQueryCertificate RawSATBatch TodaExistential.Timed BitOracleCount BinaryResidue ThresholdEncoding PrefixSearch H2Lowness
open BitQuerySubstitution (Returns TracedReturns RandomizedWith)

theorem h2ZppNpIffRestartSat {L : List Bool → Prop} : InZPPNP L ↔ RestartSAT L := _root_.NPOracle.H2Closure.zpp_np_iff_restart_sat

theorem h2ZppNpSubsetBppNp {L : List Bool → Prop} (h : InZPPNP L) : InBPPNP L := _root_.NPOracle.H2Closure.zpp_np_subset_bpp_np h

theorem h2ZppNpPh {L : List Bool → Prop} (h : InZPPNP L) : InPH L := _root_.NPOracle.H2Closure.zpp_np_ph h

theorem h2ZppNpExpectedRuns {L : List Bool → Prop} (h : InZPPNP L) :
    ∃ (M : Machine) (coins time : Polynomial Nat), ∀ w : List Bool,
      ∃ result : Transcript (coins.eval w.length) → Option Bool,
        (∀ t, Returns M answerBit (beforeInput w t) (result t).toList (time.eval w.length)) ∧
        ExpectedAtMost result (3 / 2) ∧
        ∀ k t, retry result k t = none ∨ retry result k t = some (characteristic L w) := _root_.NPOracle.H2Closure.zpp_np_expected_runs h

theorem h2MarkovThree {Ω : Type} [Fintype Ω] (steps : Ω → Nat) (E : Nat)
    (havg : (∑ t : Ω, steps t) ≤ E * Fintype.card Ω) :
    3 * eventCount Ω (fun t => 3 * E < steps t) ≤ Fintype.card Ω := _root_.NPOracle.H2Closure.markov_three steps E havg

theorem h2ZppNpOfExpectedSteps {L : List Bool → Prop} (h : InZPPNPExpectedSteps L) :
    InZPPNP L := _root_.NPOracle.H2Closure.zpp_np_of_expected_steps h

theorem h2InExactNpBatchEventually {f : List Bool → Nat} (h : InExactNPBatch f) :
    EventuallyExactNPBatch f := _root_.NPOracle.H2Closure.in_exact_np_batch_eventually h

theorem h2EventuallyExactNpBatchImpliesEventuallyExact {f : List Bool → Nat}
    (h : EventuallyExactNPBatch f) : EventuallyExactNP f := _root_.NPOracle.H2Closure.eventually_exact_np_batch_implies_eventually_exact h

theorem h2EventuallyBatchNpIff {L : List Bool → Prop} : EventuallyBatchNP L ↔ InBPPNPBatch L := _root_.NPOracle.H2Closure.eventually_batch_np_iff

theorem h2EventuallyExactNpBatchImpliesParityBatch
    (h : EventuallyExactNPBatch TodaCountLift.exactCount) : InBPPNPBatch parityLanguage := _root_.NPOracle.H2Closure.eventually_exact_np_batch_implies_parity_batch h

theorem h2ExactCountInSharpP : InSharpP TodaCountLift.exactCount := _root_.NPOracle.H2Closure.exact_count_in_sharp_p

theorem h2ParityInPSharpP : InPSharpP parityLanguage := _root_.NPOracle.H2Closure.parity_in_p_sharp_p

theorem h2ZppNpEqRestartSat : InZPPNP = RestartSAT := _root_.NPOracle.H2Closure.zpp_np_eq_restart_sat

theorem h2H2CollapseOfLower (h : InBPPNPBatch parityLanguage)
    (lower : ∀ L, InPH L → InSigmaTwo L) : H2Collapse := _root_.NPOracle.H2Closure.h2_collapse_of_lower h lower

theorem h2H2Collapse (hak : ArvindKoblerNPMVLowness) (h : InBPPNPBatch parityLanguage) :
    H2Collapse := _root_.NPOracle.H2Closure.h2_collapse hak h

theorem h2H2CollapseEventualSat (hak : ArvindKoblerNPMVLowness)
    (h : BitOracleFinite.EventuallyBatch parityLanguage) : H2Collapse := _root_.NPOracle.H2Closure.h2_collapse_eventual_sat hak h

theorem h2H2CollapseEventualNp (hak : ArvindKoblerNPMVLowness)
    (h : EventuallyBatchNP parityLanguage) : H2Collapse := _root_.NPOracle.H2Closure.h2_collapse_eventual_np hak h

theorem h2H2CollapseNpsv (h : InBPPNPBatch parityLanguage) (hn : InNPSVPoly parityLanguage) :
    H2Collapse := _root_.NPOracle.H2Closure.h2_collapse_npsv h hn

theorem h2H2CollapseNpmvt (h : InBPPNPBatch parityLanguage) (hn : InNPMVtPoly parityLanguage) :
    H2Collapse := _root_.NPOracle.H2Closure.h2_collapse_npmvt h hn

theorem h2H2CollapseUnconditionalThird (h : InBPPNPBatch parityLanguage) :
    InPH = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP ∧ InBPPNP = InSigmaThree ∧
      InSigmaThree = InPiThree ∧ (∀ L, InPH L → InThetaThree L) := _root_.NPOracle.H2Closure.h2_collapse_unconditional_third h

theorem h2H2ExactCountingBatch (hak : ArvindKoblerNPMVLowness)
    (h : EventuallyExactNPBatch TodaCountLift.exactCount) : H2ExactCollapse := _root_.NPOracle.H2Closure.h2_exact_counting_batch hak h

theorem h2H2ExactCountingAll (hak : ArvindKoblerNPMVLowness)
    (h : InExactNPBatch TodaCountLift.exactCount) : H2ExactCollapse := _root_.NPOracle.H2Closure.h2_exact_counting_all hak h

theorem h2H2ExactCountingPair (hak : ArvindKoblerNPMVLowness)
    (hex : EventuallyExactNP TodaCountLift.exactCount)
    (hbat : InBPPNPBatch parityLanguage) : H2ExactCollapse := _root_.NPOracle.H2Closure.h2_exact_counting_pair hak hex hbat

theorem h2H2ExactCountingMar25 (hak : ArvindKoblerNPMVLowness)
    (h : InPSharpP = InBPPNPBatch) : H2ExactCollapse := _root_.NPOracle.H2Closure.h2_exact_counting_mar25 hak h

theorem h2H2ExactCountingBatchNpsv (h : EventuallyExactNPBatch TodaCountLift.exactCount)
    (hn : InNPSVPoly parityLanguage) : H2ExactCollapse := _root_.NPOracle.H2Closure.h2_exact_counting_batch_npsv h hn

theorem h2H2ExactCountingBatchNpmvt (h : EventuallyExactNPBatch TodaCountLift.exactCount)
    (hn : InNPMVtPoly parityLanguage) : H2ExactCollapse := _root_.NPOracle.H2Closure.h2_exact_counting_batch_npmvt h hn

theorem h2H2ExactCollapseChain (h : H2ExactCollapse) :
    InPSharpP = InPH ∧ InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo ∧
      InPiTwo = InZPPNP ∧ InZPPNP = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP := _root_.NPOracle.H2Closure.h2_exact_collapse_chain h

theorem h2SharpPSubsetSharpPRel {f : List Bool → Nat} (hf : InSharpP f)
    (O : List Bool → Prop) : InSharpPRel O f := _root_.NPOracle.H2Closure.sharp_p_subset_sharp_p_rel hf O

theorem h2EventuallyExactWithBit {A : List Bool → Prop} {f : List Bool → Nat}
    (h : EventuallyExactWith A f) : RandomizedWith A (CountAccess.bit f) := _root_.NPOracle.H2Closure.eventually_exact_with_bit h

theorem h2EventuallyExactNpBit {f : List Bool → Nat} (h : EventuallyExactNP f) :
    InBPPNP (CountAccess.bit f) := _root_.NPOracle.H2Closure.eventually_exact_np_bit h

theorem h2RelativizedBppAmplify {A K : List Bool → Prop} (h : RandomizedWith A K)
    (budget : Polynomial Nat) (pos : ∀ n, 0 < budget.eval n) :
    ∃ (M : Machine) (coins time : Polynomial Nat), ∀ w : List Bool,
      ∃ out : Transcript (coins.eval w.length) → Bool,
        (∀ t, Returns M (characteristic A) (beforeInput w t) [out t] (time.eval w.length)) ∧
        budget.eval w.length * eventCount (Transcript (coins.eval w.length))
          (fun t => out t ≠ characteristic K w) ≤ Fintype.card (Transcript (coins.eval w.length)) := _root_.NPOracle.H2Closure.relativized_bpp_amplify h budget pos

theorem h2RelativizedBppClosed {A K L : List Bool → Prop} (hk : RandomizedWith A K)
    (M : Machine) (time : Polynomial Nat)
    (hm : ComputesIn M K time (fun w => [characteristic L w])) : RandomizedWith A L := _root_.NPOracle.H2Closure.relativized_bpp_closed hk M time hm

theorem h2RelativizedCountSimulation {A L : List Bool → Prop} {f : List Bool → Nat}
    (hwidth : ∃ q : Polynomial Nat, ∀ w, f w < 2 ^ q.eval w.length)
    (hf : EventuallyExactWith A f)
    {M : BitValueOracleTime.Machine} {p : Polynomial Nat}
    (hm : CountAccess.Decides M f p L) : RandomizedWith A L := _root_.NPOracle.H2Closure.relativized_count_simulation hwidth hf hm

theorem h2RelativizedSharpPSimulation {O A L : List Bool → Prop} {f : List Bool → Nat}
    (hsharp : InSharpPRel O f) (hf : EventuallyExactWith A f)
    {M : BitValueOracleTime.Machine} {p : Polynomial Nat}
    (hm : CountAccess.Decides M f p L) : RandomizedWith A L := _root_.NPOracle.H2Closure.relativized_sharp_p_simulation hsharp hf hm

theorem h2SharpPAnyExactSim {L : List Bool → Prop} {f : List Bool → Nat}
    (hwidth : ∃ q : Polynomial Nat, ∀ w, f w < 2 ^ q.eval w.length)
    (hf : EventuallyExactNP f)
    {M : BitValueOracleTime.Machine} {p : Polynomial Nat}
    (hm : CountAccess.Decides M f p L) : InBPPNP L := _root_.NPOracle.H2Closure.sharp_p_any_exact_sim hwidth hf hm

theorem h2SharpPAnyExactPh {L : List Bool → Prop} {f : List Bool → Nat}
    (hwidth : ∃ q : Polynomial Nat, ∀ w, f w < 2 ^ q.eval w.length)
    (hf : EventuallyExactNP f)
    {M : BitValueOracleTime.Machine} {p : Polynomial Nat}
    (hm : CountAccess.Decides M f p L) : InPH L := _root_.NPOracle.H2Closure.sharp_p_any_exact_ph hwidth hf hm

theorem h2SharpPAnyExactZpp {L : List Bool → Prop} {f : List Bool → Nat}
    (heq : InPH = InZPPNP)
    (hwidth : ∃ q : Polynomial Nat, ∀ w, f w < 2 ^ q.eval w.length)
    (hf : EventuallyExactNP f)
    {M : BitValueOracleTime.Machine} {p : Polynomial Nat}
    (hm : CountAccess.Decides M f p L) : InZPPNP L := _root_.NPOracle.H2Closure.sharp_p_any_exact_zpp heq hwidth hf hm

theorem h2SharpPRelExactNpSim {O L : List Bool → Prop} {f : List Bool → Nat}
    (hsharp : InSharpPRel O f) (hf : EventuallyExactNP f)
    {M : BitValueOracleTime.Machine} {p : Polynomial Nat}
    (hm : CountAccess.Decides M f p L) : InBPPNP L := _root_.NPOracle.H2Closure.sharp_p_rel_exact_np_sim hsharp hf hm

theorem h2SharpPBitEquivExact {f : List Bool → Nat} (hf : InSharpP f) :
    EventuallyExactNP f ↔ EventuallyDecideNP (CountAccess.bit f) := _root_.NPOracle.H2Closure.sharp_p_bit_equiv_exact hf

end

section
open _root_.NPOracle.H2RankLower
open Polynomial BitOracleTime BitOracleReplay RawSATBatch TodaExistential.Timed BitOracleCount BitQuerySubstitution RankTruncation H2Lowness H2Closure

theorem h2ParityNotBatchOfPhNeSigmaTwo (hak : ArvindKoblerNPMVLowness)
    (hsep : InPH ≠ InSigmaTwo) : ¬ InBPPNPBatch parityLanguage := _root_.NPOracle.H2RankLower.parity_not_batch_of_ph_ne_sigma_two hak hsep

theorem h2ParityNotEventualBatchOfPhNeSigmaTwo (hak : ArvindKoblerNPMVLowness)
    (hsep : InPH ≠ InSigmaTwo) : ¬ BitOracleFinite.EventuallyBatch parityLanguage := _root_.NPOracle.H2RankLower.parity_not_eventual_batch_of_ph_ne_sigma_two hak hsep

theorem h2ParityNotEventualBatchNpOfPhNeSigmaTwo (hak : ArvindKoblerNPMVLowness)
    (hsep : InPH ≠ InSigmaTwo) : ¬ EventuallyBatchNP parityLanguage := _root_.NPOracle.H2RankLower.parity_not_eventual_batch_np_of_ph_ne_sigma_two hak hsep

theorem h2ParityNotSmallOfPhNeSigmaTwo (hak : ArvindKoblerNPMVLowness)
    (hsep : InPH ≠ InSigmaTwo) : ¬ OracleMachine.Small parityLanguage := _root_.NPOracle.H2RankLower.parity_not_small_of_ph_ne_sigma_two hak hsep

theorem h2ParityNotSmallTailOfPhNeSigmaTwo (hak : ArvindKoblerNPMVLowness)
    (hsep : InPH ≠ InSigmaTwo) : ¬ OracleMachine.SmallTail parityLanguage := _root_.NPOracle.H2RankLower.parity_not_small_tail_of_ph_ne_sigma_two hak hsep

theorem h2ParityNotExactBatchOfPhNeSigmaTwo (hak : ArvindKoblerNPMVLowness)
    (hsep : InPH ≠ InSigmaTwo) : ¬ EventuallyExactNPBatch TodaCountLift.exactCount := _root_.NPOracle.H2RankLower.parity_not_exact_batch_of_ph_ne_sigma_two hak hsep

theorem h2ParityNotBatchOfPhNeSigmaThree (hsep : InPH ≠ InSigmaThree) :
    ¬ InBPPNPBatch parityLanguage := _root_.NPOracle.H2RankLower.parity_not_batch_of_ph_ne_sigma_three hsep

theorem h2ParityNotBatchOfPhNeBppNp (hsep : InPH ≠ InBPPNP) :
    ¬ InBPPNPBatch parityLanguage := _root_.NPOracle.H2RankLower.parity_not_batch_of_ph_ne_bpp_np hsep

theorem h2ParityNotBatchOfPhNotThetaThree (hsep : ¬ ∀ L, InPH L → InThetaThree L) :
    ¬ InBPPNPBatch parityLanguage := _root_.NPOracle.H2RankLower.parity_not_batch_of_ph_not_theta_three hsep

theorem h2ParityNotBatchOfNpsv (hn : InNPSVPoly parityLanguage)
    (hsep : InPH ≠ InSigmaTwo) : ¬ InBPPNPBatch parityLanguage := _root_.NPOracle.H2RankLower.parity_not_batch_of_npsv hn hsep

theorem h2ParityNotBatchOfNpmvt (hn : InNPMVtPoly parityLanguage)
    (hsep : InPH ≠ InSigmaTwo) : ¬ InBPPNPBatch parityLanguage := _root_.NPOracle.H2RankLower.parity_not_batch_of_npmvt hn hsep

theorem h2ParityOverflowOfPhNeSigmaTwo {c : Polynomial Nat} (D : Family c.eval)
    (clock : Clocked D) (valid : Valid D)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hak : ArvindKoblerNPMVLowness) (hsep : InPH ≠ InSigmaTwo)
    (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (overflow D p.eval w) := _root_.NPOracle.H2RankLower.parity_overflow_of_ph_ne_sigma_two D clock valid err hak hsep p cut

theorem h2ParityGlobalOfPhNeSigmaTwo {c : Polynomial Nat} (D : Family c.eval)
    (clock : Clocked D) (valid : Valid D)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hak : ArvindKoblerNPMVLowness) (hsep : InPH ≠ InSigmaTwo)
    (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (fun t =>
        RankAtLeast (D w t).graph (D w t).output (topSystem (D w t).q) (p.eval w.length + 1)) := _root_.NPOracle.H2RankLower.parity_global_of_ph_ne_sigma_two D clock valid err hak hsep p cut

theorem h2ParityOverflowOfPhNeSigmaThree {c : Polynomial Nat} (D : Family c.eval)
    (clock : Clocked D) (valid : Valid D)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hsep : InPH ≠ InSigmaThree) (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (overflow D p.eval w) := _root_.NPOracle.H2RankLower.parity_overflow_of_ph_ne_sigma_three D clock valid err hsep p cut

theorem h2ParityGlobalOfPhNeSigmaThree {c : Polynomial Nat} (D : Family c.eval)
    (clock : Clocked D) (valid : Valid D)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hsep : InPH ≠ InSigmaThree) (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (fun t =>
        RankAtLeast (D w t).graph (D w t).output (topSystem (D w t).q) (p.eval w.length + 1)) := _root_.NPOracle.H2RankLower.parity_global_of_ph_ne_sigma_three D clock valid err hsep p cut

theorem h2ParityOverflowOfNpsv {c : Polynomial Nat} (D : Family c.eval)
    (clock : Clocked D) (valid : Valid D)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hn : InNPSVPoly parityLanguage) (hsep : InPH ≠ InSigmaTwo)
    (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (overflow D p.eval w) := _root_.NPOracle.H2RankLower.parity_overflow_of_npsv D clock valid err hn hsep p cut

theorem h2ParityOverflowOfNpmvt {c : Polynomial Nat} (D : Family c.eval)
    (clock : Clocked D) (valid : Valid D)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hn : InNPMVtPoly parityLanguage) (hsep : InPH ≠ InSigmaTwo)
    (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (overflow D p.eval w) := _root_.NPOracle.H2RankLower.parity_overflow_of_npmvt D clock valid err hn hsep p cut

theorem h2OracleMachineFrequentOverflow {c : Polynomial Nat} (M : OracleMachine.Inputs c.eval)
    {O : List Bool → Prop} (np : InNP O) (clock : OracleMachine.Clock M)
    (valid : OracleMachine.RespectsGraph M O) (L : List Bool → Prop)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => (M w t).answer O ≠ characteristic L w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hard : ¬ InBPPNPBatch L) (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length))
        (fun t => (M w t).reaches O (p.eval w.length + 1)) := _root_.NPOracle.H2RankLower.oracle_machine_frequent_overflow M np clock valid L err hard p cut

theorem h2OracleMachineParityOverflowOfPhNeSigmaTwo {c : Polynomial Nat}
    (M : OracleMachine.Inputs c.eval) {O : List Bool → Prop} (np : InNP O)
    (clock : OracleMachine.Clock M) (valid : OracleMachine.RespectsGraph M O)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => (M w t).answer O ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hak : ArvindKoblerNPMVLowness) (hsep : InPH ≠ InSigmaTwo)
    (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length))
        (fun t => (M w t).reaches O (p.eval w.length + 1)) := _root_.NPOracle.H2RankLower.oracle_machine_parity_overflow_of_ph_ne_sigma_two M np clock valid err hak hsep p cut

theorem h2OracleMachineParityGlobalOfPhNeSigmaTwo {c : Polynomial Nat}
    (M : OracleMachine.Inputs c.eval) {O : List Bool → Prop} (np : InNP O)
    (clock : OracleMachine.Clock M) (valid : OracleMachine.RespectsGraph M O)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => (M w t).answer O ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hak : ArvindKoblerNPMVLowness) (hsep : InPH ≠ InSigmaTwo)
    (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (fun t =>
        RankAtLeast (M w t).graph (M w t).output (topSystem (M w t).q) (p.eval w.length + 1)) := _root_.NPOracle.H2RankLower.oracle_machine_parity_global_of_ph_ne_sigma_two M np clock valid err hak hsep p cut

theorem h2StepMachineFrequentOverflow (M : Machine) {c p : Polynomial Nat} (G : Graphs c p)
    (O : List Bool → Prop) (np : InNP O) (signs : SignsClock G)
    (valid : ∀ w t, Respects (G w t) (guarded M O (beforeInput w t) (p.eval w.length)))
    (L : List Bool → Prop) (out : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (ran : ∀ w t, Returns M (characteristic O) (beforeInput w t) [out w t] (p.eval w.length))
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => out w t ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length)))
    (hard : ¬ InBPPNPBatch L) (budget : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (stepOverflow M G O budget w) := _root_.NPOracle.H2RankLower.step_machine_frequent_overflow M G O np signs valid L out ran err hard budget cut

theorem h2StepMachineFrequentGlobal (M : Machine) {c p : Polynomial Nat} (G : Graphs c p)
    (O : List Bool → Prop) (np : InNP O) (signs : SignsClock G)
    (valid : ∀ w t, Respects (G w t) (guarded M O (beforeInput w t) (p.eval w.length)))
    (L : List Bool → Prop) (out : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (ran : ∀ w t, Returns M (characteristic O) (beforeInput w t) [out w t] (p.eval w.length))
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => out w t ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length)))
    (hard : ¬ InBPPNPBatch L) (budget : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (stepGlobalOverflow M G budget w) := _root_.NPOracle.H2RankLower.step_machine_frequent_global M G O np signs valid L out ran err hard budget cut

theorem h2StepMachineParityOverflowOfPhNeSigmaTwo (M : Machine) {c p : Polynomial Nat}
    (G : Graphs c p) (O : List Bool → Prop) (np : InNP O) (signs : SignsClock G)
    (valid : ∀ w t, Respects (G w t) (guarded M O (beforeInput w t) (p.eval w.length)))
    (out : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (ran : ∀ w t, Returns M (characteristic O) (beforeInput w t) [out w t] (p.eval w.length))
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => out w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hak : ArvindKoblerNPMVLowness) (hsep : InPH ≠ InSigmaTwo)
    (budget : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (stepOverflow M G O budget w) := _root_.NPOracle.H2RankLower.step_machine_parity_overflow_of_ph_ne_sigma_two M G O np signs valid out ran err hak hsep budget cut

theorem h2StepMachineParityGlobalOfPhNeSigmaTwo (M : Machine) {c p : Polynomial Nat}
    (G : Graphs c p) (O : List Bool → Prop) (np : InNP O) (signs : SignsClock G)
    (valid : ∀ w t, Respects (G w t) (guarded M O (beforeInput w t) (p.eval w.length)))
    (out : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (ran : ∀ w t, Returns M (characteristic O) (beforeInput w t) [out w t] (p.eval w.length))
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => out w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hak : ArvindKoblerNPMVLowness) (hsep : InPH ≠ InSigmaTwo)
    (budget : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (stepGlobalOverflow M G budget w) := _root_.NPOracle.H2RankLower.step_machine_parity_global_of_ph_ne_sigma_two M G O np signs valid out ran err hak hsep budget cut

theorem h2StepMachineParityOverflowOfPhNeSigmaThree (M : Machine) {c p : Polynomial Nat}
    (G : Graphs c p) (O : List Bool → Prop) (np : InNP O) (signs : SignsClock G)
    (valid : ∀ w t, Respects (G w t) (guarded M O (beforeInput w t) (p.eval w.length)))
    (out : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (ran : ∀ w t, Returns M (characteristic O) (beforeInput w t) [out w t] (p.eval w.length))
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => out w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hsep : InPH ≠ InSigmaThree) (budget : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (stepOverflow M G O budget w) := _root_.NPOracle.H2RankLower.step_machine_parity_overflow_of_ph_ne_sigma_three M G O np signs valid out ran err hsep budget cut

theorem h2StepMachineParityGlobalOfPhNeSigmaThree (M : Machine) {c p : Polynomial Nat}
    (G : Graphs c p) (O : List Bool → Prop) (np : InNP O) (signs : SignsClock G)
    (valid : ∀ w t, Respects (G w t) (guarded M O (beforeInput w t) (p.eval w.length)))
    (out : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (ran : ∀ w t, Returns M (characteristic O) (beforeInput w t) [out w t] (p.eval w.length))
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => out w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hsep : InPH ≠ InSigmaThree) (budget : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (stepGlobalOverflow M G budget w) := _root_.NPOracle.H2RankLower.step_machine_parity_global_of_ph_ne_sigma_three M G O np signs valid out ran err hsep budget cut

theorem h2StepMachineParityOverflowOfPhNeBppNp (M : Machine) {c p : Polynomial Nat}
    (G : Graphs c p) (O : List Bool → Prop) (np : InNP O) (signs : SignsClock G)
    (valid : ∀ w t, Respects (G w t) (guarded M O (beforeInput w t) (p.eval w.length)))
    (out : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (ran : ∀ w t, Returns M (characteristic O) (beforeInput w t) [out w t] (p.eval w.length))
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => out w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hsep : InPH ≠ InBPPNP) (budget : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (stepOverflow M G O budget w) := _root_.NPOracle.H2RankLower.step_machine_parity_overflow_of_ph_ne_bpp_np M G O np signs valid out ran err hsep budget cut

theorem h2StepMachineParityOverflowOfPhNotThetaThree (M : Machine) {c p : Polynomial Nat}
    (G : Graphs c p) (O : List Bool → Prop) (np : InNP O) (signs : SignsClock G)
    (valid : ∀ w t, Respects (G w t) (guarded M O (beforeInput w t) (p.eval w.length)))
    (out : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (ran : ∀ w t, Returns M (characteristic O) (beforeInput w t) [out w t] (p.eval w.length))
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => out w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hsep : ¬ ∀ L, InPH L → InThetaThree L) (budget : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (stepOverflow M G O budget w) := _root_.NPOracle.H2RankLower.step_machine_parity_overflow_of_ph_not_theta_three M G O np signs valid out ran err hsep budget cut

theorem h2StepMachineParityOverflowOfNpsv (M : Machine) {c p : Polynomial Nat}
    (G : Graphs c p) (O : List Bool → Prop) (np : InNP O) (signs : SignsClock G)
    (valid : ∀ w t, Respects (G w t) (guarded M O (beforeInput w t) (p.eval w.length)))
    (out : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (ran : ∀ w t, Returns M (characteristic O) (beforeInput w t) [out w t] (p.eval w.length))
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => out w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hn : InNPSVPoly parityLanguage) (hsep : InPH ≠ InSigmaTwo)
    (budget : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (stepOverflow M G O budget w) := _root_.NPOracle.H2RankLower.step_machine_parity_overflow_of_npsv M G O np signs valid out ran err hn hsep budget cut

theorem h2StepMachineParityOverflowOfNpmvt (M : Machine) {c p : Polynomial Nat}
    (G : Graphs c p) (O : List Bool → Prop) (np : InNP O) (signs : SignsClock G)
    (valid : ∀ w t, Respects (G w t) (guarded M O (beforeInput w t) (p.eval w.length)))
    (out : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (ran : ∀ w t, Returns M (characteristic O) (beforeInput w t) [out w t] (p.eval w.length))
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => out w t ≠ characteristic parityLanguage w) ≤
        Fintype.card (Transcript (c.eval w.length)))
    (hn : InNPMVtPoly parityLanguage) (hsep : InPH ≠ InSigmaTwo)
    (budget : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (stepOverflow M G O budget w) := _root_.NPOracle.H2RankLower.step_machine_parity_overflow_of_npmvt M G O np signs valid out ran err hn hsep budget cut

end

/-! ### FixedMod -/

open FixedModUniform in
theorem fixedModParityEqMod2 :
    modLanguage 2 = BitOracleCount.parityLanguage := FixedModUniform.parityLanguage_eq_mod2

open FixedModUniform in
theorem fixedModLanguageInModP (q₀ : Nat) :
    InModP q₀ (modLanguage q₀) := FixedModUniform.modLanguage_in_modP q₀

open FixedModUniform in
theorem fixedModInModPManyOne {q₀ : Nat} {L : List Bool → Prop}
    (hL : InModP q₀ L) :
    ∃ G : SATQueryCertificate.Generator, ∀ x : List Bool, L x ↔ modLanguage q₀ (G.generate x) := FixedModUniform.inModP_many_one_modLanguage hL

open FixedModUniform in
theorem fixedModDivisorReduction {p q₀ : Nat} (hq : 0 < q₀) (hp : 0 < p) (hd : p ∣ q₀) :
    ∃ G : SATQueryCertificate.Generator,
      ∀ w : List Bool, modLanguage p w ↔ modLanguage q₀ (G.generate w) := FixedModUniform.mod_divisor_reduction hq hp hd

open FixedModUniform in
theorem fixedModInModPOfDvd {p q₀ : Nat} (hq : 0 < q₀) (hp : 0 < p) (hd : p ∣ q₀)
    {L : List Bool → Prop} (hL : InModP p L) :
    InModP q₀ L := FixedModUniform.inModP_of_dvd hq hp hd hL

open FixedModUniform TodaExistential.Timed in
theorem fixedModInBPPNPBatchOfDvd {p q₀ : Nat} (hq : 0 < q₀) (hp : 0 < p) (hd : p ∣ q₀)
    (h : InBPPNPBatch (modLanguage q₀)) :
    InBPPNPBatch (modLanguage p) := FixedModUniform.inBPPNPBatch_of_dvd hq hp hd h

open FixedModUniform in
theorem fixedModResidueShiftWriter (p : Nat) (hp : 0 < p) :
    ∃ shift : List Bool → Fin p → List Bool,
      BitEmit.Writes (fun z : List Bool × Fin p => ThresholdEncoding.unary z.2.val ++ z.1)
        (fun z => shift z.1 z.2) ∧
      (∀ (w : List Bool) (r : Fin p),
        BinaryResidue.rawParityWitnessCount (shift w r) =
          BinaryResidue.rawParityWitnessCount w + FixedModCounting.offset p r) ∧
      (∀ w : List Bool,
        FixedModCounting.readResidue
            (fun r => BitOracleTime.characteristic (modLanguage p) (shift w r)) =
          some ⟨modCount p w, Nat.mod_lt _ hp⟩) ∧
      ∃ B : Polynomial Nat, ∀ (w : List Bool) (r : Fin p),
        (shift w r).length ≤ B.eval w.length := FixedModUniform.mod_residue_shift_writer p hp

open FixedModUniform in
theorem fixedModResidueFromNonzeroBatch (p : Nat) (hp : 0 < p) :
    ∃ G : SATQueryCertificate.Generator, ∀ w : List Bool,
      ∃ qs : Fin p → List Bool,
        RawSATBatch.frameWords (List.ofFn qs) = G.generate w ∧
        (∀ r : Fin p,
          BinaryResidue.rawParityWitnessCount (qs r) =
            BinaryResidue.rawParityWitnessCount w + FixedModCounting.offset p r) ∧
        FixedModCounting.readResidue
            (fun r => BitOracleTime.characteristic (modLanguage p) (qs r)) =
          some ⟨modCount p w, Nat.mod_lt _ hp⟩ := FixedModUniform.mod_residue_from_nonzero_batch p hp

open FixedModUniform TodaExistential.Timed in
theorem fixedModTodaOgiwaraPrimeUniform (p : Nat) (hp : p.Prime)
    {L : List Bool → Prop} (hL : InPH L) :
    RandomQuery.RandomReduction L (modLanguage p) := FixedModUniform.toda_ogiwara_prime_uniform p hp hL

open FixedModUniform TodaExistential.Timed in
theorem fixedModTodaOgiwaraUniform (q₀ : Nat) (hq : 2 ≤ q₀)
    {L : List Bool → Prop} (hL : InPH L) :
    RandomQuery.RandomReduction L (modLanguage q₀) := FixedModUniform.toda_ogiwara_fixed_mod_uniform q₀ hq hL

open FixedModUniform TodaExistential.Timed in
theorem fixedModShiftBatch (p : Nat) (hp : p.Prime)
    {L : List Bool → Prop} (hL : InPH L) :
    ∃ B : ShiftBatch, B.Clocked ∧ B.Both (modLanguage p) L := FixedModUniform.fixed_mod_shift_batch p hp hL

open FixedModUniform TodaExistential.Timed in
theorem fixedModPHToBatch {q₀ : Nat} (hq : 2 ≤ q₀)
    (h : InBPPNPBatch (modLanguage q₀)) {L : List Bool → Prop} (hL : InPH L) :
    InBPPNPBatch L := FixedModUniform.fixed_mod_ph_to_batch hq h hL

open FixedModUniform FixedModField in
theorem fixedModOneBatchChecker (p : Nat) (hp : p.Prime) :
    Nonempty (OneBatchChecker (modLanguage p)) := FixedModField.modLanguage_oneBatchChecker p hp

open FixedModUniform FixedModField in
theorem fixedModCheckable (p : Nat) (hp : p.Prime) :
    UniformCheckable (modLanguage p) := FixedModField.modLanguage_checkable p hp

open FixedModUniform FixedModField in
theorem fixedModSelfReducible (p : Nat) (hp : p.Prime) :
    Nonempty (NonAdaptiveSelfReducible (modLanguage p)) := FixedModField.modLanguage_self_reducible p hp

open FixedModField in
theorem fixedModOneBatchCheckerToUniform {L : List Bool → Prop} (K : OneBatchChecker L) :
    UniformCheckable L := FixedModField.oneBatchChecker_to_uniformCheckable K

open FixedModUniform TodaExistential.Timed in
theorem fixedModTwoSidedAdvice (p : Nat) (hp : p.Prime)
    (h : InBPPNPBatch (modLanguage p)) :
    TwoSidedAdvice (modLanguage p) := FixedModH2.fixed_mod_two_sided_advice p hp h

open TodaExistential.Timed in
theorem fixedModTwoSidedAdviceOfRandomReduction {L O : List Bool → Prop}
    (hR : RandomQuery.RandomReduction L O) (hO : TwoSidedAdvice O) :
    TwoSidedAdvice L := FixedModH2.two_sided_advice_of_random_reduction hR hO

open FixedModUniform TodaExistential.Timed in
theorem fixedModPHTwoSidedAdvice (q₀ : Nat) (hq : 2 ≤ q₀)
    (h : InBPPNPBatch (modLanguage q₀)) {L : List Bool → Prop} (hL : InPH L) :
    TwoSidedAdvice L := FixedModH2.fixed_mod_ph_two_sided_advice q₀ hq h hL

open FixedModUniform TodaExistential.Timed in
theorem fixedModCompositeTwoSidedAdvice (q₀ : Nat) (hq : 2 ≤ q₀)
    (h : InBPPNPBatch (modLanguage q₀)) :
    TwoSidedAdvice (modLanguage q₀) := FixedModH2.fixed_mod_composite_two_sided_advice q₀ hq h

open FixedModH2 TodaExistential.Timed in
theorem fixedModSecondRestartGeneral
    (hbatch : ∀ K, InPH K → InBPPNPBatch K)
    (hlower : ∀ K, InPH K → InSigmaTwo K) :
    H2Equalities := FixedModH2.second_restart_general hbatch hlower

open FixedModField TodaExistential.Timed in
theorem fixedModOneBatchCheckerCoveringSingle {O : List Bool → Prop}
    (K : OneBatchChecker O) (P : AdviceTable) (hok : P.Correct O)
    (hsingle : ∀ m a, OracleDecision.NoConflictingAnswers (P.check m a)) :
    ∃ R : AdviceTable, R.Correct O ∧ ShiftBatch.Covering R O := FixedModH2.oneBatchChecker_covering_single K P hok hsingle

open FixedModUniform FixedModH2 TodaExistential.Timed in
theorem fixedModH1Unconditional (q₀ : Nat) (hq : 2 ≤ q₀)
    (h : InBPPNPBatch (modLanguage q₀)) :
    H1Equalities := FixedModH2.fixed_mod_h1_unconditional q₀ hq h

open FixedModUniform FixedModH2 TodaExistential.Timed in
theorem fixedModH1OfClass (q₀ : Nat) (hq : 2 ≤ q₀)
    (h : ∀ L, InModP q₀ L → InBPPNPBatch L) :
    H1Equalities := FixedModH2.fixed_mod_h1_of_class q₀ hq h

open FixedModUniform FixedModH2 TodaExistential.Timed in
theorem fixedModH2SingleValued (q₀ p : Nat) (hq : 2 ≤ q₀) (hp : p.Prime) (hd : p ∣ q₀)
    (h : InBPPNPBatch (modLanguage q₀))
    (P : AdviceTable) (hok : P.Correct (modLanguage p))
    (hsingle : ∀ m a, OracleDecision.NoConflictingAnswers (P.check m a)) :
    H2Equalities := FixedModH2.fixed_mod_h2_single_valued q₀ p hq hp hd h P hok hsingle

open FixedModUniform FixedModH2 TodaExistential.Timed in
theorem fixedModH2Equalities (q₀ : Nat) (hq : 2 ≤ q₀)
    (h : InBPPNPBatch (modLanguage q₀)) (ak : AKLownessHypothesis) :
    H2Equalities := FixedModH2.fixed_mod_h2_equalities q₀ hq h ak

open FixedModUniform FixedModH2 TodaExistential.Timed in
theorem fixedModH2EqualitiesPrimeAK (q₀ : Nat) (hq : 2 ≤ q₀)
    (h : InBPPNPBatch (modLanguage q₀)) (ak : PrimeAKLownessHypothesis) :
    H2Equalities := FixedModH2.fixed_mod_h2_equalities_prime_ak q₀ hq h ak

open FixedModUniform FixedModH2 TodaExistential.Timed in
theorem fixedModH2EqualitiesShift (q₀ : Nat) (hq : 2 ≤ q₀)
    (h : InBPPNPBatch (modLanguage q₀)) (ak : ShiftAKLownessHypothesis) :
    H2Equalities := FixedModH2.fixed_mod_h2_equalities_shift q₀ hq h ak

open FixedModUniform FixedModH2 TodaExistential.Timed in
theorem fixedModH2EqualitiesPH (q₀ : Nat) (hq : 2 ≤ q₀)
    (h : InBPPNPBatch (modLanguage q₀)) (ak : PHAKLownessHypothesis) :
    H2Equalities := FixedModH2.fixed_mod_h2_equalities_ph q₀ hq h ak

open FixedModUniform FixedModH2 TodaExistential.Timed in
theorem fixedModH2EqualitiesOfClass (q₀ : Nat) (hq : 2 ≤ q₀)
    (h : ∀ L, InModP q₀ L → InBPPNPBatch L) (ak : AKLownessHypothesis) :
    H2Equalities := FixedModH2.fixed_mod_h2_equalities_of_class q₀ hq h ak

open FixedModUniform FixedModH2 TodaExistential.Timed in
theorem fixedModH2EqualitiesOfClassPH (q₀ : Nat) (hq : 2 ≤ q₀)
    (h : ∀ L, InModP q₀ L → InBPPNPBatch L) (ak : PHAKLownessHypothesis) :
    H2Equalities := FixedModH2.fixed_mod_h2_equalities_of_class_ph q₀ hq h ak

/-! ### Quantum -/

section
open _root_.NPOracle.QuantumQuery
open _root_.NPOracle.QuantumQuery.GateCompile
open GateCircuit OrderedGramSDP OrderedAdversary PhaseGram
open OracleDiagonal.QuantumOracleCircuit (Layout)
variable {G G' Addr Addr' : Type} {lib : Library G} {lib' : Library G'} {wires wires' : Nat}

theorem qgateGateQueryProgramRekeyState (p : GateQueryProgram lib Addr wires) (key : Addr → Addr')
    (f : Addr' → Bool) : (p.rekey key).state f = p.state (f ∘ key) := _root_.NPOracle.QuantumQuery.GateCompile.GateQueryProgram.rekey_state p key f

theorem qgateGateQueryProgramRekeyResources (p : GateQueryProgram lib Addr wires) (key : Addr → Addr') :
    (p.rekey key).totalWires = p.totalWires ∧
    (p.rekey key).workspaceWires = p.workspaceWires ∧
    (p.rekey key).gateCount = p.gateCount ∧
    (p.rekey key).rounds = p.rounds ∧
    (p.rekey key).schedule = p.schedule ∧
    (p.rekey key).totalQueries = p.totalQueries := _root_.NPOracle.QuantumQuery.GateCompile.GateQueryProgram.rekey_resources p key

theorem qgateGateQueryProgramEmbedState (h : wires ≤ wires') (p : GateQueryProgram lib Addr wires)
    (f : Addr → Bool) : (p.embed h).state f = padState h (p.state f) := _root_.NPOracle.QuantumQuery.GateCompile.GateQueryProgram.embed_state h p f

theorem qgateGateQueryProgramEmbedSuccessProb (h : wires ≤ wires') (p : GateQueryProgram lib Addr wires)
    (f : Addr → Bool) (goal : Bool) :
    (p.embed h).successProb f goal = p.successProb f goal := _root_.NPOracle.QuantumQuery.GateCompile.GateQueryProgram.embed_successProb h p f goal

end

section
open _root_.NPOracle.QuantumQuery
open _root_.NPOracle.QuantumQuery.GateCompile
open GateCircuit OrderedGramSDP OrderedAdversary PhaseGram
open OracleDiagonal.QuantumOracleCircuit (Layout)
variable {G Addr : Type} {lib : Library G} {wires : Nat}

theorem qgateLinearBitAchievesOfProgram {a : Nat} (p : GateQueryProgram lib (Fin (a + 2)) wires)
    (rate : ℝ) (hs : ∀ i : Fin (a + 1), rate ≤ p.successProb (thresholdAnswer i) (parityLabel i)) :
    LinearBitAchieves a p.widthAt p.rounds rate := _root_.NPOracle.QuantumQuery.GateCompile.linearBitAchieves_of_program p rate hs

theorem qgateLinearBitAchievesOfGateAchieves {a r : Nat} {width : Nat → Nat} {rate : ℝ}
    (h : GateAchieves lib (thresholdAnswer (a := a)) parityLabel width r rate) :
    LinearBitAchieves a width r rate := _root_.NPOracle.QuantumQuery.GateCompile.linearBitAchieves_of_gateAchieves h

end

section
open _root_.NPOracle.QuantumQuery
open _root_.NPOracle.QuantumQuery.GateCompile
open GateCircuit OrderedGramSDP OrderedAdversary PhaseGram
open OracleDiagonal.QuantumOracleCircuit (Layout)

theorem qgateGateQueryProgramConjugateResponseHadamardsSpec {G Addr : Type} {lib : Library G} {w : Nat}
    (p : GateQueryProgram lib Addr w) (f : Addr → Bool) :
    (p.conjugateResponseHadamards).state f = p.phaseStateFinal f ∧
    (p.conjugateResponseHadamards).gateCount = p.gateCount + 2 * p.totalQueries ∧
    (p.conjugateResponseHadamards).schedule = p.schedule := _root_.NPOracle.QuantumQuery.GateCompile.GateQueryProgram.conjugateResponseHadamards_spec p f

theorem qgateLinearBitAchievesIffGateAchieves (a : Nat) (width : Nat → Nat) (r : Nat) (rate : ℝ) :
    LinearBitAchieves a width r rate ↔
      GateAchieves allUnitaryLib (thresholdAnswer (a := a)) parityLabel width r rate := _root_.NPOracle.QuantumQuery.GateCompile.linearBitAchieves_iff_gateAchieves a width r rate

theorem qgateUq1SignedDAGToOrdered {G : Type} {lib : Library G} {n a wires : Nat}
    (D : SignedDAG n) (g : Transcript n → Bool) (hA : IsRank D g (topSystem n) a)
    (p : GateQueryProgram lib (MonotoneQuestion D) wires) :
    ∃ (key : MonotoneQuestion D → Fin (a + 2)) (states : Fin (a + 1) → CompatibleSystem D),
      let q := p.rekey key
      q.totalWires = p.totalWires ∧ q.workspaceWires = p.workspaceWires ∧
      q.gateCount = p.gateCount ∧ q.rounds = p.rounds ∧
      q.schedule = p.schedule ∧ q.totalQueries = p.totalQueries ∧
      ∀ i : Fin (a + 1),
        q.successProb (thresholdAnswer i) (Bool.xor (g (zeroTranscript n)) (parityLabel i)) =
          p.successProb (fun mq => mq.val (states i)) (g (run (states i).table)) := _root_.NPOracle.QuantumQuery.GateCompile.uq1_signedDAG_to_ordered D g hA p

theorem qgateUq1PosetToOrdered {G P : Type} [PartialOrder P] [OrderBot P] [Fintype P]
    {lib : Library G} {wires : Nat} (g : P → Bool)
    (p : GateQueryProgram lib (PosetMonotoneQuestion P) wires) :
    ∃ (key : PosetMonotoneQuestion P → Fin (posetAlternationDegree g + 2))
      (states : Fin (posetAlternationDegree g + 1) → P),
      let q := p.rekey key
      q.totalWires = p.totalWires ∧ q.workspaceWires = p.workspaceWires ∧
      q.gateCount = p.gateCount ∧ q.rounds = p.rounds ∧
      q.schedule = p.schedule ∧ q.totalQueries = p.totalQueries ∧
      ∀ i, q.successProb (thresholdAnswer i) (Bool.xor (g ⊥) (parityLabel i)) =
        p.successProb (fun mq => mq.val (states i)) (g (states i)) := _root_.NPOracle.QuantumQuery.GateCompile.uq1_poset_to_ordered g p

theorem qgateUq1PosetGateLeOrdered {G P : Type} [PartialOrder P] [OrderBot P] [Fintype P]
    {lib : Library G} {wires : Nat} (g : P → Bool)
    (p : GateQueryProgram lib (PosetMonotoneQuestion P) wires) (rate : ℝ)
    (hs : ∀ s : P, rate ≤ p.successProb (fun mq => mq.val s) (g s)) :
    LinearBitAchieves (posetAlternationDegree g) p.widthAt p.rounds rate := _root_.NPOracle.QuantumQuery.GateCompile.uq1_poset_gate_le_ordered g p rate hs

theorem qgateUq2GateSingleBatchUpper {G : Type} {lib : Library G} {a m wires : Nat} {rate : ℝ}
    (ha : 0 < a) (p : GateQueryProgram lib (Fin (a + 2)) wires)
    (hr : p.rounds = 1) (hm : p.widthAt 0 = m)
    (hs : ∀ i : Fin (a + 1), rate ≤ p.successProb (thresholdAnswer i) (parityLabel i)) :
    ∃ w : LegalWord (retainedRank a) m → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧
      rate ≤ spectrumParityScore (mixedSpectrum w) := _root_.NPOracle.QuantumQuery.GateCompile.uq2_gate_single_batch_upper ha p hr hm hs

theorem qgateUq2AllUnitaryIffSpectrum {a m : Nat} {rate : ℝ} (ha : 0 < a) :
    GateAchieves allUnitaryLib (thresholdAnswer (a := a)) parityLabel (fun _ => m) 1 rate ↔
      ∃ w : LegalWord (retainedRank a) m → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧
        rate ≤ spectrumParityScore (mixedSpectrum w) := _root_.NPOracle.QuantumQuery.GateCompile.uq2_allUnitary_iff_spectrum ha

theorem qgateUq3GateOneQueryUpper {G : Type} {lib : Library G} {a wires : Nat} {rate : ℝ}
    (ha : 0 < a) (p : GateQueryProgram lib (Fin (a + 2)) wires)
    (hr : p.rounds = 1) (hm : p.widthAt 0 = 1)
    (hs : ∀ i : Fin (a + 1), rate ≤ p.successProb (thresholdAnswer i) (parityLabel i)) :
    rate ≤ oneQueryCosecantScore (retainedRank a) := _root_.NPOracle.QuantumQuery.GateCompile.uq3_gate_one_query_upper ha p hr hm hs

theorem qgateUq3AllUnitaryIffCosecant {a : Nat} {rate : ℝ} (ha : 0 < a) :
    GateAchieves allUnitaryLib (thresholdAnswer (a := a)) parityLabel (fun _ => 1) 1 rate ↔
      rate ≤ oneQueryCosecantScore (retainedRank a) := _root_.NPOracle.QuantumQuery.GateCompile.uq3_allUnitary_iff_cosecant ha

theorem qgateUq4GateBoundedErrorLower {G : Type} {lib : Library G} {a m wires : Nat} {ε : ℝ}
    (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (p : GateQueryProgram lib (Fin (a + 2)) wires)
    (hr : p.rounds = 1) (hm : p.widthAt 0 = m)
    (hs : ∀ i : Fin (a + 1), 1 - ε ≤ p.successProb (thresholdAnswer i) (parityLabel i)) :
    ((2 * ((a + 1) / 2) : Nat) : ℝ) * (1 - 2 * Real.sqrt (ε * (1 - ε))) / 2 ≤ m := _root_.NPOracle.QuantumQuery.GateCompile.uq4_gate_bounded_error_lower hε hhalf p hr hm hs

theorem qgateUq4GateExactLower {G : Type} {lib : Library G} {a m wires : Nat}
    (p : GateQueryProgram lib (Fin (a + 2)) wires)
    (hr : p.rounds = 1) (hm : p.widthAt 0 = m)
    (hs : ∀ i : Fin (a + 1), 1 ≤ p.successProb (thresholdAnswer i) (parityLabel i)) :
    (a + 1) / 2 ≤ m := _root_.NPOracle.QuantumQuery.GateCompile.uq4_gate_exact_lower p hr hm hs

theorem qgateUq5GateGramSdpUpper {G : Type} {lib : Library G} {a wires : Nat} {rate : ℝ}
    (p : GateQueryProgram lib (Fin (a + 2)) wires)
    (hs : ∀ i : Fin (a + 1), rate ≤ p.successProb (thresholdAnswer i) (parityLabel i)) :
    Nonempty (FeasiblePoint a p.widthAt p.rounds rate) := _root_.NPOracle.QuantumQuery.GateCompile.uq5_gate_gram_sdp_upper p hs

theorem qgateUq5AllUnitaryIffGramSdp (a : Nat) (width : Nat → Nat) (r : Nat) (rate : ℝ) :
    GateAchieves allUnitaryLib (thresholdAnswer (a := a)) parityLabel width r rate ↔
      Nonempty (FeasiblePoint a width r rate) := _root_.NPOracle.QuantumQuery.GateCompile.uq5_allUnitary_iff_gram_sdp a width r rate

theorem qgateUq6GateIntervalLower {G : Type} {lib : Library G} {a wires : Nat} {γ : ℝ}
    (hγ : 0 < γ) (p : GateQueryProgram lib (Fin (a + 2)) wires) (hr : 0 < p.rounds)
    (hs : ∀ i : Fin (a + 1), 1 / 2 + γ ≤ p.successProb (thresholdAnswer i) (parityLabel i)) :
    a + 1 < 2 * (∏ t ∈ Finset.range p.rounds, intervalParts p.rounds (p.widthAt t) γ) := _root_.NPOracle.QuantumQuery.GateCompile.uq6_gate_interval_lower hγ p hr hs

theorem qgateUq6GateBudgetLower {G : Type} {lib : Library G} {a wires : Nat} {γ : ℝ}
    (hγ : 0 < γ) (p : GateQueryProgram lib (Fin (a + 2)) wires) (hr : 0 < p.rounds)
    (hs : ∀ i : Fin (a + 1), 1 / 2 + γ ≤ p.successProb (thresholdAnswer i) (parityLabel i)) :
    (p.rounds : ℝ) * ((((a : ℝ) + 1) / 2) ^ (1 / (p.rounds : ℝ)) /
      (16 * (p.rounds : ℝ) ^ 2 / γ ^ 2 + 1) - 1) < (p.totalQueries : ℝ) := _root_.NPOracle.QuantumQuery.GateCompile.uq6_gate_budget_lower hγ p hr hs

theorem qgateUq6GatePowerLower {G : Type} {lib : Library G} {a wires : Nat} {γ : ℝ}
    (hγ : 0 < γ) (p : GateQueryProgram lib (Fin (a + 2)) wires) (hr : 0 < p.rounds)
    (hs : ∀ i : Fin (a + 1), 1 / 2 + γ ≤ p.successProb (thresholdAnswer i) (parityLabel i))
    (hsize : 2 * (2 * (16 * (p.rounds : ℝ) ^ 2 / γ ^ 2 + 1)) ^ p.rounds ≤ (a : ℝ) + 1) :
    (p.rounds : ℝ) * ((((a : ℝ) + 1) / 2) ^ (1 / (p.rounds : ℝ))) /
      (2 * (16 * (p.rounds : ℝ) ^ 2 / γ ^ 2 + 1)) < (p.totalQueries : ℝ) := _root_.NPOracle.QuantumQuery.GateCompile.uq6_gate_power_lower hγ p hr hs hsize

theorem qgateUq7GateAdversaryLower {G : Type} {lib : Library G} {a wires : Nat} {ε : ℝ}
    (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (p : GateQueryProgram lib (Fin (a + 2)) wires)
    (hs : ∀ i : Fin (a + 1), 1 - ε ≤ p.successProb (thresholdAnswer i) (parityLabel i)) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * initialWeight a / (2 * (Real.pi + 1)) ≤
      ∑ t ∈ Finset.range p.rounds, (Nat.clog 2 (p.widthAt t + 1) : ℝ) := _root_.NPOracle.QuantumQuery.GateCompile.uq7_gate_adversary_lower hε hhalf p hs

theorem qgateUq7GateRoundBudgetLower {G : Type} {lib : Library G} {a wires : Nat} {ε : ℝ}
    (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (p : GateQueryProgram lib (Fin (a + 2)) wires) (hr : 0 < p.rounds)
    (hs : ∀ i : Fin (a + 1), 1 - ε ≤ p.successProb (thresholdAnswer i) (parityLabel i)) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * initialWeight a / (4 * (Real.pi + 1)) ≤
      (p.rounds : ℝ) * Real.logb 2 (1 + (p.totalQueries : ℝ) / (p.rounds : ℝ)) := _root_.NPOracle.QuantumQuery.GateCompile.uq7_gate_round_budget_lower hε hhalf p hr hs

theorem qgateUq7GatePolynomialRoundLower {G : Type} {lib : Library G} {a q d wires : Nat} {ε : ℝ}
    (hε : 0 ≤ ε) (hhalf : ε < 1 / 2)
    (p : GateQueryProgram lib (Fin (a + 2)) wires) (hr : 0 < p.rounds)
    (hs : ∀ i : Fin (a + 1), 1 - ε ≤ p.successProb (thresholdAnswer i) (parityLabel i))
    (hq : 2 ≤ q) (hqlog : 6 ≤ (q : ℝ) * Real.log 2)
    (hsize : 2 ^ q ≤ a + 1) (hm : p.totalQueries ≤ q ^ d) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * ((q : ℝ) * Real.log 2) /
      (8 * (Real.pi + 1) * ((d : ℝ) + 1) * Real.logb 2 q) ≤ (p.rounds : ℝ) := _root_.NPOracle.QuantumQuery.GateCompile.uq7_gate_polynomial_round_lower hε hhalf p hr hs hq hqlog hsize hm

end

section
open _root_.NPOracle.QuantumQuery
open _root_.NPOracle.QuantumQuery.GateCompile
open GateCircuit
open OracleDiagonal.QuantumOracleCircuit (Layout)

theorem qgateDeutschProgramResources (a d : Nat) :
    let p := deutschProgram a d
    p.rounds = 1 ∧
    p.totalQueries = (a + 1) / 2 ∧
    p.widthAt 0 = (a + 1) / 2 ∧
    p.totalWires = ((a + 1) / 2) * (d + 2) + 1 ∧
    p.workspaceWires = (a + 1) / 2 + 1 ∧
    p.gateCount = 7 * ((a + 1) / 2) + 2 * (deutschPairAddrGates a d).length ∧
    p.gateCount ≤ ((a + 1) / 2) * (4 * d + 7) ∧
    UsesOnlyXHCNOT p.prepare ∧
    ∀ s ∈ p.stages, UsesOnlyXHCNOT s.gates := _root_.NPOracle.QuantumQuery.GateCompile.deutschProgram_resources a d

theorem qgateDeutschProgramExact (a d : Nat) (hd : a + 2 ≤ 2 ^ d) (f : Fin (a + 2) → Bool) :
    (deutschProgram a d).successProb f
      ((List.finRange (deutschPairs a)).foldr
        (fun j acc => Bool.xor (Bool.xor (f ⟨2 * j.val + 1, by have := j.isLt; unfold deutschPairs at this; omega⟩)
          (f ⟨2 * j.val + 2, by have := j.isLt; unfold deutschPairs at this; omega⟩)) acc) false) = 1 := _root_.NPOracle.QuantumQuery.GateCompile.deutschProgram_exact a d hd f

theorem qgateDeutschProgramOrderedExact (a d : Nat) (hd : a + 2 ≤ 2 ^ d) (i : Fin (a + 1)) :
    (deutschProgram a d).successProb (thresholdAnswer i) (parityLabel i) = 1 := _root_.NPOracle.QuantumQuery.GateCompile.deutschProgram_ordered_exact a d hd i

theorem qgateUq4ElementaryExactIff (a : Nat) :
    GateAchieves elementaryLib (thresholdAnswer (a := a)) parityLabel (fun _ => (a + 1) / 2) 1 1 ∧
    ∀ {G : Type} (lib : Library G) (m : Nat),
      GateAchieves lib (thresholdAnswer (a := a)) parityLabel (fun _ => m) 1 1 → (a + 1) / 2 ≤ m := _root_.NPOracle.QuantumQuery.GateCompile.uq4_elementary_exact_iff a

theorem qgateIntervalGateProgramExact {a r d : Nat} {width : Nat → Nat}
    (hc : a + 1 ≤ ∏ t : Fin r, (width t.val + 1)) (hd : a + 2 ≤ 2 ^ d) (i : Fin (a + 1)) :
    (intervalGateProgram a width r d).successProb (thresholdAnswer i) (parityLabel i) = 1 := _root_.NPOracle.QuantumQuery.GateCompile.intervalGateProgram_exact hc hd i

theorem qgateUq6ElementaryBalancedUpper {a r m : Nat} (hb : a + 1 ≤ balancedCapacity r m) :
    let d := Nat.clog 2 (a + 2)
    ∃ (width : Nat → Nat),
      let p := intervalGateProgram a width r d
      p.rounds = r ∧
      p.totalQueries ≤ m ∧
      p.totalWires = 2 * p.totalQueries + maxWidthPrefix width r * d + 1 ∧
      p.gateCount ≤ (2 * p.totalQueries * d + 1) * (2 ^ p.totalQueries * (4 * p.totalQueries + 1)) ∧
      UsesOnlyClassical p.prepare ∧
      (∀ s ∈ p.stages, UsesOnlyClassical s.gates) ∧
      ∀ i : Fin (a + 1), p.successProb (thresholdAnswer i) (parityLabel i) = 1 := _root_.NPOracle.QuantumQuery.GateCompile.uq6_elementary_balanced_upper hb

end

section
open _root_.NPOracle.OracleDiagonal
open _root_.NPOracle.OracleDiagonal.QuantumReplace
open QuantumQuery QuantumQuery.GateCircuit QuantumQuery.GateCompile QuantumOracleCircuit
open UniformQuantumCircuit OrderedGramSDP OrderedWitness

theorem qrepProgramM4MinimaxTransfer {G V C : Type} {lib : Library G} {wires : Nat}
    (verifiers : VerifierLibrary V C) (p : Program lib V wires) (q : Nat) (bg : Oracle)
    (rate : ℝ)
    (hs : ∀ i : Fin ((2 ^ q - 1) + 1), rate ≤
      ∑ z : Witnesses (2 ^ q - 1) (2 ^ (4 * q)), uniformPrior _ z *
        p.score verifiers q (install q bg (witnessPayload q (OrderedWitness.active i) z))) :
    LinearBitAchieves (2 ^ q - 1) (fun t => if (p.stage t).direct then 0 else (p.stage t).layout.width)
      p.stages.length
      (rate - ∑ t ∈ Finset.range p.stages.length,
        2 * Real.sqrt ((p.stage t).layout.width * ((p.stage t).budget verifiers : ℝ) / (2 ^ (4 * q) : Nat))) := _root_.NPOracle.OracleDiagonal.QuantumReplace.program_m4_minimax_transfer verifiers p q bg rate hs

theorem qrepGateWitnessM4PosetTransfer {G S : Type} [PartialOrder S] [OrderBot S] [Fintype S]
    {lib : Library G} {labels marks wires : Nat}
    (g : S → Bool) (active : S → Fin labels → Prop)
    (hm : ∀ ⦃F H⦄, F ≤ H → ∀ i, active F i → active H i)
    (p : GateQueryProgram lib (WitnessQuestion labels marks) wires)
    (direct : Nat → Bool) (budget : Nat → Nat)
    (hbdd : ∀ t < p.stages.length, ∀ s, p.stages[t]? = some s → ∀ u, (s.decode u).cost ≤ budget t)
    (hdir : ∀ t < p.stages.length, direct t = true → ∀ s, p.stages[t]? = some s →
      ∀ u, ∃ addr, s.decode u = .member addr)
    (hmarks : 0 < marks) (rate : ℝ)
    (hs : ∀ F : S, rate ≤
      ∑ z : Witnesses labels marks, uniformPrior _ z *
        p.successProb (fun q => q.answer (active F) z) (g F)) :
    LinearBitAchieves (posetAlternationDegree g)
      (fun t => if direct t then 0 else p.widthAt t) p.rounds
      (rate - ∑ t ∈ Finset.range p.rounds,
        2 * Real.sqrt ((p.widthAt t : ℝ) * (budget t : ℝ) / marks)) := _root_.NPOracle.OracleDiagonal.QuantumReplace.gate_witness_m4_poset_transfer g active hm p direct budget hbdd hdir hmarks rate hs

theorem qrepReadCircuitReplaceCircuitCode {G V : Type} [Encodable G] [Encodable V]
    {lib : Library G} {wires : Nat} {raw : CircuitCode} {p : Program lib V wires}
    (hp : readCircuit lib raw = some ⟨wires, p⟩)
    (fixedAction : Nat → State wires →ₗᵢ[ℂ] State wires) :
    ∃ rp : Program (replaceLib lib wires fixedAction) V wires,
      readCircuit (replaceLib lib wires fixedAction) (replaceCircuitCode raw) = some ⟨wires, rp⟩ ∧
      rp.paidRounds = p.paidRounds ∧
      rp.stages.length = p.paidRounds ∧
      rp.gateCount = p.gateCount + directStageCount p := _root_.NPOracle.OracleDiagonal.QuantumReplace.readCircuit_replaceCircuitCode hp fixedAction

theorem qrepReplaceProgramWitnessSpec {G S : Type} [PartialOrder S] {lib : Library G}
    {labels marks a wires : Nat}
    (active : S → Fin labels → Prop) (F : S) (i : Fin (a + 1))
    (p : GateQueryProgram lib (WitnessQuestion labels marks) wires)
    (direct : Nat → Bool) (z : Witnesses labels marks)
    (cutFn : (t : Nat) → (s : GateStage lib (WitnessQuestion labels marks) wires) →
      Bits s.layout.addressBits → Fin (a + 2))
    (hdir : ∀ t < p.stages.length, direct t = true → ∀ s, p.stages[t]? = some s →
      ∀ u, ∃ addr, s.decode u = .member addr)
    (hcut : ∀ t < p.stages.length, direct t = false → ∀ s, p.stages[t]? = some s →
      0 < s.layout.width → ∀ u,
        thresholdAnswer i (cutFn t s u) = (s.decode u).monotoneAnswer (· ≤ ·) active F z) :
    let rp := replaceProgramWitness p direct z cutFn
    rp.totalWires = wires ∧
    rp.schedule = gatePaidSchedule p direct ∧
    rp.rounds = (gatePaidSchedule p direct).length ∧
    rp.gateCount = p.gateCount + gateDirectCount p direct ∧
    rp.state (thresholdAnswer i) =
      p.state (fun q => q.monotoneAnswer (· ≤ ·) active F z) := _root_.NPOracle.OracleDiagonal.QuantumReplace.replaceProgramWitness_spec active F i p direct z cutFn hdir hcut

theorem qrepProgramM4OptimumBound {G V C : Type} {lib : Library G} {wires : Nat}
    (verifiers : VerifierLibrary V C) (p : Program lib V wires) (q : Nat) (bg : Oracle) :
    ∃ best : ℝ,
      (∀ r, LinearBitAchieves (2 ^ q - 1)
          (fun t => if (p.stage t).direct then 0 else (p.stage t).layout.width)
          p.stages.length r ↔ r ≤ best) ∧
      ∀ rate : ℝ,
        (∀ i : Fin ((2 ^ q - 1) + 1), rate ≤
          ∑ z : Witnesses (2 ^ q - 1) (2 ^ (4 * q)), uniformPrior _ z *
            p.score verifiers q (install q bg (witnessPayload q (OrderedWitness.active i) z))) →
        rate ≤ best + ∑ t ∈ Finset.range p.stages.length,
          2 * Real.sqrt ((p.stage t).layout.width * ((p.stage t).budget verifiers : ℝ) / (2 ^ (4 * q) : Nat)) := _root_.NPOracle.OracleDiagonal.QuantumReplace.program_m4_optimum_bound verifiers p q bg

theorem qrepPrimrecReplaceCircuitCode : Primrec replaceCircuitCode := _root_.NPOracle.OracleDiagonal.QuantumReplace.primrec_replaceCircuitCode

theorem qrepUniformReplaceCode {G V : Type} [Encodable G] [Encodable V]
    (lib : Library G) (code : Nat.Partrec.Code) (htot : TotalCircuitCode (V := V) lib code) :
    ∃ code' : Nat.Partrec.Code,
      ∀ q : Nat,
        ∃ (num' : Nat) (raw : CircuitCode),
          num' ∈ code'.eval q ∧
          Encodable.decode num' = some (replaceCircuitCode raw) ∧
          let c := circuitAt (V := V) lib code q
          readCircuit (V := V) lib raw = some c ∧
          ∀ fixedAction : Nat → State c.1 →ₗᵢ[ℂ] State c.1,
            ∃ rp : Program (replaceLib lib c.1 fixedAction) V c.1,
              readCircuit (replaceLib lib c.1 fixedAction) (replaceCircuitCode raw) = some ⟨c.1, rp⟩ ∧
              rp.paidRounds = c.2.paidRounds ∧
              rp.stages.length = c.2.paidRounds ∧
              rp.gateCount = c.2.gateCount + directStageCount c.2 := _root_.NPOracle.OracleDiagonal.QuantumReplace.uniform_replace_code lib code htot

end

section
open _root_.NPOracle.OracleDiagonal
open _root_.NPOracle.OracleDiagonal.QuantumReplace
open QuantumQuery QuantumQuery.GateCircuit QuantumQuery.GateCompile QuantumOracleCircuit
open UniformQuantumCircuit OrderedGramSDP OrderedWitness

theorem qrepThresholdVerifierLibraryAtMostOneTest (n : Nat) (word : Word)
    (tests : ClockedVerifier.Tests)
    (hm : tests ∈ ClockedVerifier.traces (thresholdVerifierLibrary.step ())
      (thresholdVerifierLibrary.space () n) (thresholdVerifierLibrary.time () n)
      (thresholdVerifierLibrary.initial () word)) :
    tests.length ≤ 1 := _root_.NPOracle.OracleDiagonal.QuantumReplace.thresholdVerifierLibrary_at_most_one_test n word tests hm

theorem qrepThresholdVerifierLibraryAnswer (q n : Nat) (hqn : q ≤ n) (bits : Word) (O : Oracle) :
    (ClockedVerifier.query (thresholdVerifierLibrary.step ())
      (thresholdVerifierLibrary.time () n) (thresholdVerifierLibrary.space () n)
      (thresholdVerifierLibrary.initial () (ThresholdEncoding.unary q ++ bits))).answer O =
      layerThreshold q (ThresholdEncoding.readNat bits) O := _root_.NPOracle.OracleDiagonal.QuantumReplace.thresholdVerifierLibrary_answer q n hqn bits O

theorem qrepFrameBatchGatesLength (q : Nat) {wires n : Nat} (hw : wires ≤ n) (l : Layout wires)
    (hanc : wires + l.width * frameAddressBits q l.addressBits ≤ n) :
    (frameBatchGates q hw l hanc).length = l.width * (2 * q + 2 * l.addressBits + 1) := _root_.NPOracle.OracleDiagonal.QuantumReplace.frameBatchGates_length q hw l hanc

theorem qrepM6GateSandwich (q r : Nat) (width : Nat → Nat) :
    ∃ abstractBest : ℝ,
      (∀ rate, LinearBitAchieves (2 ^ q - 1) width r rate ↔ rate ≤ abstractBest) ∧
      (∃ (wires : Nat) (lp : Program (sumLib allUnitaryLib elementaryLib) Unit wires),
        lp.stages.length = r ∧ directStageCount lp = 0 ∧
        (∀ t < r, (lp.stage t).layout.width = width t ∧
          (lp.stage t).budget thresholdVerifierLibrary = 4 * frameAddressBits q (q + 1) + 1 ∧
          (lp.stage t).clock thresholdVerifierLibrary = 6 * frameAddressBits q (q + 1) + 1) ∧
        ∀ (bg : Oracle) (i : Fin ((2 ^ q - 1) + 1)) (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))),
          abstractBest ≤ lp.score thresholdVerifierLibrary q
            (install q bg (witnessPayload q (OrderedWitness.active i) z))) ∧
      (∀ {G V C : Type} {lib : Library G} {wires : Nat} (ver : VerifierLibrary V C)
          (p : Program lib V wires) (bg : Oracle) (rate : ℝ),
        p.stages.length = r →
        (∀ t < r, (if (p.stage t).direct then 0 else (p.stage t).layout.width) = width t) →
        (∀ i : Fin ((2 ^ q - 1) + 1), rate ≤
          ∑ z : Witnesses (2 ^ q - 1) (2 ^ (4 * q)), uniformPrior _ z *
            p.score ver q (install q bg (witnessPayload q (OrderedWitness.active i) z))) →
        rate ≤ min 1 (abstractBest + ∑ t ∈ Finset.range r,
          2 * Real.sqrt ((p.stage t).layout.width * (p.stage t).budget ver / (2 ^ (4 * q) : Nat)))) := _root_.NPOracle.OracleDiagonal.QuantumReplace.m6_gate_sandwich q r width

theorem qrepPrimrecLiftThresholdCircuitCode : Primrec₂ liftThresholdCircuitCode := _root_.NPOracle.OracleDiagonal.QuantumReplace.primrec_liftThresholdCircuitCode

end

section
open _root_.NPOracle.OracleDiagonal
open _root_.NPOracle.OracleDiagonal.QuantumTranslate
open QuantumQuery QuantumQuery.GateCircuit QuantumQuery.GateCompile
open QuantumOracleCircuit UniformQuantumCircuit QuantumReplace

theorem qtransCompileProgramSpec {G₁ G₂ V Ctx : Type} {lib₁ : Library G₁} {lib₂ : Library G₂}
    {wires : Nat} (C : LibraryCompilation lib₁ lib₂) (maxAux lenBound : Nat)
    (p : Program lib₁ V wires)
    (hprep : ∀ c ∈ p.prepare, C.aux c.gate ≤ maxAux)
    (hstages : ∀ s ∈ p.stages, ∀ c ∈ s.gates, C.aux c.gate ≤ maxAux)
    (hlp : ∀ c ∈ p.prepare, (C.impl c.gate).length ≤ lenBound)
    (hls : ∀ s ∈ p.stages, ∀ c ∈ s.gates, (C.impl c.gate).length ≤ lenBound) :
    let cp := compileProgram C maxAux p hprep hstages
    cp.stages.length = p.stages.length ∧
    cp.paidRounds = p.paidRounds ∧
    cp.gateCount ≤ lenBound * p.gateCount ∧
    (∀ (ver : VerifierLibrary V Ctx) (t : Nat),
      (cp.stage t).budget ver = (p.stage t).budget ver ∧
      (cp.stage t).clock ver = (p.stage t).clock ver) ∧
    (∀ (ver : VerifierLibrary V Ctx) (t : Nat) (O : Oracle),
      cp.state ver t O = padState (Nat.le_add_right wires maxAux) (p.state ver t O)) ∧
    (∀ (ver : VerifierLibrary V Ctx) (q : Nat) (O : Oracle),
      cp.score ver q O = p.score ver q O) := _root_.NPOracle.OracleDiagonal.QuantumTranslate.compileProgram_spec C maxAux lenBound p hprep hstages hlp hls

theorem qtransCompileGateQueryProgramSpec {G₁ G₂ Addr : Type} {lib₁ : Library G₁} {lib₂ : Library G₂}
    {wires : Nat} (C : LibraryCompilation lib₁ lib₂) (maxAux lenBound : Nat)
    (p : GateQueryProgram lib₁ Addr wires)
    (hprep : ∀ c ∈ p.prepare, C.aux c.gate ≤ maxAux)
    (hstages : ∀ s ∈ p.stages, ∀ c ∈ s.gates, C.aux c.gate ≤ maxAux)
    (hlp : ∀ c ∈ p.prepare, (C.impl c.gate).length ≤ lenBound)
    (hls : ∀ s ∈ p.stages, ∀ c ∈ s.gates, (C.impl c.gate).length ≤ lenBound) :
    let cp := compileGateQueryProgram C maxAux p hprep hstages
    cp.totalWires = wires + maxAux ∧
    cp.rounds = p.rounds ∧
    cp.schedule = p.schedule ∧
    cp.totalQueries = p.totalQueries ∧
    cp.gateCount ≤ lenBound * p.gateCount ∧
    (∀ f : Addr → Bool, cp.state f = padState (Nat.le_add_right wires maxAux) (p.state f)) ∧
    (∀ (f : Addr → Bool) (goal : Bool), cp.successProb f goal = p.successProb f goal) := _root_.NPOracle.OracleDiagonal.QuantumTranslate.compileGateQueryProgram_spec C maxAux lenBound p hprep hstages hlp hls

theorem qtransUqGateCompileAttainability {G Addr : Type} (lib : Library G) {wires : Nat}
    (p : GateQueryProgram allUnitaryLib Addr wires)
    (auxBound lenBound : Nat)
    (C : LibraryCompilation allUnitaryLib lib)
    (haux_p : ∀ c ∈ p.prepare, C.aux c.gate ≤ auxBound)
    (haux_s : ∀ s ∈ p.stages, ∀ c ∈ s.gates, C.aux c.gate ≤ auxBound)
    (hlen_p : ∀ c ∈ p.prepare, (C.impl c.gate).length ≤ lenBound)
    (hlen_s : ∀ s ∈ p.stages, ∀ c ∈ s.gates, (C.impl c.gate).length ≤ lenBound) :
    ∃ q : GateQueryProgram lib Addr (wires + auxBound),
      q.rounds = p.rounds ∧
      q.schedule = p.schedule ∧
      q.totalQueries = p.totalQueries ∧
      q.gateCount ≤ lenBound * p.gateCount ∧
      ∀ (f : Addr → Bool) (goal : Bool), q.successProb f goal = p.successProb f goal := _root_.NPOracle.OracleDiagonal.QuantumTranslate.uq_gate_compile_attainability lib p auxBound lenBound C haux_p haux_s hlen_p hlen_s

theorem qtransUqGateAchievesCompile {G S Addr : Type} {lib : Library G}
    {ans : S → Addr → Bool} {label : S → Bool} {width : Nat → Nat} {r : Nat} {rate : ℝ}
    (C : LibraryCompilation allUnitaryLib lib)
    (h : GateAchieves allUnitaryLib ans label width r rate) :
    GateAchieves lib ans label width r rate := _root_.NPOracle.OracleDiagonal.QuantumTranslate.uq_gateAchieves_compile C h

theorem qtransReadCircuitCompileCircuitCode {G₁ G₂ V : Type} [Encodable G₁] [Encodable G₂] [Encodable V]
    {lib₁ : Library G₁} {lib₂ : Library G₂} (C : UniformLibraryCompilation lib₁ lib₂)
    {raw : CircuitCode} {wires : Nat} {p : Program lib₁ V wires}
    (hp : readCircuit lib₁ raw = some ⟨wires, p⟩) :
    ∃ cp : Program lib₂ V (wires + C.auxBound),
      readCircuit lib₂ (compileCircuitCode C.arityOf C.codeMap C.auxBound raw) =
        some ⟨wires + C.auxBound, cp⟩ ∧
      cp.stages.length = p.stages.length ∧
      cp.paidRounds = p.paidRounds ∧
      cp.gateCount ≤ C.lenBound * p.gateCount ∧
      (∀ (Ctx : Type) (ver : VerifierLibrary V Ctx) (t : Nat),
        (cp.stage t).budget ver = (p.stage t).budget ver ∧
        (cp.stage t).clock ver = (p.stage t).clock ver) ∧
      (∀ (Ctx : Type) (ver : VerifierLibrary V Ctx) (q : Nat) (O : Oracle),
        cp.score ver q O = p.score ver q O) := _root_.NPOracle.OracleDiagonal.QuantumTranslate.readCircuit_compileCircuitCode C hp

theorem qtransComputableCompileCircuitCode (arityOf : Nat → Option Nat)
    (codeMap : Nat → Option (List GateCode)) (auxBound : Nat)
    (ha : Computable arityOf) (hc : Computable codeMap) :
    Computable (compileCircuitCode arityOf codeMap auxBound) := _root_.NPOracle.OracleDiagonal.QuantumTranslate.computable_compileCircuitCode arityOf codeMap auxBound ha hc

theorem qtransUniformLibraryCompileCode {G₁ G₂ V Ctx : Type} [Encodable G₁] [Encodable G₂] [Encodable V]
    {lib₁ : Library G₁} {lib₂ : Library G₂} (ver : VerifierLibrary V Ctx)
    (C : UniformLibraryCompilation lib₁ lib₂) (code : Nat.Partrec.Code)
    (htot : TotalCircuitCode (V := V) lib₁ code) :
    ∃ code' : Nat.Partrec.Code,
      TotalCircuitCode (V := V) lib₂ code' ∧
      (∀ q O, UniformQuantumCircuit.score lib₂ ver code' q O =
        UniformQuantumCircuit.score lib₁ ver code q O) ∧
      (PolynomialResources lib₁ ver code → PolynomialResources lib₂ ver code') ∧
      (SublogRounds (V := V) lib₁ code → SublogRounds (V := V) lib₂ code') ∧
      ∀ q, (circuitAt (V := V) lib₂ code' q).1 = (circuitAt (V := V) lib₁ code q).1 + C.auxBound ∧
        (circuitAt (V := V) lib₂ code' q).2.paidRounds = (circuitAt (V := V) lib₁ code q).2.paidRounds ∧
        (circuitAt (V := V) lib₂ code' q).2.gateCount ≤ C.lenBound * (circuitAt (V := V) lib₁ code q).2.gateCount := _root_.NPOracle.OracleDiagonal.QuantumTranslate.uniform_library_compile_code ver C code htot

theorem qtransUniformCircuitSeparationTransport {G₁ G₂ V Ctx : Type}
    [Encodable G₁] [Encodable G₂] [Encodable V]
    {lib₁ : Library G₁} {lib₂ : Library G₂} (ver : VerifierLibrary V Ctx)
    (C : UniformLibraryCompilation lib₁ lib₂) (O : Oracle)
    (hsep : ∀ gen : Nat.Partrec.Code, TotalCircuitCode (V := V) lib₂ gen →
      PolynomialResources lib₂ ver gen → SublogRounds (V := V) lib₂ gen →
      ∀ floor, ∃ q ≥ floor, UniformQuantumCircuit.score lib₂ ver gen q O < 2 / 3) :
    ∀ gen : Nat.Partrec.Code, TotalCircuitCode (V := V) lib₁ gen →
      PolynomialResources lib₁ ver gen → SublogRounds (V := V) lib₁ gen →
      ∀ floor, ∃ q ≥ floor, UniformQuantumCircuit.score lib₁ ver gen q O < 2 / 3 := _root_.NPOracle.OracleDiagonal.QuantumTranslate.uniform_circuit_separation_transport ver C O hsep

theorem qtransCompileVerifierProgramSpec {G V₁ C₁ V₂ C₂ : Type} {lib : Library G} {wires : Nat}
    {ver₁ : VerifierLibrary V₁ C₁} {ver₂ : VerifierLibrary V₂ C₂}
    (VC : VerifierCompilation ver₁ ver₂) (p : Program lib V₁ wires) :
    let cp := compileVerifierProgram VC p
    cp.stages.length = p.stages.length ∧
    cp.paidRounds = p.paidRounds ∧
    cp.gateCount = p.gateCount ∧
    directStageCount cp = directStageCount p ∧
    (∀ t O, cp.state ver₂ t O = p.state ver₁ t O) ∧
    (∀ q O, cp.score ver₂ q O = p.score ver₁ q O) := _root_.NPOracle.OracleDiagonal.QuantumTranslate.compileVerifierProgram_spec VC p

theorem qtransReadCircuitMapVerifierCircuitCode {G V₁ C₁ V₂ C₂ : Type}
    [Encodable G] [Encodable V₁] [Encodable V₂]
    {lib : Library G} {ver₁ : VerifierLibrary V₁ C₁} {ver₂ : VerifierLibrary V₂ C₂}
    (VC : UniformVerifierCompilation ver₁ ver₂) {raw : CircuitCode} {wires : Nat}
    {p : Program lib V₁ wires} (hp : readCircuit lib raw = some ⟨wires, p⟩) :
    readCircuit lib (mapVerifierCircuitCode VC.tagMap raw) =
      some ⟨wires, compileVerifierProgram VC.toVerifierCompilation p⟩ := _root_.NPOracle.OracleDiagonal.QuantumTranslate.readCircuit_mapVerifierCircuitCode VC hp

theorem qtransComputableMapVerifierCircuitCode (f : Nat → Nat) (hf : Computable f) :
    Computable (mapVerifierCircuitCode f) := _root_.NPOracle.OracleDiagonal.QuantumTranslate.computable_mapVerifierCircuitCode f hf

theorem qtransUniformVerifierCompileCode {G V₁ C₁ V₂ C₂ : Type}
    [Encodable G] [Encodable V₁] [Encodable V₂]
    (lib : Library G) {ver₁ : VerifierLibrary V₁ C₁} {ver₂ : VerifierLibrary V₂ C₂}
    (VC : UniformVerifierCompilation ver₁ ver₂) (code : Nat.Partrec.Code)
    (htot : TotalCircuitCode (V := V₁) lib code) :
    ∃ code' : Nat.Partrec.Code,
      TotalCircuitCode (V := V₂) lib code' ∧
      (∀ q O, UniformQuantumCircuit.score lib ver₂ code' q O =
        UniformQuantumCircuit.score lib ver₁ code q O) ∧
      (SublogRounds (V := V₁) lib code → SublogRounds (V := V₂) lib code') ∧
      (PolynomialResources lib ver₁ code →
        (∃ ea Na, ∀ q ≥ Na, ∀ s ∈ (circuitAt (V := V₁) lib code q).2.stages,
          s.layout.addressBits ≤ (q + 1) ^ ea) →
        PolynomialResources lib ver₂ code') := _root_.NPOracle.OracleDiagonal.QuantumTranslate.uniform_verifier_compile_code lib VC code htot

theorem qtransProgramToGateQuerySpec {G V C : Type} {lib : Library G} {wires : Nat}
    (ver : VerifierLibrary V C) (p : Program lib V wires) :
    let gp := programToGateQuery ver p
    gp.totalWires = wires ∧
    gp.gateCount = p.gateCount ∧
    gp.rounds = p.stages.length ∧
    gp.schedule = p.stages.map (fun s => s.layout.width) ∧
    (∀ O : Oracle, gp.state (fun q => q.answer O) = p.state ver p.stages.length O) ∧
    (∀ (q : Nat) (O : Oracle), gp.successProb (fun lq => lq.answer O) (orderedLayerLabel q O) =
      p.score ver q O) := _root_.NPOracle.OracleDiagonal.QuantumTranslate.programToGateQuery_spec ver p

theorem qtransGateQueryToPhasePlanSpec {G : Type} {lib : Library G} {a wires : Nat}
    (p : GateQueryProgram lib (Fin (a + 2)) wires) :
    ∃ Q : OrderedAdversary.PhasePlan (Bits wires) a (fun t => p.widthAt t),
      ∀ i : Fin (a + 1), Q.state p.rounds i = p.state (thresholdAnswer i) := _root_.NPOracle.OracleDiagonal.QuantumTranslate.gateQueryToPhasePlan_spec p

end

section
open _root_.NPOracle.OracleDiagonal
open _root_.NPOracle.OracleDiagonal.QuantumTranslate
open QuantumQuery QuantumQuery.GateCircuit QuantumQuery.GateCompile
open QuantumOracleCircuit UniformQuantumCircuit Relative Relative.Coherent QuantumReplace

theorem qtransReadCircuitGeneratorCircuitCode {G : Type} [Encodable G] (lib : Library G)
    (M : Relative.Coherent.Generator) (arityOf : Nat → Option Nat)
    (harity : ∀ k, arityOf k = (Encodable.decode k : Option G).map lib.arity) (q : Nat) :
    readCircuit (V := Unit) lib (generatorCircuitCode M arityOf q) =
      some ⟨(M.initial (List.replicate q true)).length,
        M.circuit (List.replicate q true) lib⟩ := _root_.NPOracle.OracleDiagonal.QuantumTranslate.readCircuit_generatorCircuitCode lib M arityOf harity q

theorem qtransComputableGeneratorCircuitCode (M : Relative.Coherent.Generator)
    (arityOf : Nat → Option Nat) (ha : Computable arityOf) :
    Computable (generatorCircuitCode M arityOf) := _root_.NPOracle.OracleDiagonal.QuantumTranslate.computable_generatorCircuitCode M arityOf ha

theorem qtransGeneratorToUniformCode {G : Type} [Encodable G] (lib : Library G)
    (M : Relative.Coherent.Generator) (arityOf : Nat → Option Nat)
    (harity : ∀ k, arityOf k = (Encodable.decode k : Option G).map lib.arity)
    (ha_comp : Computable arityOf) :
    ∃ code : Nat.Partrec.Code,
      TotalCircuitCode (V := Unit) lib code ∧
      PolynomialResources lib (Relative.Coherent.library M.verifier) code ∧
      (∀ q, circuitAt (V := Unit) lib code q =
        ⟨(M.initial (List.replicate q true)).length, M.circuit (List.replicate q true) lib⟩) ∧
      (∀ q O, UniformQuantumCircuit.score lib (Relative.Coherent.library M.verifier) code q O =
        M.success (List.replicate q true) lib O (orderedLayerLabel q O)) ∧
      (M.OneBatch lib → ∀ q, (circuitAt (V := Unit) lib code q).2.paidRounds ≤ 1) ∧
      (M.OneBatch lib → SublogRounds (V := Unit) lib code) ∧
      (M.FewBatches lib → SublogRounds (V := Unit) lib code) := _root_.NPOracle.OracleDiagonal.QuantumTranslate.generator_to_uniform_code lib M arityOf harity ha_comp

theorem qtransGeneratorToUniformCodeElementary (M : Relative.Coherent.Generator) :
    ∃ code : Nat.Partrec.Code,
      TotalCircuitCode (V := Unit) elementaryLib code ∧
      PolynomialResources elementaryLib (Relative.Coherent.library M.verifier) code ∧
      (∀ q O, UniformQuantumCircuit.score elementaryLib (Relative.Coherent.library M.verifier) code q O =
        M.success (List.replicate q true) elementaryLib O (orderedLayerLabel q O)) ∧
      (M.FewBatches elementaryLib → SublogRounds (V := Unit) elementaryLib code) := _root_.NPOracle.OracleDiagonal.QuantumTranslate.generator_to_uniform_code_elementary M

theorem qtransUniformSeparationImpliesRelativeFailures {G : Type} [Encodable G] (lib : Library G)
    (arityOf : Nat → Option Nat)
    (harity : ∀ k, arityOf k = (Encodable.decode k : Option G).map lib.arity)
    (ha_comp : Computable arityOf) :
    ∃ O : Oracle, ∀ M : Relative.Coherent.Generator, M.FewBatches lib → ∀ floor : Nat, ∃ q ≥ floor,
      M.success (List.replicate q true) lib O (orderedLayerLabel q O) < 2 / 3 := _root_.NPOracle.OracleDiagonal.QuantumTranslate.uniform_separation_implies_relative_failures lib arityOf harity ha_comp

theorem qtransCircuitTableSpecToGeneratorSpec {G : Type} [Encodable G] (lib : Library G)
    {M : Relative.Coherent.Generator} {f : Nat → CircuitCode} (hspec : CircuitTableSpec M f)
    (q : Nat) {c : (wires : Nat) × Program lib Unit wires}
    (hread : readCircuit (V := Unit) lib (f q) = some c) :
    (⟨(M.initial (List.replicate q true)).length, M.circuit (List.replicate q true) lib⟩ :
      (wires : Nat) × Program lib Unit wires) = c := _root_.NPOracle.OracleDiagonal.QuantumTranslate.CircuitTableSpec.toGenerator_spec lib hspec q hread

theorem qtransSingleCircuitGeneratorSpec {G : Type} [Encodable G] (lib : Library G)
    (V : Relative.Verifier) (raw : CircuitCode) {c : (wires : Nat) × Program lib Unit wires}
    (hread : readCircuit (V := Unit) lib raw = some c) :
    CircuitTableSpec (singleCircuitGenerator V raw) (fun _ => raw) ∧
    ∀ q, (⟨((singleCircuitGenerator V raw).initial (List.replicate q true)).length,
      (singleCircuitGenerator V raw).circuit (List.replicate q true) lib⟩ :
        (wires : Nat) × Program lib Unit wires) = c := _root_.NPOracle.OracleDiagonal.QuantumTranslate.singleCircuitGenerator_spec lib V raw hread

end
section
open _root_.NPOracle.QuantumQuery _root_.NPOracle.QuantumQuery.GateCompile GateCircuit
theorem qgateUq1OrderedToSignedDAG {G : Type} {lib : Library G} {n a wires : Nat}
    (D : SignedDAG n) (g : Transcript n → Bool) (hA : IsRank D g (topSystem n) a)
    (p : GateQueryProgram lib (Fin (a + 2)) wires) :
    ∃ key : Fin (a + 2) → MonotoneQuestion D,
      let q := p.rekey key
      q.totalWires = p.totalWires ∧ q.workspaceWires = p.workspaceWires ∧
      q.gateCount = p.gateCount ∧ q.rounds = p.rounds ∧
      q.schedule = p.schedule ∧ q.totalQueries = p.totalQueries ∧
      ∀ (s : CompatibleSystem D) (r : Nat), IsRank D g s.table r →
        ∃ hr : r < a + 1,
          q.successProb (fun mq => mq.val s) (Bool.xor (g (zeroTranscript n)) (g (run s.table))) =
            p.successProb (thresholdAnswer ⟨r, hr⟩) (parityLabel ⟨r, hr⟩) := by
  obtain ⟨key, h1, h2, h3, h4, h5, h6, h7⟩ := _root_.NPOracle.QuantumQuery.GateCompile.uq1_ordered_to_signedDAG D g hA p
  refine ⟨key, h1, h2, h3, h4, h5, h6, fun s r hr => ?_⟩
  have hle : r ≤ a := hA.2 r (rank_monotone (fun _ _ _ => trivial) hr.1)
  have hcr := canonicalRank_spec g s
  have heq : canonicalRank g s = r := Nat.le_antisymm (hr.2 _ hcr.1) (hcr.2 _ hr.1)
  exact ⟨Nat.lt_succ_of_le hle, (h7 s).trans (by simp [heq])⟩
end

section
open _root_.NPOracle.QuantumQuery _root_.NPOracle.QuantumQuery.GateCompile GateCircuit
theorem qgateUq1OrderedToPoset {G P : Type} [PartialOrder P] [OrderBot P] [Fintype P]
    {lib : Library G} {wires : Nat} (g : P → Bool)
    (p : GateQueryProgram lib (Fin (posetAlternationDegree g + 2)) wires) :
    ∃ key : Fin (posetAlternationDegree g + 2) → PosetMonotoneQuestion P,
      let q := p.rekey key
      q.totalWires = p.totalWires ∧ q.workspaceWires = p.workspaceWires ∧
      q.gateCount = p.gateCount ∧ q.rounds = p.rounds ∧
      q.schedule = p.schedule ∧ q.totalQueries = p.totalQueries ∧
      ∀ s : P, ∃ hr : posetAlternationRank g s < posetAlternationDegree g + 1,
        q.successProb (fun mq => mq.val s) (Bool.xor (g ⊥) (g s)) =
          p.successProb (thresholdAnswer ⟨posetAlternationRank g s, hr⟩)
            (parityLabel ⟨posetAlternationRank g s, hr⟩) := by
  obtain ⟨key, h1, h2, h3, h4, h5, h6, h7⟩ := _root_.NPOracle.QuantumQuery.GateCompile.uq1_ordered_to_poset g p
  exact ⟨key, h1, h2, h3, h4, h5, h6, fun s => ⟨Nat.lt_succ_of_le (poset_rank_le_degree g s), h7 s⟩⟩
end

section
open _root_.NPOracle.QuantumQuery _root_.NPOracle.QuantumQuery.GateCompile GateCircuit
theorem qgateUq1ReversibleAddressRemapGadget {n k m : Nat} (inp : Fin k → Fin n)
    (out : Fin m → Fin n) (anc : List (Fin n)) (f : Bits k → Bits m)
    (hinj : Function.Injective inp) (hout : Function.Injective out)
    (hio : ∀ i j, inp i ≠ out j) (hand : anc.Nodup) (hoa : ∀ j, out j ∉ anc)
    (hia : ∀ i, inp i ∉ anc) (hlen : k ≤ anc.length + 2) :
    (lookupGates inp out anc f).length ≤ m * (2 ^ k * (4 * k + 1)) ∧
    UsesOnlyClassical (lookupGates inp out anc f) ∧
    (∀ ψ : State n, eval (lookupGates inp out anc f).reverse (eval (lookupGates inp out anc f) ψ) = ψ) ∧
    (∀ (ψ : State n), (∀ b, ¬ (∀ a ∈ anc, b a = false) → ψ b = 0) →
      ∀ b, eval (lookupGates inp out anc f) ψ b =
        if @decide (∀ a ∈ anc, b a = false) (Classical.propDecidable _) then
          ψ (fun w => if h : ∃ j : Fin m, out j = w then Bool.xor (b w) (f (b ∘ inp) h.choose) else b w)
        else 0) := _root_.NPOracle.QuantumQuery.GateCompile.uq1_reversible_address_remap_gadget inp out anc f hinj hout hio hand hoa hia hlen
end

section
open _root_.NPOracle.QuantumQuery _root_.NPOracle.QuantumQuery.GateCompile GateCircuit
theorem qgateCompileClassicalScheduleSpec {a r : Nat} {width : Nat → Nat}
    (S : ClassicalSchedule a width r) (d : Nat) (hd : a + 2 ≤ 2 ^ d)
    (f : Fin (a + 2) → Bool) :
    let p := compileClassicalSchedule S d
    let M := ∑ t ∈ Finset.range r, width t
    p.rounds = r ∧
    (∀ t < r, p.widthAt t = width t) ∧
    p.totalQueries = M ∧
    p.totalWires = 2 * M + maxWidthPrefix width r * d + 1 ∧
    p.gateCount ≤ (2 * M * d + 1) * (2 ^ M * (4 * M + 1)) ∧
    UsesOnlyClassical p.prepare ∧
    (∀ s ∈ p.stages, UsesOnlyClassical s.gates) ∧
    p.successProb f ((ClassicalBitSchedule.mk S.ask S.output).eval f) = 1 := _root_.NPOracle.QuantumQuery.GateCompile.compileClassicalSchedule_spec S d hd f
end

section
open _root_.NPOracle.OracleDiagonal _root_.NPOracle.OracleDiagonal.QuantumReplace QuantumQuery QuantumQuery.GateCircuit QuantumQuery.GateCompile QuantumOracleCircuit UniformQuantumCircuit OrderedWitness
theorem qrepReplaceProgramSpec {G V C : Type} {lib : Library G} {wires : Nat}
    (verifiers : VerifierLibrary V C) (p : Program lib V wires) (q : Nat) (bg : Oracle)
    (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))) :
    ∃ (cutMap : ∀ _t : Nat, ∀ s : Stage lib V wires, Bits s.layout.addressBits → Fin ((2 ^ q - 1) + 2))
      (sched : WitnessSchedule (Bits wires) (2 ^ q - 1) (2 ^ (4 * q))),
      let rp := replaceProgram p q bg z cutMap
      rp.totalWires = wires ∧
      rp.rounds = p.paidRounds ∧
      rp.schedule = paidSchedule p ∧
      rp.gateCount = p.gateCount + directStageCount p ∧
      (∀ i : Fin ((2 ^ q - 1) + 1),
        rp.state (thresholdAnswer i) =
          runPrefix (sched.simulate (· ≤ ·) OrderedWitness.active i) (fun _ => sched.initial)
            p.stages.length z) ∧
      (∀ (i : Fin ((2 ^ q - 1) + 1)) (z' : Witnesses (2 ^ q - 1) (2 ^ (4 * q))) (t : Nat),
        p.state verifiers t (install q bg (witnessPayload q (OrderedWitness.active i) z')) =
          runPrefix (sched.original (OrderedWitness.active i)) (fun _ => sched.initial) t z') := by
  refine ⟨fun _ => monotoneStageCut verifiers q bg z, programWitnessSchedule verifiers p q bg, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := _root_.NPOracle.OracleDiagonal.QuantumReplace.replaceProgram_spec verifiers p q bg z
  exact ⟨h1, h2, h3, h4, h5, fun i z' t => _root_.NPOracle.OracleDiagonal.QuantumTranslate.programToWitnessSchedule_spec verifiers p q bg i z' t⟩
end

section
open _root_.NPOracle.OracleDiagonal _root_.NPOracle.OracleDiagonal.QuantumReplace QuantumQuery QuantumQuery.GateCircuit QuantumQuery.GateCompile QuantumOracleCircuit UniformQuantumCircuit OrderedWitness
theorem qrepReplaceProgramElementarySpec {G V C : Type} {lib : Library G} {wires : Nat}
    (verifiers : VerifierLibrary V C) (p : Program lib V wires) (q : Nat) (bg : Oracle)
    (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))) :
    ∃ (cutMap : ∀ _t : Nat, ∀ s : Stage lib V wires, Bits s.layout.addressBits → Fin ((2 ^ q - 1) + 2))
      (sched : WitnessSchedule (Bits wires) (2 ^ q - 1) (2 ^ (4 * q))),
      let rp := replaceProgramElementary p q bg z cutMap
      rp.totalWires = wires + maxDirectAddressBits p ∧
      rp.rounds = p.paidRounds ∧
      rp.schedule = paidSchedule p ∧
      rp.gateCount ≤ p.gateCount +
        ((p.stages.filter fun s => s.direct).map fun s =>
          s.layout.width * (2 ^ s.layout.addressBits * (4 * s.layout.addressBits + 1))).sum ∧
      ∀ i : Fin ((2 ^ q - 1) + 1),
        rp.state (thresholdAnswer i) =
          padState (Nat.le_add_right wires (maxDirectAddressBits p))
            (runPrefix (sched.simulate (· ≤ ·) OrderedWitness.active i) (fun _ => sched.initial)
              p.stages.length z) := ⟨fun _ => monotoneStageCut verifiers q bg z, programWitnessSchedule verifiers p q bg,
  _root_.NPOracle.OracleDiagonal.QuantumReplace.replaceProgramElementary_spec verifiers p q bg z⟩
end

section
open _root_.NPOracle.OracleDiagonal _root_.NPOracle.OracleDiagonal.QuantumReplace QuantumQuery QuantumQuery.GateCircuit QuantumQuery.GateCompile QuantumOracleCircuit UniformQuantumCircuit OrderedWitness
theorem qrepLiftOrderedBinaryProgramSpec (q : Nat) {G : Type} {lib : Library G} {wires : Nat}
    (p : GateQueryProgram lib (Fin ((2 ^ q - 1) + 2)) wires)
    (hdec : ∀ s ∈ p.stages, s.decode = binaryCutDecode (2 ^ q - 1) s.layout.addressBits) :
    ∃ (hw : ∀ s ∈ p.stages, s.layout.width ≤ p.maxWidth)
      (hd : ∀ s ∈ p.stages, s.layout.addressBits ≤ p.maxAddressBits),
      let lp := liftOrderedBinaryProgram q p hw hd
      lp.stages.length = p.rounds ∧
      directStageCount lp = 0 ∧
      lp.paidRounds ≤ p.rounds ∧
      (∀ t (ht : t < p.stages.length), (lp.stage t).layout.width = (p.stages[t]'ht).layout.width ∧
        (lp.stage t).budget thresholdVerifierLibrary = 4 * frameAddressBits q (p.stages[t]'ht).layout.addressBits + 1 ∧
        (lp.stage t).clock thresholdVerifierLibrary = 6 * frameAddressBits q (p.stages[t]'ht).layout.addressBits + 1) ∧
      lp.gateCount = p.gateCount + 2 * (p.stages.map fun s => s.layout.width * (2 * q + 2 * s.layout.addressBits + 1)).sum ∧
      (∀ O : Oracle,
        lp.state thresholdVerifierLibrary lp.stages.length O =
          padState (Nat.le_add_right wires (p.maxWidth * frameAddressBits q p.maxAddressBits))
            (p.state fun cut => layerThreshold q cut.val O)) ∧
      (∀ (bg : Oracle) (i : Fin ((2 ^ q - 1) + 1)) (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))),
        lp.score thresholdVerifierLibrary q (install q bg (witnessPayload q (OrderedWitness.active i) z)) =
          p.successProb (thresholdAnswer i) (parityLabel i)) := ⟨p.width_le_maxWidth, p.addressBits_le_maxAddressBits,
  _root_.NPOracle.OracleDiagonal.QuantumReplace.liftOrderedBinaryProgram_spec q p hdec⟩
end

section
open _root_.NPOracle.OracleDiagonal _root_.NPOracle.OracleDiagonal.QuantumReplace QuantumQuery QuantumQuery.GateCircuit QuantumQuery.GateCompile QuantumOracleCircuit UniformQuantumCircuit OrderedWitness
theorem qrepLiftOrderedGeneralProgramSpec (q : Nat) {G : Type} {lib : Library G} {wires : Nat}
    (p : GateQueryProgram lib (Fin ((2 ^ q - 1) + 2)) wires) :
    ∃ hw : ∀ s ∈ p.stages, s.layout.width ≤ p.maxWidth,
      let fa := frameAddressBits q (q + 1)
      let lp := liftOrderedGeneralProgram q p hw
      lp.stages.length = p.rounds ∧
      directStageCount lp = 0 ∧
      (∀ t (ht : t < p.stages.length), (lp.stage t).layout.width = (p.stages[t]'ht).layout.width ∧
        (lp.stage t).budget thresholdVerifierLibrary = 4 * fa + 1 ∧
        (lp.stage t).clock thresholdVerifierLibrary = 6 * fa + 1) ∧
      (∀ O : Oracle,
        lp.state thresholdVerifierLibrary lp.stages.length O =
          padState (show wires ≤ wires + p.maxWidth * fa + p.maxAddressBits by omega)
            (p.state fun cut => layerThreshold q cut.val O)) ∧
      (∀ (bg : Oracle) (i : Fin ((2 ^ q - 1) + 1)) (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))),
        lp.score thresholdVerifierLibrary q (install q bg (witnessPayload q (OrderedWitness.active i) z)) =
          p.successProb (thresholdAnswer i) (parityLabel i)) := ⟨p.width_le_maxWidth, _root_.NPOracle.OracleDiagonal.QuantumReplace.liftOrderedGeneralProgram_spec q p⟩
end

section
open _root_.NPOracle.OracleDiagonal _root_.NPOracle.OracleDiagonal.QuantumReplace QuantumQuery QuantumQuery.GateCircuit QuantumQuery.GateCompile QuantumOracleCircuit UniformQuantumCircuit OrderedWitness
theorem qrepM6DeutschCircuitSpec (q : Nat) (hq : 1 ≤ q) :
    let a := 2 ^ q - 1
    let p := deutschProgram a (q + 1)
    ∃ (hw : ∀ s ∈ p.stages, s.layout.width ≤ p.maxWidth)
      (hd : ∀ s ∈ p.stages, s.layout.addressBits ≤ p.maxAddressBits),
      let lp := liftOrderedBinaryProgram q p hw hd
      lp.stages.length = 1 ∧
      directStageCount lp = 0 ∧
      lp.paidRounds = 1 ∧
      (lp.stage 0).layout.width = 2 ^ (q - 1) ∧
      (lp.stage 0).budget thresholdVerifierLibrary = 16 * q + 21 ∧
      (lp.stage 0).clock thresholdVerifierLibrary = 24 * q + 31 ∧
      ∀ (bg : Oracle) (i : Fin (a + 1)) (z : Witnesses a (2 ^ (4 * q))),
        lp.score thresholdVerifierLibrary q (install q bg (witnessPayload q (OrderedWitness.active i) z)) = 1 := ⟨(deutschProgram (2 ^ q - 1) (q + 1)).width_le_maxWidth, (deutschProgram (2 ^ q - 1) (q + 1)).addressBits_le_maxAddressBits,
  _root_.NPOracle.OracleDiagonal.QuantumReplace.m6_deutsch_circuit_spec q hq⟩
end

section
open _root_.NPOracle.OracleDiagonal _root_.NPOracle.OracleDiagonal.QuantumReplace QuantumQuery QuantumQuery.GateCircuit QuantumQuery.GateCompile QuantumOracleCircuit UniformQuantumCircuit OrderedWitness
theorem qrepReadCircuitLiftThresholdCircuitCode {G V : Type} [Encodable G] [Encodable V]
    {lib : Library G} {wires : Nat} (q : Nat) {raw : CircuitCode} {p : Program lib V wires}
    (hp : readCircuit lib raw = some ⟨wires, p⟩) :
    let gp : GateQueryProgram lib (Fin ((2 ^ q - 1) + 2)) wires :=
      ⟨p.input, p.prepare, p.stages.map fun s => ⟨s.layout, binaryCutDecode (2 ^ q - 1) s.layout.addressBits, s.gates⟩, p.output⟩
    ∃ (hw : ∀ s ∈ gp.stages, s.layout.width ≤ gp.maxWidth)
      (hd : ∀ s ∈ gp.stages, s.layout.addressBits ≤ gp.maxAddressBits),
      readCircuit (sumLib lib elementaryLib) (liftThresholdCircuitCode q raw) =
        some ⟨wires + gp.maxWidth * frameAddressBits q gp.maxAddressBits,
          liftOrderedBinaryProgram q gp hw hd⟩ := ⟨_, _, _root_.NPOracle.OracleDiagonal.QuantumReplace.readCircuit_liftThresholdCircuitCode q hp⟩
end

section
open _root_.NPOracle.OracleDiagonal _root_.NPOracle.OracleDiagonal.QuantumReplace QuantumQuery QuantumQuery.GateCircuit QuantumQuery.GateCompile QuantumOracleCircuit UniformQuantumCircuit OrderedWitness
theorem qrepUniformLiftThresholdCode {G V C : Type} [Encodable G] [Encodable V]
    (lib : Library G) (ver : VerifierLibrary V C) (code : Nat.Partrec.Code)
    (htot : TotalCircuitCode (V := V) lib code) :
    ∃ code' : Nat.Partrec.Code,
      TotalCircuitCode (V := Unit) (sumLib lib elementaryLib) code' ∧
      (∀ q,
        let c := circuitAt (V := V) lib code q
        let gp : GateQueryProgram lib (Fin ((2 ^ q - 1) + 2)) c.1 :=
          ⟨c.2.input, c.2.prepare, c.2.stages.map fun s =>
            ⟨s.layout, binaryCutDecode (2 ^ q - 1) s.layout.addressBits, s.gates⟩, c.2.output⟩
        ∃ (hw : ∀ s ∈ gp.stages, s.layout.width ≤ gp.maxWidth)
          (hd : ∀ s ∈ gp.stages, s.layout.addressBits ≤ gp.maxAddressBits),
          circuitAt (V := Unit) (sumLib lib elementaryLib) code' q =
            ⟨c.1 + gp.maxWidth * frameAddressBits q gp.maxAddressBits,
              liftOrderedBinaryProgram q gp hw hd⟩) ∧
      (PolynomialResources lib ver code →
        (∀ q, ∀ s ∈ (circuitAt (V := V) lib code q).2.stages, s.layout.addressBits ≤ (circuitAt (V := V) lib code q).1) →
        PolynomialResources (sumLib lib elementaryLib) thresholdVerifierLibrary code') ∧
      ((∀ δ : ℝ, 0 < δ → ∃ cutoff : Nat, ∀ q ≥ cutoff,
          ((circuitAt (V := V) lib code q).2.stages.length : ℝ) * Real.log ((q : ℝ) + 1) ≤ δ * (q : ℝ)) →
        SublogRounds (V := Unit) (sumLib lib elementaryLib) code') := by
  obtain ⟨code', h1, h2, h3, h4⟩ := _root_.NPOracle.OracleDiagonal.QuantumReplace.uniform_liftThreshold_code lib ver code htot
  exact ⟨code', h1, fun q => ⟨_, _, h2 q⟩, h3, h4⟩
end

section
open _root_.NPOracle.OracleDiagonal _root_.NPOracle.OracleDiagonal.QuantumTranslate QuantumQuery QuantumQuery.GateCircuit QuantumQuery.GateCompile QuantumOracleCircuit OrderedWitness
theorem qtransProgramToWitnessScheduleSpec {G V C : Type} {lib : Library G} {wires : Nat}
    (ver : VerifierLibrary V C) (p : Program lib V wires) (q : Nat) (bg : Oracle) :
    ∃ sched : WitnessSchedule (Bits wires) (2 ^ q - 1) (2 ^ (4 * q)),
      sched.initial = p.start ∧
      ∀ (i : Fin ((2 ^ q - 1) + 1)) (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))) (t : Nat),
        p.state ver t (install q bg (witnessPayload q (OrderedWitness.active i) z)) =
          runPrefix (sched.original (OrderedWitness.active i)) (fun _ => sched.initial) t z := ⟨_root_.NPOracle.OracleDiagonal.QuantumReplace.programWitnessSchedule ver p q bg, rfl,
  fun i z t => _root_.NPOracle.OracleDiagonal.QuantumTranslate.programToWitnessSchedule_spec ver p q bg i z t⟩
end

/-! ### E -/

section
open _root_.NPOracle.SemanticGraph
open _root_.NPOracle.SemanticGraph TodaExistential.Timed SATQueryCertificate CertificateVerifier RawSATBatch BitOracleTime BitOracleReplay BitQuerySubstitution ThresholdEncoding BitEmit
open Polynomial ThresholdEncoding ActualRankEncoding RawSATBatch SATQueryCertificate
open CertificateVerifier BitEmit TodaExistential.Timed TodaExistential.Emit

theorem sgRespectsIffHasSigns {q : Nat} (G : SignedDAG q) (F : System q) :
    Respects G F ↔ (∀ i j, HasPosSign F i j → G.pos i j) ∧ (∀ i j, HasNegSign F i j → G.neg i j) := _root_.NPOracle.SemanticGraph.respects_iff_hasSigns G F

theorem sgPosSignInSigmaTwo : InSigmaTwo SignExistsPos := _root_.NPOracle.SemanticGraph.posSign_in_sigmaTwo

theorem sgNegSignInSigmaTwo : InSigmaTwo SignExistsNeg := _root_.NPOracle.SemanticGraph.negSign_in_sigmaTwo

theorem sgFullValidInPiTwo : InPiTwo FullValid := _root_.NPOracle.SemanticGraph.fullValid_in_piTwo

theorem sgPosSignSigmaTwoHard {L : List Bool → Prop} (hL : InSigmaTwo L) :
    ManyOneReduces L SignExistsPos := _root_.NPOracle.SemanticGraph.posSign_sigmaTwo_hard hL

theorem sgNegSignSigmaTwoHard {L : List Bool → Prop} (hL : InSigmaTwo L) :
    ManyOneReduces L SignExistsNeg := _root_.NPOracle.SemanticGraph.negSign_sigmaTwo_hard hL

theorem sgControlGraphPiTwoHard {L : List Bool → Prop} (hL : InPiTwo L) :
    ∃ G : Generator, ∀ w : List Bool,
      ∃ (F : RawSystem) (sg : Signs F.q),
        G.generate w = encodeGraphInstance F sg ∧
        (L w ↔ Respects sg.graph F.system) ∧
        (L w ↔ RelativeValid sg.graph F.system) := _root_.NPOracle.SemanticGraph.controlGraph_piTwo_hard hL

theorem sgFullValidPiTwoHard {L : List Bool → Prop} (hL : InPiTwo L) :
    ManyOneReduces L FullValid := _root_.NPOracle.SemanticGraph.fullValid_piTwo_hard hL

end

section
open _root_.NPOracle.SemanticGraph
open _root_.NPOracle.SemanticGraph TodaExistential.Timed SATQueryCertificate CertificateVerifier RawSATBatch BitOracleTime BitOracleReplay BitQuerySubstitution ThresholdEncoding BitEmit
open Polynomial ThresholdEncoding ActualRankEncoding RawSATBatch SATQueryCertificate
open BitEmit TodaExistential.Timed TodaExistential.Emit CertificateVerifier BitOracleTime

theorem sgMinSignGraphRespects {q : Nat} (F : System q) : Respects (minSignGraph F) F := _root_.NPOracle.SemanticGraph.minSignGraph_respects F

theorem sgMinSignGraphLe {q : Nat} {G : SignedDAG q} {F : System q} (h : Respects G F) :
    SubDAG (minSignGraph F) G := _root_.NPOracle.SemanticGraph.minSignGraph_le h

theorem sgMinSignsGraphEq {q : Nat} (F : System q) : (minSigns F).graph = minSignGraph F := _root_.NPOracle.SemanticGraph.minSigns_graph_eq F

theorem sgMinSignGraphUniqueMin {q : Nat} (F : System q) :
    Respects (minSignGraph F) F ∧
    (∀ G : SignedDAG q, Respects G F → SubDAG (minSignGraph F) G) ∧
    (∀ G : SignedDAG q, Respects G F → dagSignCount G ≤ dagSignCount (minSignGraph F) → G = minSignGraph F) ∧
    (∀ G : SignedDAG q, Respects G F → canonicalWeight (minSignGraph F) ≤ canonicalWeight G) ∧
    (∀ (G : SignedDAG q) (g : Transcript q → Bool), Respects G F →
      globalRank (minSignGraph F) g ≤ globalRank G g) ∧
    (∀ (μ : SignedDAG q → Nat), (∀ A B, SubDAG A B → μ A ≤ μ B) →
      ∀ G : SignedDAG q, Respects G F → μ (minSignGraph F) ≤ μ G) := _root_.NPOracle.SemanticGraph.minSignGraph_unique_min F

theorem sgSignExistsAnyInSigmaTwo : InSigmaTwo SignExistsAny := _root_.NPOracle.SemanticGraph.signExistsAny_in_sigmaTwo

theorem sgExtractMinGraphParallelQueries :
    ∃ (gen post : Generator), ∀ w : List Bool,
      ∃ qs : List (List Bool),
        gen.generate w = frameWords qs ∧
        minGraphBits w = post.generate (frame w (qs.map (characteristic SignExistsAny))) ∧
        (∀ F : RawSystem, w = F.encode → qs.length = minGraphQueryCount F) := _root_.NPOracle.SemanticGraph.extractMinGraph_parallel_queries

theorem sgExtractMinGraphInFPParallelSigmaTwo : InFPParallelSigmaTwo minGraphBits := _root_.NPOracle.SemanticGraph.extractMinGraph_in_FPParallelSigmaTwo

theorem sgExtractMinGraphFPParallelSigmaTwoHard {f : List Bool → List Bool}
    (hf : InFPParallelSigmaTwo f) : MetricReduces f minGraphBits := _root_.NPOracle.SemanticGraph.extractMinGraph_FPParallelSigmaTwo_hard hf

theorem sgExtractMinGraphFPParallelSigmaTwoComplete :
    InFPParallelSigmaTwo minGraphBits ∧
      ∀ f : List Bool → List Bool, InFPParallelSigmaTwo f → MetricReduces f minGraphBits := _root_.NPOracle.SemanticGraph.extractMinGraph_FPParallelSigmaTwo_complete

end

section
open _root_.NPOracle.SemanticGraph
open _root_.NPOracle.SemanticGraph TodaExistential.Timed SATQueryCertificate CertificateVerifier RawSATBatch BitOracleTime BitOracleReplay BitQuerySubstitution ThresholdEncoding BitEmit
open Polynomial ThresholdEncoding ActualRankEncoding RawSATBatch SATQueryCertificate
open BitEmit BitOracleTime BitOracleReplay BitQuerySubstitution CertificateVerifier
open TodaExistential.Timed TodaExistential.Emit

theorem sgEmptySignsCanonicalWeight (q : Nat) :
    canonicalWeight (emptySigns q).graph = q := _root_.NPOracle.SemanticGraph.emptySigns_canonicalWeight q

theorem sgEmptySignsGlobalRankLastBit {q : Nat} (hq : 1 ≤ q) :
    globalRank (emptySigns q).graph RawSystem.lastBit = 1 := _root_.NPOracle.SemanticGraph.emptySigns_globalRank_lastBit hq

theorem sgGapSystemTrueCase {n k : Nat} {E : Transcript n → Prop} (hE : ∀ x, E x) :
    minSignGraph (gapSystem k E) = (emptySigns (n + k)).graph ∧
    canonicalWeight (minSignGraph (gapSystem k E)) = n + k ∧
    (1 ≤ k → globalRank (minSignGraph (gapSystem k E)) RawSystem.lastBit = 1) := _root_.NPOracle.SemanticGraph.gapSystem_true_case hE

theorem sgAllDataNegBounds {n k : Nat} {G : SignedDAG (n + k)}
    (hneg : ∀ (i j : Fin k) (h : j.val < i.val), G.neg ⟨n + i.val, by omega⟩ ⟨n + j.val, by dsimp; omega⟩) :
    2 ^ k - 1 ≤ canonicalWeight G ∧ (1 ≤ k → 2 ^ k - 1 ≤ globalRank G RawSystem.lastBit) := _root_.NPOracle.SemanticGraph.allDataNeg_bounds hneg

theorem sgGapSystemFalseCase {n k : Nat} {E : Transcript n → Prop} {x₀ : Transcript n} (hx : ¬ E x₀) :
    (∀ (i j : Fin k) (h : j.val < i.val),
      (minSignGraph (gapSystem k E)).neg ⟨n + i.val, by omega⟩ ⟨n + j.val, by dsimp; omega⟩) ∧
    2 ^ k - 1 ≤ canonicalWeight (minSignGraph (gapSystem k E)) ∧
    (1 ≤ k → 2 ^ k - 1 ≤ globalRank (minSignGraph (gapSystem k E)) RawSystem.lastBit) := _root_.NPOracle.SemanticGraph.gapSystem_false_case hx

theorem sgGapRawSystem {nx ny : Nat} (k : Nat) (φ : UnboundedFormula (Fin (nx + ny))) :
    (gapRaw k φ).system = gapSystem k (fun x => ∃ y, φ.eval (Fin.append x y) = true) := _root_.NPOracle.SemanticGraph.gapRaw_system k φ

theorem sgGapUniformReduction {L : List Bool → Prop} (hL : InPiTwo L) :
    ∃ (G : Generator) (px py : Polynomial Nat)
      (φ : ∀ w, UnboundedFormula (Fin (px.eval w.length + py.eval w.length))),
      ∀ w : List Bool,
        let F := gapRaw (w.length + 2) (φ w)
        G.generate w = F.encode ∧
        (L w → minSignGraph F.system = (emptySigns F.q).graph ∧
          canonicalWeight (minSignGraph F.system) = F.q ∧
          globalRank (minSignGraph F.system) RawSystem.lastBit = 1) ∧
        (¬ L w → (∀ (i j : Fin (w.length + 2)) (h : j.val < i.val),
            (minSignGraph F.system).neg ⟨px.eval w.length + i.val, Nat.add_lt_add_left i.isLt _⟩
              ⟨px.eval w.length + j.val, Nat.add_lt_add_left h _⟩) ∧
          2 ^ (w.length + 2) - 1 ≤ canonicalWeight (minSignGraph F.system) ∧
          2 ^ (w.length + 2) - 1 ≤ globalRank (minSignGraph F.system) RawSystem.lastBit) := _root_.NPOracle.SemanticGraph.gap_uniform_reduction hL

theorem sgApproxBarrierP (approx : Polynomial Nat) (useRank : Bool) (alg : Generator)
    (halg : ∀ F : RawSystem, SoundApproxOutput F approx useRank (alg.generate F.encode)) :
    ∀ L : List Bool → Prop, InPiTwo L → InP L := _root_.NPOracle.SemanticGraph.approx_barrier_P approx useRank alg halg

theorem sgApproxBarrierPNP (approx : Polynomial Nat) (useRank : Bool)
    (O : List Bool → Prop) (hO : InNP O) (alg : Machine) (time : Polynomial Nat)
    (halg : ∀ F : RawSystem, ∃ gBits,
      Returns alg (characteristic O) F.encode gBits (time.eval F.encode.length) ∧
      SoundApproxOutput F approx useRank gBits) :
    ∀ L : List Bool → Prop, InPiTwo L → InPNP L := _root_.NPOracle.SemanticGraph.approx_barrier_PNP approx useRank O hO alg time halg

theorem sgApproxBarrierBPP (approx : Polynomial Nat) (useRank : Bool)
    (alg : Generator) (coins : Polynomial Nat)
    (halg : ∀ F : RawSystem,
      3 * eventCount (Transcript (coins.eval F.encode.length))
            (fun t => ¬ SoundApproxOutput F approx useRank (alg.generate (beforeInput F.encode t))) ≤
        Fintype.card (Transcript (coins.eval F.encode.length))) :
    ∀ L : List Bool → Prop, InPiTwo L → InBPP L := _root_.NPOracle.SemanticGraph.approx_barrier_BPP approx useRank alg coins halg

theorem sgApproxBarrierBPPNP (approx : Polynomial Nat) (useRank : Bool)
    (O : List Bool → Prop) (hO : InNP O) (alg : Machine) (coins time : Polynomial Nat)
    (halg : ∀ F : RawSystem, ∃ out : Transcript (coins.eval F.encode.length) → List Bool,
      (∀ t, Returns alg (characteristic O) (beforeInput F.encode t) (out t) (time.eval F.encode.length)) ∧
      3 * eventCount (Transcript (coins.eval F.encode.length))
            (fun t => ¬ SoundApproxOutput F approx useRank (out t)) ≤
        Fintype.card (Transcript (coins.eval F.encode.length))) :
    ∀ L : List Bool → Prop, InPiTwo L → InBPPNP L := _root_.NPOracle.SemanticGraph.approx_barrier_BPPNP approx useRank O hO alg coins time halg

end

section
open _root_.NPOracle.SemanticGraph
open _root_.NPOracle.SemanticGraph TodaExistential.Timed SATQueryCertificate CertificateVerifier RawSATBatch BitOracleTime BitOracleReplay BitQuerySubstitution ThresholdEncoding BitEmit
open Polynomial ThresholdEncoding ActualRankEncoding RawSATBatch SATQueryCertificate
open BitEmit AdaptiveSATBlocks TodaExistential.Timed CertificateVerifier

theorem sgCompletionLangInNp : InNP CompletionLang := _root_.NPOracle.SemanticGraph.completionLang_in_np

theorem sgCompletionProgramSystem (F : RawSystem) (G : Signs F.q) :
    (completionProgram F G).system = Completion G.graph F.system := _root_.NPOracle.SemanticGraph.completionProgram_system F G

theorem sgCompletionProgramUniform :
    RankTruncation.Uniform (fun a : (Σ F : RawSystem, Signs F.q) => encodeGraphInstance a.1 a.2)
      (fun a => completionProgram a.1 a.2) := _root_.NPOracle.SemanticGraph.completionProgram_uniform

theorem sgCompletionRankInvariant {q k : Nat} {G : SignedDAG q} {F H : System q}
    {g : Transcript q → Bool} (hRV : RelativeValid G F) (hH : Respects G H)
    (hSame : SameCertificates F H) :
    RankAtLeast G g (Completion G F) k ↔ RankAtLeast G g H k := _root_.NPOracle.SemanticGraph.completion_rank_invariant hRV hH hSame

theorem sgRelValidInPiTwo : InPiTwo RelValid := _root_.NPOracle.SemanticGraph.relValid_in_piTwo

theorem sgRelValidPiTwoHard {L : List Bool → Prop} (hL : InPiTwo L) :
    ManyOneReduces L RelValid := _root_.NPOracle.SemanticGraph.relValid_piTwo_hard hL

theorem sgNonUniqueTwoMinima :
    nonUniqueG1 ≠ nonUniqueG2 ∧
    RelativeValid nonUniqueG1.graph nonUniqueRaw.system ∧
    RelativeValid nonUniqueG2.graph nonUniqueRaw.system ∧
    signCount nonUniqueG1 = 6 ∧
    signCount nonUniqueG2 = 6 ∧
    (∀ G : Signs 4, RelativeValid G.graph nonUniqueRaw.system → 6 ≤ signCount G) ∧
    ¬ RelativeValid (interSigns nonUniqueG1 nonUniqueG2).graph nonUniqueRaw.system := _root_.NPOracle.SemanticGraph.nonUnique_two_minima

end

section
open _root_.NPOracle.SemanticGraph
open _root_.NPOracle.SemanticGraph TodaExistential.Timed SATQueryCertificate CertificateVerifier RawSATBatch BitOracleTime BitOracleReplay BitQuerySubstitution ThresholdEncoding BitEmit
open Polynomial ThresholdEncoding ActualRankEncoding RawSATBatch SATQueryCertificate
open BitEmit AdaptiveSATBlocks TodaExistential.Timed TodaExistential.Emit CertificateVerifier

theorem sgMinCertGraphInSigmaThree : InSigmaThree MinCertGraph := _root_.NPOracle.SemanticGraph.minCertGraph_in_sigmaThree

theorem sgMinCertGraphPrefixInSigmaThree : InSigmaThree MinCertGraphPrefix := _root_.NPOracle.SemanticGraph.minCertGraphPrefix_in_sigmaThree

end

section
open _root_.NPOracle.SemanticGraph
open _root_.NPOracle.SemanticGraph.E6
open _root_.NPOracle.SemanticGraph TodaExistential.Timed SATQueryCertificate CertificateVerifier RawSATBatch BitOracleTime BitOracleReplay BitQuerySubstitution ThresholdEncoding BitEmit
open Polynomial ThresholdEncoding ActualRankEncoding RawSATBatch SATQueryCertificate
open BitEmit AdaptiveSATBlocks TodaExistential.Timed TodaExistential.Emit CertificateVerifier

theorem sgE6GuardSignsForced {n₀ m₀ r₀ : Nat}
    {φ : UnboundedFormula (Fin (n₀ + (m₀ + r₀)))} {G : Signs (totalQueries n₀ m₀)}
    (hRV : RelativeValid G.graph (rawSystem φ).system)
    (j : Fin (guardIdx n₀ m₀)) (hj : isGuardDep n₀ m₀ j.val = true) :
    G.positive ⟨guardIdx n₀ m₀, by simp [totalQueries, targetIdx]⟩ j = true ∧
    G.negative ⟨guardIdx n₀ m₀, by simp [totalQueries, targetIdx]⟩ j = true := _root_.NPOracle.SemanticGraph.E6.e6_guard_signs_forced hRV j hj

theorem sgE6TargetSignsForced {n₀ m₀ r₀ : Nat}
    {φ : UnboundedFormula (Fin (n₀ + (m₀ + r₀)))} {G : Signs (totalQueries n₀ m₀)}
    (hRV : RelativeValid G.graph (rawSystem φ).system) :
    (∀ j : Fin (targetIdx n₀ m₀), j.val < tagLen n₀ m₀ →
      G.positive ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩ j = true ∧
      G.negative ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩ j = true) ∧
    (G.positive ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩ ⟨mIdx n₀ m₀, by simp [targetIdx, guardIdx, mIdx]; omega⟩ = true ∧
      G.negative ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩ ⟨mIdx n₀ m₀, by simp [targetIdx, guardIdx, mIdx]; omega⟩ = true) ∧
    G.positive ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩ ⟨guardIdx n₀ m₀, by simp [targetIdx]⟩ = true := _root_.NPOracle.SemanticGraph.E6.e6_target_signs_forced hRV

theorem sgE6ForcedPairs {n₀ m₀ r₀ : Nat}
    {φ : UnboundedFormula (Fin (n₀ + (m₀ + r₀)))} {G : Signs (totalQueries n₀ m₀)}
    (hRV : RelativeValid G.graph (rawSystem φ).system) (i : Fin (padN n₀)) :
    G.negative ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩ ⟨dIdx n₀ m₀ i.val false, by simp [targetIdx, guardIdx, dIdx]⟩ = true ∨
    G.negative ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩ ⟨dIdx n₀ m₀ i.val true, by simp [targetIdx, guardIdx, dIdx]⟩ = true := _root_.NPOracle.SemanticGraph.E6.e6_forced_pairs hRV i

theorem sgE6WitnessSignsCard (n₀ m₀ : Nat) (X : Transcript (padN n₀)) :
    signCount (witnessSigns n₀ m₀ X) = budget n₀ m₀ := _root_.NPOracle.SemanticGraph.E6.e6_witnessSigns_card n₀ m₀ X

theorem sgE6BudgetLowerAndStructure {n₀ m₀ r₀ : Nat}
    {φ : UnboundedFormula (Fin (n₀ + (m₀ + r₀)))} {G : Signs (totalQueries n₀ m₀)}
    (hRV : RelativeValid G.graph (rawSystem φ).system) :
    let X : Transcript (padN n₀) := fun i =>
      G.negative ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩ ⟨dIdx n₀ m₀ i.val true, by simp [targetIdx, guardIdx, dIdx]⟩
    SubDAG (witnessSigns n₀ m₀ X).graph G.graph ∧
    budget n₀ m₀ ≤ signCount G ∧
    (signCount G ≤ budget n₀ m₀ → G.graph = (witnessSigns n₀ m₀ X).graph) := _root_.NPOracle.SemanticGraph.E6.e6_budget_lower_and_structure hRV

theorem sgE6BudgetIffQbf {n₀ m₀ r₀ : Nat}
    (φ : UnboundedFormula (Fin (n₀ + (m₀ + r₀)))) :
    (∃ X : Transcript n₀, ∀ Y : Transcript m₀, ∃ Z : Transcript r₀,
      φ.eval (Fin.append X (Fin.append Y Z)) = true) ↔
    ∃ G : Signs (rawSystem φ).q, RelativeValid G.graph (rawSystem φ).system ∧
      signCount G ≤ budget n₀ m₀ := _root_.NPOracle.SemanticGraph.E6.e6_budget_iff_qbf φ

end

section
open _root_.NPOracle.SemanticGraph
open _root_.NPOracle.SemanticGraph TodaExistential.Timed SATQueryCertificate CertificateVerifier RawSATBatch BitOracleTime BitOracleReplay BitQuerySubstitution ThresholdEncoding BitEmit
open Polynomial ThresholdEncoding ActualRankEncoding RawSATBatch SATQueryCertificate
open BitEmit AdaptiveSATBlocks TodaExistential.Timed TodaExistential.Emit CertificateVerifier

theorem sgMinCertGraphSigmaThreeHard {L : List Bool → Prop} (hL : InSigmaThree L) :
    ManyOneReduces L MinCertGraph := _root_.NPOracle.SemanticGraph.minCertGraph_sigmaThree_hard hL

theorem sgMinCertGraphSigmaThreeComplete :
    InSigmaThree MinCertGraph ∧ ∀ L : List Bool → Prop, InSigmaThree L → ManyOneReduces L MinCertGraph := _root_.NPOracle.SemanticGraph.minCertGraph_sigmaThree_complete

end

section
open _root_.NPOracle.SemanticGraph
open _root_.NPOracle.SemanticGraph TodaExistential.Timed SATQueryCertificate CertificateVerifier RawSATBatch BitOracleTime BitOracleReplay BitQuerySubstitution ThresholdEncoding BitEmit
open Polynomial
open ThresholdEncoding ActualRankEncoding RawSATBatch SATQueryCertificate
open BitEmit BitOracleTime BitOracleReplay BitQuerySubstitution AdaptiveSATBlocks
open TodaExistential.Timed CertificateVerifier

theorem sgCompressionGapRawComputes :
    ∃ G : Generator, ∀ k : Nat, G.generate (unary k) = (compressionGapRaw k).encode := _root_.NPOracle.SemanticGraph.compressionGapRaw_computes

theorem sgCompressionGapRawSystem (k : Nat) :
    (compressionGapRaw k).system = CompressionGap.uncompressed k := _root_.NPOracle.SemanticGraph.compressionGapRaw_system k

theorem sgCompressionGapRawMinSigns (k : Nat) :
    minSignGraph (compressionGapRaw k).system = CompressionGap.fullGraph k := _root_.NPOracle.SemanticGraph.compressionGapRaw_minSigns k

theorem sgCompressionGapRawRankGap (d : Nat) :
    let F := compressionGapRaw (d + 1)
    minSignGraph F.system = CompressionGap.fullGraph (d + 1) ∧
    IsRank (minSignGraph F.system) (CompressionGap.lastBit d) F.system (2 ^ (d + 1) - 1) ∧
    RelativeValid (CompressionGap.emptyGraph (d + 1)) F.system ∧
    Completion (CompressionGap.emptyGraph (d + 1)) F.system = CompressionGap.reduced (d + 1) ∧
    SameCertificates F.system (Completion (CompressionGap.emptyGraph (d + 1)) F.system) ∧
    IsRank (CompressionGap.emptyGraph (d + 1)) (CompressionGap.lastBit d)
      (Completion (CompressionGap.emptyGraph (d + 1)) F.system) 1 ∧
    canonicalWeight (CompressionGap.emptyGraph (d + 1)) = d + 2 := _root_.NPOracle.SemanticGraph.compressionGapRaw_rank_gap d

theorem sgSemanticConflictCardLe {q : Nat} (F : System q) :
    (SemanticConflict.constraints F).card ≤ ∑ i : Fin q, 3 ^ i.val := _root_.NPOracle.SemanticGraph.semanticConflict_card_le F

theorem sgCegisTerminationBound {q : Nat} (F : System q) :
    ∃ chosen : Finset (SemanticConflict.Label q), ∃ steps : Nat,
      ConflictSearch.Refines (SemanticConflict.constraints F) ∅ chosen steps ∧
      steps ≤ ∑ i : Fin q, 3 ^ i.val ∧
      RelativeValid (SemanticConflict.selectedGraph chosen) F ∧
      ∀ other, RelativeValid (SemanticConflict.selectedGraph other) F → chosen.card ≤ other.card := _root_.NPOracle.SemanticGraph.cegis_termination_bound F

theorem sgCounterexamplePrefixInSigmaTwo : InSigmaTwo CounterexamplePrefix := _root_.NPOracle.SemanticGraph.counterexamplePrefix_in_sigmaTwo

theorem sgGreedyDeleteMinimal (F : RawSystem) :
    RelativeValid (greedyDelete F).graph F.system ∧
    ∀ G' : Signs F.q, StrictSubDAG G'.graph (greedyDelete F).graph → ¬ RelativeValid G'.graph F.system := _root_.NPOracle.SemanticGraph.greedyDelete_minimal F

theorem sgCounterexampleSearchMachine :
    ∃ (M : Machine) (time : Polynomial Nat),
      ∀ (F : RawSystem) (G : Signs F.q), ¬ RelativeValid G.graph F.system →
        ∃ (out : List Bool) (qs : List (List Bool)) (c : M.base.Cfg),
          TraceWithin (M.step (characteristic CounterexamplePrefix)) M.queryAt
            (initial M (encodeGraphInstance F G)) c (time.eval (encodeGraphInstance F G).length) qs ∧
          c.l = none ∧ (c.stk M.base.k₁).map M.outputAlphabet = out ∧
          qs.length ≤ 3 * F.q ∧
          ∃ (i : Fin F.q) (x y : Transcript F.q),
            IsRVCounterexample F.system G.graph i x y ∧ out = encodeCounterexample i x y := _root_.NPOracle.SemanticGraph.counterexampleSearch_machine

theorem sgGreedyDeleteMachine :
    ∃ (M : Machine) (time : Polynomial Nat),
      ∀ F : RawSystem,
        ∃ (qs : List (List Bool)) (c : M.base.Cfg),
          TraceWithin (M.step (characteristic RelValid)) M.queryAt
            (initial M F.encode) c (time.eval F.encode.length) qs ∧
          c.l = none ∧ (c.stk M.base.k₁).map M.outputAlphabet = encodeSigns (greedyDelete F) ∧
          qs.length = F.q * (F.q - 1) := _root_.NPOracle.SemanticGraph.greedyDelete_machine

theorem sgSyntacticSignsRespects (F : RawSystem) : Respects (syntacticSigns F).graph F.system := _root_.NPOracle.SemanticGraph.syntacticSigns_respects F

theorem sgSyntacticGraphBitsComputes : Computes syntacticGraphBits := _root_.NPOracle.SemanticGraph.syntacticGraphBits_computes

theorem sgSyntacticParityExample :
    (syntacticSigns syntacticExampleRaw).positive ⟨1, by decide⟩ ⟨0, by decide⟩ = true ∧
    (syntacticSigns syntacticExampleRaw).negative ⟨1, by decide⟩ ⟨0, by decide⟩ = true ∧
    minSignGraph syntacticExampleRaw.system = (emptySigns 2).graph ∧
    syntacticExampleTransformer.Sound syntacticExampleRaw (emptySigns 2) ⟨1, by decide⟩ := _root_.NPOracle.SemanticGraph.syntactic_parity_example

theorem sgWitnessTransformerSoundImpRelValid (F : RawSystem) (G : Signs F.q)
    (h : ∀ i : Fin F.q, ∃ T : WitnessTransformer F.q F.witnessBits i, T.Sound F G i) :
    RelativeValid G.graph F.system := _root_.NPOracle.SemanticGraph.witnessTransformer_sound_imp_relValid F G h

theorem sgWitnessTransformerNotInNp : InNP (fun bits => ¬ WitnessTransformerValid bits) := _root_.NPOracle.SemanticGraph.witnessTransformer_not_in_np

theorem sgShortRelValidCertCollapse (h : InNP RelValid) :
    (∀ L : List Bool → Prop, InPiTwo L → InNP L) ∧
    (∀ L : List Bool → Prop, InNP L → InNP (fun w => ¬ L w)) := _root_.NPOracle.SemanticGraph.short_relValid_cert_collapse h

end

/-! ### G -/

open GameComplexity in
theorem g1ReadGameEncode (G : SuccinctGame) : readGame (encodeGame G) = some G :=
  GameComplexity.readGame_encodeGame G

open GameComplexity in
theorem g1CompileGameSize (G : SuccinctGame) (K : Nat) :
    (compileGame G K).queries = G.r + 2 + G.q₁ + G.q₂ + 2 * (G.a₁ + G.a₂) ∧
    (compileGame G K).outputCircuit.gateCount ≤ G.size ∧
    (compileGame G K).outputCircuit.formulaNodes ≤ 10 * G.size + 14 :=
  GameComplexity.compileGame_size G K

open GameComplexity in
theorem g1CompileOutputZero (G : SuccinctGame) :
    (compileOutput G).eval (zeroTranscript _) = false :=
  GameComplexity.compileOutput_zero G

open GameComplexity in
theorem g1CompileOutputOnes (G : SuccinctGame) :
    (compileOutput G).eval (fun _ => true) = false :=
  GameComplexity.compileOutput_ones G

open GameComplexity in
theorem g1CompileGameRank (G : SuccinctGame) (K M : Nat) (h : G.OptimalCount M) :
    IsRank (compileGame G K).signs.graph (compileGame G K).outputCircuit.eval
      (topSystem (compileGame G K).queries) (2 * M) :=
  GameComplexity.compileGame_rank G K M h

open GameComplexity SATQueryCertificate ThresholdEncoding in
theorem g1CompileGamePolytime :
    ∃ C : SATQueryCertificate.Generator,
      (∀ G K, C.generate (frame (encodeGame G) (encodeNat K)) =
        GlobalRankEncoding.encodeInstance (compileGame G K)) ∧
      (∀ G K, (GlobalRankEncoding.encodeInstance (compileGame G K)).length ≤
        C.queryClock.eval ((encodeGame G).length + 1 + (encodeGame G).length + (encodeNat K).length)) ∧
      (∀ G K, GlobalRankEncoding.Language (C.generate (frame (encodeGame G) (encodeNat K))) ↔
        ∃ M, G.OptimalCount M ∧ K ≤ 2 * M) :=
  GameComplexity.compileGame_polytime

open GameComplexity NondeterministicTime in
theorem g2NsubexpSubsetNexp {L : List Bool → Prop} (h : NSUBEXP₂ L) : NEXP₂ L :=
  GameComplexity.nsubexp_subset_nexp h

open GameComplexity SATQueryCertificate in
theorem g2NsubexpClosedUnderGenerator {L₁ L₂ : List Bool → Prop} (G : Generator)
    (hred : ∀ x, L₁ x ↔ L₂ (G.generate x)) (h₂ : NSUBEXP₂ L₂) : NSUBEXP₂ L₁ :=
  GameComplexity.nsubexp_closed_under_generator G hred h₂

open GameComplexity NondeterministicTime SATQueryCertificate in
theorem g2ExpGap (hMIP : FeigeLovaszMIP) {L : List Bool → Prop} (hL : NEXP₂ L) :
    ∃ (G : Generator),
      ∀ x : List Bool, ∃ gx : SuccinctGame,
        let I := compileGame gx (2 ^ (gx.r + 1))
        G.generate x = GlobalRankEncoding.encodeInstance I ∧
        (L x → IsRank I.signs.graph I.outputCircuit.eval (topSystem I.queries) (2 ^ (gx.r + 1))) ∧
        (¬ L x → ∀ a, RankAtLeast I.signs.graph I.outputCircuit.eval (topSystem I.queries) a →
          2 ^ x.length * a < 2 ^ (gx.r + 1)) :=
  GameComplexity.g2_exp_gap hMIP hL

open GameComplexity NondeterministicTime in
theorem g2PolyFactorGap (hMIP : FeigeLovaszMIP) (p : Polynomial Nat)
    {L : List Bool → Prop} (hL : NEXP₂ L) :
    PolyManyOnePromiseReduction L (globalRankGap p) :=
  GameComplexity.g2_poly_factor_gap hMIP p hL

open GameComplexity SATQueryCertificate in
theorem g2NoPolyApprox (hMIP : FeigeLovaszMIP) (p : Polynomial Nat) :
    ¬ ∃ F : Generator, ApproximatesGlobalRank p F :=
  GameComplexity.g2_no_poly_approx hMIP p

open GameComplexity in
theorem g2NoShortNpCertificates (hMIP : FeigeLovaszMIP) (p : Polynomial Nat) :
    ¬ HasShortPromiseCertificates (globalRankGap p) ∧
    ¬ HasShortPromiseCertificates (globalRankGap p).swap :=
  GameComplexity.g2_no_short_np_certificates hMIP p

open GameComplexity in
theorem g2NoNsubexpSeparator (hMIP : FeigeLovaszMIP) (hSep : NExpNotNSubexp)
    (p : Polynomial Nat) :
    (¬ ∃ S, NSUBEXP₂ S ∧ SeparatesPromise S (globalRankGap p)) ∧
    (¬ ∃ S, NSUBEXP₂ S ∧ SeparatesPromise S (globalRankGap p).swap) :=
  GameComplexity.g2_no_nsubexp_separator hMIP hSep p

open GameComplexity in
theorem g3ProbeForcesCoreNoLast {q : Nat} (G : SignedDAG q) {H : SignedDAG (probeWidth q + q)}
    (hRV : RelativeValid H (probeSystemNoLast G)) (i : Fin q) (j : Fin i.val) :
    let h := probeWidth q
    let ci : Fin (h + q) := ⟨h + i.val, by omega⟩
    let cj : Fin ci.val := ⟨h + j.val, by dsimp [ci]; omega⟩
    (G.pos i j → H.pos ci cj) ∧ (G.neg i j → H.neg ci cj) :=
  GameComplexity.probe_forces_core_noLast G hRV i j

open GameComplexity in
theorem g3ProbeForcesCore {q : Nat} (G : SignedDAG q) (g : Transcript q → Bool)
    {H : SignedDAG (probeWidth q + q + 1)} (hRV : RelativeValid H (probeSystem G g))
    (i : Fin q) (j : Fin i.val) :
    let h := probeWidth q
    let ci : Fin (h + q + 1) := ⟨h + i.val, by omega⟩
    let cj : Fin ci.val := ⟨h + j.val, by dsimp [ci]; omega⟩
    (G.pos i j → H.pos ci cj) ∧ (G.neg i j → H.neg ci cj) :=
  GameComplexity.probe_forces_core G g hRV i j

open GameComplexity in
theorem g3ProbeH0NoLastRespects {q : Nat} (G : SignedDAG q) :
    Respects (probeWitnessGraphNoLast G) (probeSystemNoLast G) :=
  GameComplexity.probe_H0_noLast_respects G

open GameComplexity in
theorem g3ProbeH0Respects {q : Nat} (G : SignedDAG q) (g : Transcript q → Bool) :
    Respects (probeWitnessGraph G) (probeSystem G g) :=
  GameComplexity.probe_H0_respects G g

open GameComplexity in
theorem g3ProbeCanonicalZero {q : Nat} (G : SignedDAG q) (g : Transcript q → Bool) :
    (∀ t : Fin (probeWidth q), run (probeSystem G g) ⟨t.val, by omega⟩ = true) ∧
    lastNodeOutput (run (probeSystem G g)) = false :=
  GameComplexity.probe_canonical_zero G g

open GameComplexity in
theorem g3ProbeMuGeRank {q : Nat} (G : SignedDAG q) (g : Transcript q → Bool)
    (hg0 : g (zeroTranscript q) = false) {k : Nat} (hk : RankAtLeast G g (topSystem q) k)
    {H : SignedDAG (probeWidth q + q + 1)} (hRV : RelativeValid H (probeSystem G g)) :
    RankAtLeast H lastNodeOutput (Completion H (probeSystem G g)) k :=
  GameComplexity.probe_mu_ge_rank G g hg0 hk hRV

open GameComplexity in
theorem g3ProbeMuEqRankOfSeparated {q k : Nat} (G : SignedDAG q) (g : Transcript q → Bool)
    (hg0 : g (zeroTranscript q) = false) (hsep : Separated G g k) :
    IsOptimalCertifiedRank (probeSystem G g) lastNodeOutput (2 * k) :=
  GameComplexity.probe_mu_eq_rank_of_separated G g hg0 hsep

open GameComplexity in
theorem g3ProbeMuEqGameRank (G : SuccinctGame) (M : Nat) (hM : G.OptimalCount M) :
    IsOptimalCertifiedRank
      (probeSystem (compileSigns G.r G.q₁ G.q₂ G.a₁ G.a₂).graph (compileOutput G).eval)
      lastNodeOutput (2 * M) :=
  GameComplexity.probe_mu_eq_game_rank G M hM

open GameComplexity in
theorem g3ProbeSingleNodeCounterexample :
    counterexampleOutput (zeroTranscript 3) = false ∧
    counterexampleOutput (fun _ => true) = false ∧
    IsRank counterexampleGraph counterexampleOutput (topSystem 3) 2 ∧
    ∀ μ, IsOptimalCertifiedRank (probeSystem counterexampleGraph counterexampleOutput) lastNodeOutput μ → 4 ≤ μ :=
  GameComplexity.probe_single_node_counterexample

open GameComplexity in
theorem g3ProbeNoLastMuEqRank {q a : Nat} (G : SignedDAG q) (g : Transcript q → Bool)
    (hg0 : g (zeroTranscript q) = false) (hg1 : g (fun _ => true) = false)
    (ha : IsRank G g (topSystem q) a) :
    IsOptimalCertifiedRank (probeSystemNoLast G) (probeOuterOutput g) a :=
  GameComplexity.probe_no_last_mu_eq_rank G g hg0 hg1 ha

open GameComplexity in
theorem g3ReadMinRankEncode (I : MinRankInstance) :
    readMinRank (encodeMinRank I) = some I :=
  GameComplexity.readMinRank_encodeMinRank I

open GameComplexity in
theorem g3MinRankAtLeastIffOptimal (I : MinRankInstance) {μ : Nat}
    (hμ : IsOptimalCertifiedRank I.system I.outputCircuit.eval μ) (K : Nat) :
    MinRankAtLeast I K ↔ K ≤ μ :=
  GameComplexity.minRankAtLeast_iff_optimal I hμ K

open GameComplexity in
theorem g3CompileProbeActualSizes (I : GlobalRankEncoding.Instance) :
    (∀ k, ((compileProbeActual I).localCircuit k).gateCount ≤ I.outputCircuit.gateCount + 1) ∧
    (∀ k, ((compileProbeActual I).localCircuit k).formulaNodes ≤
      I.outputCircuit.formulaNodes + 10 * (I.queries + 1) * (probeWidth I.queries + 1)) :=
  GameComplexity.compileProbeActual_sizes I

open GameComplexity in
theorem g3CompileProbeMinRankIsLastBit (I : GlobalRankEncoding.Instance) :
    (compileProbeMinRank I).IsLastBit :=
  GameComplexity.compileProbeMinRank_isLastBit I

open GameComplexity in
theorem g3CompileProbeMinRankMuEqGame (G : SuccinctGame) (K M : Nat) (hM : G.OptimalCount M) :
    IsOptimalCertifiedRank (compileProbeMinRank (compileGame G K)).system
      (compileProbeMinRank (compileGame G K)).outputCircuit.eval (2 * M) :=
  GameComplexity.compileProbeMinRank_mu_eq_game G K M hM

open GameComplexity SATQueryCertificate in
theorem g3CompileProbeMinRankPolytime :
    ∃ F : Generator, ∀ I : GlobalRankEncoding.Instance,
      F.generate (GlobalRankEncoding.encodeInstance I) = encodeMinRank (compileProbeMinRank I) :=
  GameComplexity.compileProbeMinRank_polytime

open GameComplexity SATQueryCertificate in
theorem g3CompileProbeNoLastMinRankPolytime :
    ∃ F : Generator, ∀ I : GlobalRankEncoding.Instance,
      F.generate (GlobalRankEncoding.encodeInstance I) = encodeMinRank (compileProbeNoLastMinRank I) :=
  GameComplexity.compileProbeNoLastMinRank_polytime

open GameComplexity SATQueryCertificate in
theorem g3CompileProbeActualPolytime :
    ∃ F : Generator, ∀ I : GlobalRankEncoding.Instance,
      F.generate (GlobalRankEncoding.encodeInstance I) =
        _root_.NPOracle.ActualRankEncoding.encodeInstance (compileProbeActual I) :=
  GameComplexity.compileProbeActual_polytime

open GameComplexity SATQueryCertificate in
theorem g3CompileProbeNoLastActualPolytime :
    ∃ F : Generator, ∀ I : GlobalRankEncoding.Instance,
      F.generate (GlobalRankEncoding.encodeInstance I) =
        _root_.NPOracle.ActualRankEncoding.encodeInstance (compileProbeNoLastActual I) :=
  GameComplexity.compileProbeNoLastActual_polytime

open GameComplexity NondeterministicTime in
theorem g4MinRankHighInNexp : NEXP₂ MinRankHigh :=
  GameComplexity.minRankHigh_in_nexp

open GameComplexity NondeterministicTime in
theorem g4MinRankHighLastBitInNexp : NEXP₂ MinRankHighLastBit :=
  GameComplexity.minRankHighLastBit_in_nexp

open GameComplexity in
theorem g4MinRankLowInConexp : coNEXP₂ MinRankLow :=
  GameComplexity.minRankLow_in_conexp

open GameComplexity NondeterministicTime SATQueryCertificate in
theorem g4ExpGap (hMIP : FeigeLovaszMIP) {L : List Bool → Prop} (hL : NEXP₂ L) :
    ∃ G : Generator,
      ∀ x : List Bool, ∃ gx : SuccinctGame,
        let I := compileProbeMinRank (compileGame gx (2 ^ (gx.r + 1)))
        G.generate x = encodeMinRank I ∧
        I.IsLastBit ∧
        (L x → IsOptimalCertifiedRank I.system I.outputCircuit.eval (2 ^ (gx.r + 1))) ∧
        (¬ L x → ∀ μ, IsOptimalCertifiedRank I.system I.outputCircuit.eval μ →
          2 ^ x.length * μ < 2 ^ (gx.r + 1)) :=
  GameComplexity.g4_exp_gap hMIP hL

open GameComplexity NondeterministicTime in
theorem g4MinRankHighLastBitNexpHard (hMIP : FeigeLovaszMIP) :
    NEXP₂Hard MinRankHighLastBit :=
  GameComplexity.minRankHighLastBit_nexp_hard hMIP

open GameComplexity NondeterministicTime in
theorem g4MinRankHighLastBitNexpComplete (hMIP : FeigeLovaszMIP) :
    NEXP₂Complete MinRankHighLastBit :=
  GameComplexity.minRankHighLastBit_nexp_complete hMIP

open GameComplexity NondeterministicTime in
theorem g4MinRankHighNexpHard (hMIP : FeigeLovaszMIP) :
    NEXP₂Hard MinRankHigh :=
  GameComplexity.minRankHigh_nexp_hard hMIP

open GameComplexity NondeterministicTime in
theorem g4MinRankHighNexpComplete (hMIP : FeigeLovaszMIP) :
    NEXP₂Complete MinRankHigh :=
  GameComplexity.minRankHigh_nexp_complete hMIP

open GameComplexity in
theorem g4MinRankLowConexpHard (hMIP : FeigeLovaszMIP) :
    coNEXP₂Hard MinRankLow :=
  GameComplexity.minRankLow_conexp_hard hMIP

open GameComplexity in
theorem g4MinRankLowConexpComplete (hMIP : FeigeLovaszMIP) :
    coNEXP₂Complete MinRankLow :=
  GameComplexity.minRankLow_conexp_complete hMIP

open GameComplexity NondeterministicTime in
theorem g4PolyFactorGapLastBit (hMIP : FeigeLovaszMIP) (p : Polynomial Nat)
    {L : List Bool → Prop} (hL : NEXP₂ L) :
    PolyManyOnePromiseReduction L (minRankLastBitGap p) :=
  GameComplexity.g4_poly_factor_gap_lastBit hMIP p hL

open GameComplexity NondeterministicTime in
theorem g4PolyFactorGap (hMIP : FeigeLovaszMIP) (p : Polynomial Nat)
    {L : List Bool → Prop} (hL : NEXP₂ L) :
    PolyManyOnePromiseReduction L (minRankGap p) :=
  GameComplexity.g4_poly_factor_gap hMIP p hL

open GameComplexity SATQueryCertificate in
theorem g4NoPolyApproxLastBit (hMIP : FeigeLovaszMIP) (p : Polynomial Nat) :
    ¬ ∃ F : Generator, ApproximatesMinRankLastBit p F :=
  GameComplexity.g4_no_poly_approx_lastBit hMIP p

open GameComplexity SATQueryCertificate in
theorem g4NoPolyApprox (hMIP : FeigeLovaszMIP) (p : Polynomial Nat) :
    ¬ ∃ F : Generator, ApproximatesMinRank p F :=
  GameComplexity.g4_no_poly_approx hMIP p

open GameComplexity in
theorem g4NoShortNpCertificatesLastBit (hMIP : FeigeLovaszMIP) (p : Polynomial Nat) :
    ¬ HasShortPromiseCertificates (minRankLastBitGap p) ∧
    ¬ HasShortPromiseCertificates (minRankLastBitGap p).swap :=
  GameComplexity.g4_no_short_np_certificates_lastBit hMIP p

open GameComplexity in
theorem g4NoShortNpCertificates (hMIP : FeigeLovaszMIP) (p : Polynomial Nat) :
    ¬ HasShortPromiseCertificates (minRankGap p) ∧
    ¬ HasShortPromiseCertificates (minRankGap p).swap :=
  GameComplexity.g4_no_short_np_certificates hMIP p

open GameComplexity in
theorem g4NoNsubexpSeparatorLastBit (hMIP : FeigeLovaszMIP) (hSep : NExpNotNSubexp)
    (p : Polynomial Nat) :
    (¬ ∃ S, NSUBEXP₂ S ∧ SeparatesPromise S (minRankLastBitGap p)) ∧
    (¬ ∃ S, NSUBEXP₂ S ∧ SeparatesPromise S (minRankLastBitGap p).swap) :=
  GameComplexity.g4_no_nsubexp_separator_lastBit hMIP hSep p

open GameComplexity in
theorem g4NoNsubexpSeparator (hMIP : FeigeLovaszMIP) (hSep : NExpNotNSubexp)
    (p : Polynomial Nat) :
    (¬ ∃ S, NSUBEXP₂ S ∧ SeparatesPromise S (minRankGap p)) ∧
    (¬ ∃ S, NSUBEXP₂ S ∧ SeparatesPromise S (minRankGap p).swap) :=
  GameComplexity.g4_no_nsubexp_separator hMIP hSep p

open GameComplexity in
theorem g5ThresholdGateCompProjection {n k : Nat} (g : ThresholdGate k)
    (π : Projection n k) :
    ∃ g' : ThresholdGate n, ∀ x : Transcript n, g'.eval x = g.eval (π.eval x) :=
  ⟨g.compProjection π, GameComplexity.thresholdGate_comp_projection_eval g π⟩

open GameComplexity in
theorem g5AccThrCompProjection {m n k d : Nat} (C : LayeredACCCircuit m k d)
    (π : Projection n k) :
    ∃ C' : LayeredACCCircuit m n d, C'.size = C.size ∧
      ∀ x : Transcript n, C'.eval x = C.eval (π.eval x) :=
  ⟨C.compProjection π, GameComplexity.accThr_comp_projection C π⟩

open GameComplexity in
theorem g5QuasipolyAccThrClosedUnderProjection {L : List Bool → Prop} {P : PromiseProblem}
    (R : ProjectionReduction L P) (hSep : SeparatedByQPACCThr P) : InQPACCThr L :=
  GameComplexity.quasipoly_accThr_closed_under_projection R hSep

open GameComplexity in
theorem g5ProjectionToGlobalGap {L : List Bool → Prop} (proto : FixedTopologyMIPProtocol L)
    (p : Polynomial Nat) : Nonempty (ProjectionReduction L (globalRankGap p)) :=
  GameComplexity.g5_projection_to_global_gap proto p

open GameComplexity in
theorem g5ProjectionToMinRankLastBitGap {L : List Bool → Prop} (proto : FixedTopologyMIPProtocol L)
    (p : Polynomial Nat) : Nonempty (ProjectionReduction L (minRankLastBitGap p)) :=
  GameComplexity.g5_projection_to_min_rank_lastBit_gap proto p

open GameComplexity in
theorem g5ProjectionToMinRankGap {L : List Bool → Prop} (proto : FixedTopologyMIPProtocol L)
    (p : Polynomial Nat) : Nonempty (ProjectionReduction L (minRankGap p)) :=
  GameComplexity.g5_projection_to_min_rank_gap proto p

open GameComplexity in
theorem g5NoQpAccthrGlobalGap (hW : WilliamsLowerBound) (hMIP : FixedTopologyFeigeLovaszMIP)
    (p : Polynomial Nat) : ¬ SeparatedByQPACCThr (globalRankGap p) :=
  GameComplexity.g5_no_qp_accthr_global_gap hW hMIP.forget p

open GameComplexity in
theorem g5NoQpAccthrMinRankLastBitGap (hW : WilliamsLowerBound) (hMIP : FixedTopologyFeigeLovaszMIP)
    (p : Polynomial Nat) : ¬ SeparatedByQPACCThr (minRankLastBitGap p) :=
  GameComplexity.g5_no_qp_accthr_min_rank_lastBit_gap hW hMIP.forget p

open GameComplexity in
theorem g5NoQpAccthrMinRankGap (hW : WilliamsLowerBound) (hMIP : FixedTopologyFeigeLovaszMIP)
    (p : Polynomial Nat) : ¬ SeparatedByQPACCThr (minRankGap p) :=
  GameComplexity.g5_no_qp_accthr_min_rank_gap hW hMIP.forget p

open GameComplexity in
theorem g5NoQpAccthrGlobalEstimator (hW : WilliamsLowerBound) (hMIP : FixedTopologyFeigeLovaszMIP)
    (p : Polynomial Nat) : ¬ ∃ E : ACCThrEstimator, ACCThrApproximatesGlobal p E :=
  GameComplexity.g5_no_qp_accthr_global_estimator hW hMIP.forget p

open GameComplexity in
theorem g5NoQpAccthrMinRankEstimator (hW : WilliamsLowerBound) (hMIP : FixedTopologyFeigeLovaszMIP)
    (p : Polynomial Nat) : ¬ ∃ E : ACCThrEstimator, ACCThrApproximatesMinRank p E :=
  GameComplexity.g5_no_qp_accthr_min_rank_estimator hW hMIP.forget p

/-! ### R -/

open ReverseGame BitEmit in
theorem r1TotalizeExact (G : SuccinctGraph) (α : Nat) :
    (G.IsAlpha α ↔ (totalize G).IsAlpha (α + 1)) ∧
    (G.IsAlpha 0 ↔ (totalize G).IsAlpha 1) ∧
    (totalize G).addrBits = G.addrBits + 1 ∧
    (totalize G).edge.gateCount = 2 * G.valid.gateCount + 2 * G.edge.gateCount + 1 ∧
    (totalize G).edge.formulaNodes ≤ 2 * G.valid.formulaNodes + 2 * G.edge.formulaNodes + 16 * G.addrBits + 120 :=
  ⟨totalize_alpha_iff G α, totalize_alpha_zero G, totalize_size G⟩

open ReverseGame BitEmit in
theorem r1BlockGraphCompilation :
    (∀ (I : GlobalRankEncoding.Instance) {k : Nat},
      IsRank I.signs.graph I.outputCircuit.eval (topSystem I.queries) k →
      ∃ α, (compileGlobalBlockGraph I).IsAlpha α ∧
        k = 2 * α + (if I.outputCircuit.eval (zeroTranscript I.queries) = I.outputCircuit.eval (fun _ => true) then 0 else 1)) ∧
    (∀ (I : ActualRankEncoding.Instance), Respects I.signs.graph I.system →
      ∀ {k : Nat}, IsRank I.signs.graph I.outputCircuit.eval I.system k →
      ∃ α, (compileActualBlockGraph I).IsAlpha α ∧
        k = 2 * α + (if I.outputCircuit.eval (zeroTranscript I.queries) = I.outputCircuit.eval (run I.system) then 0 else 1)) ∧
    (∀ I : GlobalRankEncoding.Instance,
      (compileGlobalBlockGraph I).addrBits = 2 * I.queries ∧
      (compileGlobalBlockGraph I).valid.gateCount = 3 * I.outputCircuit.gateCount + 2 ∧
      (compileGlobalBlockGraph I).valid.formulaNodes ≤ 3 * I.outputCircuit.formulaNodes + 28 + 13 * I.queries + 18 * I.queries * I.queries ∧
      (compileGlobalBlockGraph I).edge.gateCount = 1 ∧
      (compileGlobalBlockGraph I).edge.formulaNodes ≤ 25 + 68 * I.queries + 90 * I.queries * I.queries) ∧
    (∀ I : ActualRankEncoding.Instance,
      (compileActualBlockGraph I).addrBits = 2 * I.queries ∧
      (compileActualBlockGraph I).valid.gateCount =
        3 * I.outputCircuit.gateCount + 2 * (List.map (fun i => (I.localCircuit i).gateCount) (List.finRange I.queries)).sum + 2 ∧
      (compileActualBlockGraph I).valid.formulaNodes ≤
        3 * I.outputCircuit.formulaNodes + 2 * (List.map (fun i => (I.localCircuit i).formulaNodes) (List.finRange I.queries)).sum + 30 + 28 * I.queries + 18 * I.queries * I.queries ∧
      (compileActualBlockGraph I).edge.gateCount = 1 ∧
      (compileActualBlockGraph I).edge.formulaNodes ≤ 25 + 68 * I.queries + 90 * I.queries * I.queries) ∧
    Computes totalizeBits ∧
    Computes compileGlobalBlockGraphBits ∧
    Computes compileActualBlockGraphBits ∧
    Computes (fun w => totalizeBits (compileGlobalBlockGraphBits w)) :=
  ⟨compileGlobalBlockGraph_rank, compileActualBlockGraph_rank, compileGlobalBlockGraph_size, compileActualBlockGraph_size, Computes.totalizeBits, Computes.compileGlobalBlockGraphBits, Computes.compileActualBlockGraphBits, Computes.compileGlobalTotalBlockGraphBits⟩

open ReverseGame BitEmit in
theorem r2ConflictGameAndRepair :
    (∀ (G : SuccinctGraph) (s : Nat) {α : Nat}, G.IsAlpha α →
      (compileConflictGame G s).OptimalCount (2 ^ s * (2 ^ s - 1) + min (2 ^ s) α)) ∧
    (∀ (G : SuccinctGraph) (s : Nat),
      (compileConflictGame G s).r = 2 * s ∧ (compileConflictGame G s).q₁ = s ∧ (compileConflictGame G s).q₂ = s ∧
      (compileConflictGame G s).a₁ = 1 + G.addrBits ∧ (compileConflictGame G s).a₂ = 1 + G.addrBits ∧
      (compileConflictGame G s).totalGates = 2 * G.valid.gateCount + 2 * G.edge.gateCount + 1 ∧
      (compileConflictGame G s).totalFormulaNodes ≤ 2 * G.valid.formulaNodes + 2 * G.edge.formulaNodes + 18 * s + 18 * G.addrBits + 80) ∧
    (∀ (G : SuccinctGraph) {N : Nat} (p q : SuccinctStrategy N G.addrBits),
      (∀ u ∈ repairVertices G p q, G.isValid u = true) ∧
      (repairVertices G p q).Pairwise (fun u v => u ≠ v ∧ G.adj u v = false) ∧
      G.IsIndepSet (repairVertices G p q).toFinset ∧
      (repairVertices G p q).toFinset.card = (repairVertices G p q).length) ∧
    (∀ (G : SuccinctGraph) {N α : Nat}, G.IsAlpha α →
      ∀ (p q : SuccinctStrategy N G.addrBits),
        let M := min N α
        let acc := succinctAcceptCount G p q
        let f := succinctOffDiagRejects G p q
        let D := N * (N - 1) + M - acc
        let I := repairVertices G p q
        acc ≤ N * (N - 1) + M ∧ f ≤ 2 * D ∧ M ≤ I.length + D ∧
          (D = 0 → f = 0 ∧ I.length = M ∧
            ∀ (i : Fin N) (u : Transcript G.addrBits), validAgree G (p i) (q i) = some u → u ∈ I)) ∧
    (∀ (G : SuccinctGraph) {N : Nat} (p q : SuccinctStrategy N G.addrBits),
      let tr := repairRun G p q
      let c := succinctDiagCount G p q
      tr.vertices = repairVertices G p q ∧ tr.diagChecks = N ∧
      tr.adjQueries = c * (c - 1) / 2 ∧ tr.adjQueries ≤ N * (N - 1) / 2 ∧
      tr.validEvals = 2 * N ∧ tr.edgeEvals ≤ N * (N - 1) ∧ tr.gateWork ≤ (2 * N + N * (N - 1)) * G.size) ∧
    Computes compileConflictGameBits ∧
    (∃ M : SATQueryCertificate.Generator, ∀ (G : SuccinctGraph) {N : Nat} (p q : SuccinctStrategy N G.addrBits),
      M.generate (encodeRepairInput G p q) = encodeVertexList (repairVertices G p q)) :=
  ⟨compileConflictGame_optimal, compileConflictGame_size, repairVertices_spec, repairStrategies_correct, repairRun_spec, Computes.compileConflictGameBits, repairStrategies_polytime_TM⟩

open ReverseGame BitEmit in
theorem r3BidirectionalAffineAndMetric :
    (∀ (Γ : SuccinctTwoProverGame) (K : Nat) {M : Nat}, Γ.OptimalCount M →
      (compileGameToRank Γ K).queries = Γ.r + 2 + Γ.q₁ + Γ.q₂ + 2 * (Γ.a₁ + Γ.a₂) ∧
      IsRank (compileGameToRank Γ K).signs.graph (compileGameToRank Γ K).outputCircuit.eval
        (topSystem (compileGameToRank Γ K).queries) (2 * M)) ∧
    (∀ (Γ : SuccinctTwoProverGame) (K : Nat),
      (compileGameToRank Γ K).outputCircuit.gateCount = Γ.totalGates + 1 ∧
      (compileGameToRank Γ K).outputCircuit.formulaNodes ≤ Γ.totalFormulaNodes + 16 + 10 * Γ.q₁ + 10 * Γ.q₂ + 10 * Γ.a₁ + 10 * Γ.a₂) ∧
    (∀ (I : GlobalRankEncoding.Instance), I.queries = 0 →
      ∀ {a : Nat}, IsRank I.signs.graph I.outputCircuit.eval (topSystem I.queries) a → a = 0) ∧
    (∀ (I : GlobalRankEncoding.Instance), 1 ≤ I.queries →
      ∀ {a : Nat}, IsRank I.signs.graph I.outputCircuit.eval (topSystem I.queries) a →
        let N := 2 ^ (I.queries - 1)
        let δ := if I.outputCircuit.eval (zeroTranscript I.queries) = I.outputCircuit.eval (fun _ => true) then 0 else 1
        let Γ := compileConflictGame (compileGlobalBlockGraph I) (I.queries - 1)
        δ ≤ a ∧ (a - δ) % 2 = 0 ∧ Γ.OptimalCount (N * (N - 1) + (a - δ) / 2) ∧
          (∀ M, Γ.OptimalCount M →
            a = 2 * M - 2 * (N * (N - 1)) + δ ∧
            2 * (N : ℚ) ^ 2 * ((M : ℚ) / (N : ℚ) ^ 2) + (δ : ℚ) = 2 * ((N * (N - 1) : Nat) : ℚ) + (a : ℚ) ∧
            2 * (N : ℝ) ^ 2 * ((M : ℝ) / (N : ℝ) ^ 2) + (δ : ℝ) = 2 * ((N * (N - 1) : Nat) : ℝ) + (a : ℝ)) ∧
        (roundTrip I).queries = 12 * I.queries + 2 ∧
        IsRank (roundTrip I).signs.graph (roundTrip I).outputCircuit.eval
          (topSystem (roundTrip I).queries) (a - δ + 2 * (N * (N - 1)))) ∧
    (∀ I : GlobalRankEncoding.Instance,
      (roundTrip I).outputCircuit.gateCount = 6 * I.outputCircuit.gateCount + 8 ∧
      (roundTrip I).outputCircuit.formulaNodes ≤ 6 * I.outputCircuit.formulaNodes + 276 * I.queries + 216 * I.queries * I.queries + 244) ∧
    Computes compileGameToRankBits ∧
    Computes roundTripBits ∧
    (Krentel.MetricReduction exactGlobalRank exactSuccinctAlpha ∧
     Krentel.MetricReduction exactSuccinctAlpha exactGlobalRank ∧
     Krentel.MetricReduction exactSuccinctAlpha exactTotalAlpha ∧
     Krentel.MetricReduction exactTotalAlpha exactSuccinctAlpha ∧
     Krentel.MetricReduction exactTotalAlpha exactGameCount ∧
     Krentel.MetricReduction exactGameCount exactTotalAlpha ∧
     Krentel.MetricReduction exactGameCount exactGlobalRank ∧
     Krentel.MetricReduction exactGlobalRank exactGameCount ∧
     Krentel.MetricReduction exactGlobalRank exactTotalAlpha ∧
     Krentel.MetricReduction exactTotalAlpha exactGlobalRank ∧
     Krentel.MetricReduction exactSuccinctAlpha exactGameCount ∧
     Krentel.MetricReduction exactGameCount exactSuccinctAlpha) ∧
    Krentel.MetricReduction exactGlobalRank exactActualRank ∧
    (∃ pre post : SATQueryCertificate.Generator, ∀ I : ActualRankEncoding.Instance,
      Respects I.signs.graph I.system →
      exactActualRank (ActualRankEncoding.encodeInstance I) =
        post.generate (SATQueryCertificate.frame (ActualRankEncoding.encodeInstance I)
          (exactSuccinctAlpha (pre.generate (ActualRankEncoding.encodeInstance I))))) :=
  ⟨fun Γ K _ hM => ⟨compileGameToRank_queries Γ K, compileGameToRank_rank Γ K hM⟩, compileGameToRank_size, r3_game_value_zero, fun I hq _ ha => let ⟨h1, h2, h3, h4⟩ := r3_game_value_affine I hq ha; ⟨h1, h2, h3, h4, r3_roundTrip_exact I hq ha⟩, r3_roundTrip_size, Computes.compileGameToRankBits, Computes.roundTripBits, r3_metric_equivalence, r3_metric_global_to_actual, r3_metric_actual_to_alpha_valid⟩

open ReverseGame BitEmit in
theorem r4UniformMIPMixture (tPoly : Polynomial Nat) {H : List Bool → Prop} (mip : UniformMIP H) :
    ∃ (J : List Bool → SuccinctTwoProverGame) (bPoly sPoly : Polynomial Nat),
      (∀ x : List Bool,
        (J x).r = tPoly.eval x.length + bPoly.eval x.length ∧
        (J x).q₁ = tPoly.eval x.length + bPoly.eval x.length ∧
        (J x).q₂ = tPoly.eval x.length + bPoly.eval x.length ∧
        (J x).a₁ = bPoly.eval x.length ∧
        (J x).a₂ = bPoly.eval x.length ∧
        (J x).size ≤ sPoly.eval x.length) ∧
      Computes (fun x => encodeGame (J x)) ∧
      (∀ (x : List Bool) (V : Nat), V < 2 ^ tPoly.eval x.length →
        (∀ k : Transcript (tPoly.eval x.length),
          H (thresholdQueryWord (tPoly.eval x.length) x k) ↔ binaryValue k ≤ V) →
        (J x).optCount / 2 ^ bPoly.eval x.length = V + 1) :=
  r4_uniform_mip_mixture tPoly mip

open ReverseGame in
theorem r4MetricCompleteness (hMIP : FeigeLovaszMIP₂) :
    NondeterministicTime.NEXP₂ MinRankHigh ∧
    InFPNEXP₂ exactMinRank ∧
    InFPNEXP₂ exactMinRankBits ∧
    MetricCompleteFPNEXP₂ exactGameCount ∧
    MetricCompleteFPNEXP₂ exactGlobalRank ∧
    MetricCompleteFPNEXP₂ BitOracleTime.globalRankBits ∧
    MetricCompleteFPNEXP₂ exactActualRank ∧
    MetricCompleteFPNEXP₂ BitOracleTime.actualRankBits ∧
    MetricCompleteFPNEXP₂ exactSuccinctAlpha ∧
    MetricCompleteFPNEXP₂ exactTotalAlpha ∧
    (ProbePreservingCompiler → MetricCompleteFPNEXP₂ exactMinRank ∧ MetricCompleteFPNEXP₂ exactMinRankBits) ∧
    (Nonempty (UniformMIP GlobalRankEncoding.Language) ∧
     Nonempty (UniformMIP ActualRankEncoding.Language) ∧
     Nonempty (UniformMIP MinRankHigh)) ∧
    Krentel.MetricReduction exactActualRank exactGlobalRank :=
  let ⟨c1, c2, c3, c4, c5, c6, c7⟩ := r4_metric_complete hMIP; ⟨minRankHigh_in_nexp, exactMinRank_in_fpnexp, exactMinRankBits_in_fpnexp, c1, c2, c3, c4, c5, c6, c7, r4_metric_complete_minRank hMIP, r4_threshold_mip hMIP, r4_actualRank_metric_to_global hMIP⟩

open ReverseGame in
theorem r4ThresholdLanguagesInNEXP (M : BitOracleTime.Machine) {L : List Bool → Prop}
    (hL : NondeterministicTime.NEXP₂ L) (time : Polynomial Nat) :
    NondeterministicTime.NEXP₂ (thresholdLang M L time) ∧
    NondeterministicTime.NEXP₂ (bitThresholdLang M L time) :=
  ⟨r4_threshold_language_in_nexp M hL time, r5_bitThreshold_language_in_nexp M hL time⟩

open ReverseGame BitEmit in
theorem r5BitDecisionCompleteness :
    ((∀ I : GlobalRankEncoding.Instance,
        lowestBitA (GlobalRankEncoding.encodeInstance I) ↔
          I.outputCircuit.eval (zeroTranscript I.queries) ≠ I.outputCircuit.eval (fun _ => true)) ∧
     (∀ I : ActualRankEncoding.Instance, Respects I.signs.graph I.system →
        (lowestBitR (ActualRankEncoding.encodeInstance I) ↔
          I.outputCircuit.eval (zeroTranscript I.queries) ≠ I.outputCircuit.eval (run I.system))) ∧
     (∀ I : ActualRankEncoding.Instance,
        lowestBitMu (ActualRankEncoding.encodeInstance I) ↔
          I.outputCircuit.eval (zeroTranscript I.queries) ≠ I.outputCircuit.eval (run I.system)) ∧
     Computes (fun w => [BitOracleTime.characteristic lowestBitA w]) ∧
     Computes (fun w => [BitOracleTime.characteristic lowestBitMu w])) ∧
    (∃ f : List Bool → List Bool, Computes f ∧
      ∀ I : ActualRankEncoding.Instance, Respects I.signs.graph I.system →
        f (ActualRankEncoding.encodeInstance I) =
          [BitOracleTime.characteristic lowestBitR (ActualRankEncoding.encodeInstance I)]) ∧
    (InPNEXP₂ bitA ∧ InPNEXP₂ bitR ∧ InPNEXP₂ bitMu ∧
     InPNEXP₂ bitABinary ∧ InPNEXP₂ bitRBinary ∧ InPNEXP₂ bitMuBinary) ∧
    (FeigeLovaszMIP₂ →
      PNEXP₂Complete bitA ∧ PNEXP₂Complete bitR ∧
      PNEXP₂Complete bitABinary ∧ PNEXP₂Complete bitRBinary) ∧
    (FeigeLovaszMIP₂ → ProbePreservingCompiler →
      PNEXP₂Complete bitMu ∧ PNEXP₂Complete bitMuBinary) :=
  ⟨r5_lowest_bit_in_P, r5_lowest_bit_R_promise_P, r5_membership, r5_pnexp_complete, r5_pnexp_complete_minRank⟩

/-! ### Bridges -/

section
open _root_.NPOracle.FixedModH2
open TodaExistential.Timed BitOracleTime

theorem fixedModBridgeUniformCheckableToH2 {O : List Bool → Prop}
    (h : FixedModField.UniformCheckable O) : H2Lowness.UniformCheckable O := _root_.NPOracle.FixedModH2.uniformCheckable_to_h2 h

theorem fixedModBridgeAkLownessOfH2 (ak : H2Lowness.ArvindKoblerNPMVLowness) :
    AKLownessHypothesis := _root_.NPOracle.FixedModH2.akLowness_of_h2 ak

theorem fixedModBridgeH2CollapseOfEqualities (h : H2Equalities) : H2Closure.H2Collapse := _root_.NPOracle.FixedModH2.h2Collapse_of_equalities h

theorem fixedModBridgeFixedModH2Collapse (q₀ : Nat) (hq : 2 ≤ q₀)
    (h : InBPPNPBatch (FixedModUniform.modLanguage q₀))
    (ak : H2Lowness.ArvindKoblerNPMVLowness) :
    H2Closure.H2Collapse := _root_.NPOracle.FixedModH2.fixed_mod_h2_collapse q₀ hq h ak

theorem fixedModBridgeFixedModH2CollapseOfClass (q₀ : Nat) (hq : 2 ≤ q₀)
    (h : ∀ L, FixedModUniform.InModP q₀ L → InBPPNPBatch L)
    (ak : H2Lowness.ArvindKoblerNPMVLowness) :
    H2Closure.H2Collapse := _root_.NPOracle.FixedModH2.fixed_mod_h2_collapse_of_class q₀ hq h ak

end

section
open _root_.NPOracle.ReverseGame
open BitEmit SATQueryCertificate

theorem rgBridgeProbePreservingCompilerExists : Nonempty ProbePreservingCompiler := _root_.NPOracle.ReverseGame.probePreservingCompiler_exists

theorem rgBridgeR4MetricCompleteMinRankDefault (hMIP : FeigeLovaszMIP₂) :
    MetricCompleteFPNEXP₂ exactMinRank ∧ MetricCompleteFPNEXP₂ exactMinRankBits := _root_.NPOracle.ReverseGame.r4_metric_complete_minRank_default hMIP

theorem rgBridgeR5PnexpCompleteMinRankDefault (hMIP : FeigeLovaszMIP₂) :
    PNEXP₂Complete bitMu ∧ PNEXP₂Complete bitMuBinary := _root_.NPOracle.ReverseGame.r5_pnexp_complete_minRank_default hMIP

end

/-! ### AppB -/

section
open _root_.NPOracle.LocalCert
variable {Query Outcome : Type}

theorem lcTvNonneg {α : Type} [Fintype α] (μ ν : α → ℝ) : 0 ≤ tv μ ν := _root_.NPOracle.LocalCert.tv_nonneg μ ν

theorem lcTvBernoulli (p p' : ℝ) : tv (bernDist p) (bernDist p') = |p - p'| := _root_.NPOracle.LocalCert.tv_bernoulli p p'

theorem lcTvEventDiff {α : Type} [Fintype α] (μ ν : α → ℝ)
    (hμ : (∑ x, μ x) = 1) (hν : (∑ x, ν x) = 1) (E : α → Prop) :
    |(∑ x, μ x * @ite ℝ (E x) (Classical.propDecidable _) 1 0) -
      (∑ x, ν x * @ite ℝ (E x) (Classical.propDecidable _) 1 0)| ≤ tv μ ν := _root_.NPOracle.LocalCert.tv_event_diff μ ν hμ hν E

theorem lcExecExpectDiffLe {p p' : Query → ℝ} (hp : ValidProb p) (hp' : ValidProb p') :
    ∀ {q : Nat} (T : AdaptiveTree Query Outcome q) {f : QueryTranscript Query Outcome q → ℝ},
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      |execExpect p T f - execExpect p' T f| ≤
        ∑ i : Fin q, stepQueryExpect p T i (fun z => |p z - p' z|) := _root_.NPOracle.LocalCert.execExpect_diff_le hp hp'

theorem lcTvTranscriptLe [Fintype Query] [Fintype Outcome]
    [DecidableEq Query] [DecidableEq Outcome]
    {p p' : Query → ℝ} (hp : ValidProb p) (hp' : ValidProb p')
    {q : Nat} (T : AdaptiveTree Query Outcome q) :
    tv (execTranscriptProb p T) (execTranscriptProb p' T) ≤
      ∑ i : Fin q, ∑ z : Query, stepMarginal p T i z * |p z - p' z| := _root_.NPOracle.LocalCert.tv_transcript_le hp hp' T

theorem lcTvTranscriptLeOccupancy [Fintype Query] [Fintype Outcome]
    [DecidableEq Query] [DecidableEq Outcome]
    {p p' : Query → ℝ} (hp : ValidProb p) (hp' : ValidProb p')
    {q : Nat} (hq : 0 < q) (T : AdaptiveTree Query Outcome q) :
    tv (execTranscriptProb p T) (execTranscriptProb p' T) ≤
      (q : ℝ) * ∑ z : Query, occupancy p T z * |p z - p' z| := _root_.NPOracle.LocalCert.tv_transcript_le_occupancy hp hp' hq T

theorem lcAvgTvTranscriptLe {Ω : Type} [Fintype Ω] [Fintype Query] [Fintype Outcome]
    [DecidableEq Query] [DecidableEq Outcome]
    {p p' : Query → ℝ} (hp : ValidProb p) (hp' : ValidProb p')
    {q : Nat} (hq : 0 < q) (T : Ω → AdaptiveTree Query Outcome q) :
    tv (avgTranscriptProb p T) (avgTranscriptProb p' T) ≤
      (q : ℝ) * ∑ z : Query, avgOccupancy p T z * |p z - p' z| := _root_.NPOracle.LocalCert.avg_tv_transcript_le hp hp' hq T

theorem lcDecisionExpectDiffLe {p p' : Query → ℝ} (hp : ValidProb p) (hp' : ValidProb p') :
    ∀ (d : OracleDecision Query Outcome) {f : List (Query × Bool) × Outcome → ℝ},
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      |decisionExpect p d f - decisionExpect p' d f| ≤
        countingExpect p d (fun z => |p z - p' z|) := _root_.NPOracle.LocalCert.decisionExpect_diff_le hp hp'

theorem lcDecisionHitProbLeCounting {p : Query → ℝ} (hp : ValidProb p) (bad : Query → Prop) :
    ∀ (d : OracleDecision Query Outcome),
      decisionHitProb p bad d ≤
        countingExpect p d (fun z => @ite ℝ (bad z) (Classical.propDecidable _) 1 0) := _root_.NPOracle.LocalCert.decisionHitProb_le_counting hp bad

theorem lcDiscProbApprox (m : Nat) (p : Query → ℝ) (z : Query)
    (hp0 : 0 ≤ p z) (hp1 : p z ≤ 1) :
    |discProb m p z - p z| ≤ 1 / (2 : ℝ) ^ m := _root_.NPOracle.LocalCert.discProb_approx m p z hp0 hp1

theorem lcDiscEvalEqExecExpect (m : Nat) (p : Query → ℝ) :
    ∀ {q : Nat} (T : AdaptiveTree Query Outcome q) (f : QueryTranscript Query Outcome q → ℝ),
      (∑ ks : Fin q → Fin (2 ^ m), f (evalDisc m p ks T)) / ((2 : ℝ) ^ m) ^ q =
        execExpect (discProb m p) T f := _root_.NPOracle.LocalCert.disc_eval_eq_execExpect m p

theorem lcFuzzySingleCount (m : Nat) (y ε : ℝ) (hε : 0 ≤ ε) :
    (eventCount (Fin (2 ^ m)) (fun k => |y - thresh m k| ≤ 3 * ε) : ℝ) ≤
      (6 * ε + 2 / (2 : ℝ) ^ m) * (2 : ℝ) ^ m := _root_.NPOracle.LocalCert.fuzzy_single_count m y ε hε

theorem lcFuzzyTreeBound (m : Nat) (p : Query → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (check : Query → Prop) :
    ∀ {q : Nat} (T : AdaptiveTree Query Outcome q),
      (eventCount (Fin q → Fin (2 ^ m)) (fun ks =>
        ∃ i : Fin q, let z := ((evalDisc m p ks T).1 i).1
          check z ∧ IsFuzzyAt m p ε z (ks i)) : ℝ) / ((2 : ℝ) ^ m) ^ q ≤
        (q : ℝ) * (6 * ε + 2 / (2 : ℝ) ^ m) := _root_.NPOracle.LocalCert.fuzzy_tree_bound m p hε check

end

section
open _root_.NPOracle.LocalCert

theorem lcThresholdGapIneq {ε T : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    T - T / (1 + ε) ^ 2 ≤ 3 * ε := _root_.NPOracle.LocalCert.threshold_gap_ineq hε0 hε1 hT0 hT1

theorem lcFirstErrorSoundness {N N₁ U : Nat} {ε T p : ℝ}
    (hN : 0 < N) (hN₁ : N₁ ≤ N) (hp : p = (N₁ : ℝ) / (N : ℝ))
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hfar : 3 * ε < |p - T|) (b_true b_claim : Bool)
    (hb : b_true = @decide (T < p) (Classical.propDecidable _))
    (hne : b_claim ≠ b_true) :
    (1 + ε) * (U : ℝ) < (N : ℝ) ∨
      (1 + ε) * (if b_claim then (N₁ : ℝ) else ((N - N₁ : Nat) : ℝ)) <
        (if b_claim then T else 1 - T) * (U : ℝ) := _root_.NPOracle.LocalCert.first_error_soundness hN hN₁ hp hε0 hε1 hT0 hT1 hfar b_true b_claim hb hne

theorem lcFirstErrorSoundnessNat {N N₁ U m εDen : Nat} {kT : Fin (2 ^ m)}
    (hN : 0 < N) (hN₁ : N₁ ≤ N) (hε : 4 ≤ εDen)
    (hfar : 3 * (1 / (εDen : ℝ)) < |(N₁ : ℝ) / (N : ℝ) - thresh m kT|)
    (b_claim : Bool)
    (hne : b_claim ≠ @decide (thresh m kT < (N₁ : ℝ) / (N : ℝ)) (Classical.propDecidable _)) :
    (εDen + 1) * U < εDen * N ∨
      (0 < reqLower m kT.val U b_claim ∧
        (εDen + 1) * (if b_claim then N₁ else N - N₁) < εDen * reqLower m kT.val U b_claim) := _root_.NPOracle.LocalCert.first_error_soundness_nat hN hN₁ hε hfar b_claim hne

theorem lcHonestCompletenessNat {N N₁ m : Nat} {kT : Fin (2 ^ m)}
    (hN : 0 < N) (_hN₁ : N₁ ≤ N) :
    let b_true := @decide (thresh m kT < (N₁ : ℝ) / (N : ℝ)) (Classical.propDecidable _)
    reqLower m kT.val N b_true ≤ if b_true then N₁ else N - N₁ := _root_.NPOracle.LocalCert.honest_completeness_nat hN _hN₁

theorem lcLocalCertBudgetCombine {e_R h_x ε Δ η : ℝ} {q : Nat}
    (hε : 0 ≤ ε) (hΔ : 0 ≤ Δ) :
    e_R + h_x + (q : ℝ) * Δ + η ≤
      e_R + h_x + 6 * (q : ℝ) * ε + 4 * (q : ℝ) * Δ + η ∧
    e_R + h_x + (q : ℝ) * Δ + (q : ℝ) * (6 * ε + 2 * Δ) + η ≤
      e_R + h_x + 6 * (q : ℝ) * ε + 4 * (q : ℝ) * Δ + η := _root_.NPOracle.LocalCert.localCert_budget_combine hε hΔ

theorem lcDiscCouplingTv {Ω Query Outcome : Type} [Fintype Ω] [Fintype Query] [Fintype Outcome]
    [DecidableEq Query] [DecidableEq Outcome] (m : Nat) {p : Query → ℝ} (hp : ValidProb p)
    {q : Nat} (hq : 0 < q) (T : Ω → AdaptiveTree Query Outcome q) :
    tv (avgTranscriptProb p T) (avgTranscriptProb (discProb m p) T) ≤ (q : ℝ) / (2 : ℝ) ^ m := _root_.NPOracle.LocalCert.disc_coupling_tv m hp hq T

theorem lcDiscBadEventBound {Ω Query Outcome : Type} [Fintype Ω] (m : Nat)
    {p : Query → ℝ} (hp : ValidProb p) {q : Nat} (T : Ω → AdaptiveTree Query Outcome q)
    (target : Outcome) (bad : Query → Prop) (e_R h_x : ℝ)
    (he : avgExecExpect p T (fun _ ty => @ite ℝ (ty.2 ≠ target) (Classical.propDecidable _) 1 0) ≤ e_R)
    (hh : avgExecExpect p T (fun _ ty => @ite ℝ (∃ i : Fin q, bad (ty.1 i).1) (Classical.propDecidable _) 1 0) ≤ h_x) :
    (eventCount (Ω × (Fin q → Fin (2 ^ m))) (fun a =>
      let tr := evalDisc m p a.2 (T a.1)
      tr.2 ≠ target ∨ ∃ i : Fin q, bad (tr.1 i).1) : ℝ) /
      ((Fintype.card Ω : ℝ) * ((2 : ℝ) ^ m) ^ q) ≤ e_R + h_x + (q : ℝ) / (2 : ℝ) ^ m := _root_.NPOracle.LocalCert.disc_bad_event_bound m hp T target bad e_R h_x he hh

end

section
open _root_.NPOracle.LocalCert
open Polynomial BitEmit SATQueryCertificate RawSATBatch ThresholdEncoding AdaptiveSATBlocks BinaryResidue H2Lowness FiniteConcentration TodaExistential.Timed

theorem lcAmMajorityAmplifyPowTwo {c p : Nat} (f : Transcript c → Transcript p → Bool) (s : Nat) :
    let rep := 6 * s
    let g (R : Transcript (2 * rep * c)) (Y : Transcript (2 * rep * p)) : Bool :=
      decide (rep < ∑ i : Fin (2 * rep), if f (readTable R i) (readTable Y i) then 1 else 0)
    (3 * eventCount (Transcript c) (fun r => ¬ ∃ y, f r y = true) ≤ Fintype.card (Transcript c) →
      2 ^ s * eventCount (Transcript (2 * rep * c)) (fun R => ¬ ∃ Y, g R Y = true) ≤
        Fintype.card (Transcript (2 * rep * c))) ∧
    (3 * eventCount (Transcript c) (fun r => ∃ y, f r y = true) ≤ Fintype.card (Transcript c) →
      2 ^ s * eventCount (Transcript (2 * rep * c)) (fun R => ∃ Y, g R Y = true) ≤
        Fintype.card (Transcript (2 * rep * c))) := _root_.NPOracle.LocalCert.am_majority_amplify_pow_two f s

theorem lcAmConstantGapToThird {c p eNum eDen : Nat}
    (hgap : 2 * eNum < eDen)
    (f : Transcript c → Transcript p → Bool) :
    let K := 16 * eDen ^ 2
    let g (R : Transcript (2 * K * c)) (Y : Transcript (2 * K * p)) : Bool :=
      decide (K < ∑ i : Fin (2 * K), if f (readTable R i) (readTable Y i) then 1 else 0)
    (eDen * eventCount (Transcript c) (fun r => ¬ ∃ y, f r y = true) ≤
        eNum * Fintype.card (Transcript c) →
      3 * eventCount (Transcript (2 * K * c)) (fun R => ¬ ∃ Y, g R Y = true) ≤
        Fintype.card (Transcript (2 * K * c))) ∧
    (eDen * eventCount (Transcript c) (fun r => ∃ y, f r y = true) ≤
        eNum * Fintype.card (Transcript c) →
      3 * eventCount (Transcript (2 * K * c)) (fun R => ∃ Y, g R Y = true) ≤
        Fintype.card (Transcript (2 * K * c))) := _root_.NPOracle.LocalCert.am_constant_gap_to_third hgap f

theorem lcAmOfConstantGap {eNum eDen : Nat} (hgap : 2 * eNum < eDen) {L : List Bool → Prop}
    (V : Generator) (c p : Polynomial Nat)
    (hL : ∀ w : List Bool,
      (L w → eDen * eventCount (Transcript (c.eval w.length)) (fun r => ¬ amAccepts V c p w r) ≤
        eNum * Fintype.card (Transcript (c.eval w.length))) ∧
      (¬ L w → eDen * eventCount (Transcript (c.eval w.length)) (amAccepts V c p w) ≤
        eNum * Fintype.card (Transcript (c.eval w.length)))) :
    InAM L := _root_.NPOracle.LocalCert.am_of_constant_gap hgap V c p hL

theorem lcAmamGapToAm {eNum eDen : Nat} (hgap : 2 * eNum < eDen) {L : List Bool → Prop}
    (h : InAMAMGap eNum eDen L) : InAM L := _root_.NPOracle.LocalCert.amam_gap_to_am hgap h

theorem lcAmamSubsetAm {L : List Bool → Prop} (h : InAMAM L) : InAM L := _root_.NPOracle.LocalCert.amam_subset_am h

theorem lcAmamValueToGap {eNum eDen : Nat} {L : List Bool → Prop}
    (h : InAMAMValue eNum eDen L) :
    InAMAMGap (3 * eNum) eDen L := _root_.NPOracle.LocalCert.amam_value_to_gap h

theorem lcAmOfEventually {L : List Bool → Prop} (cut : Nat) (K : List Bool → Prop)
    (hK : InAM K) (hagree : ∀ w : List Bool, cut ≤ w.length → (L w ↔ K w)) :
    InAM L := _root_.NPOracle.LocalCert.am_of_eventually cut K hK hagree

end

section
open _root_.NPOracle.LocalCert
open BitEmit SATQueryCertificate RawSATBatch ThresholdEncoding AdaptiveSATBlocks BinaryResidue H2Lowness ProjectionBucket MultiRoundSim TodaExistential.Timed

theorem lcAffineHashUniform {k ℓ : Nat} (x : Transcript ℓ) (u : Transcript k) :
    2 ^ k * eventCount (Transcript (k * ℓ) × Transcript k) (fun ab => affineHash ab.1 ab.2 x = u) =
      Fintype.card (Transcript (k * ℓ) × Transcript k) := _root_.NPOracle.LocalCert.affineHash_uniform x u

theorem lcAffineHashPairwise {k ℓ : Nat} {x y : Transcript ℓ} (hne : x ≠ y)
    (u v : Transcript k) :
    4 ^ k * eventCount (Transcript (k * ℓ) × Transcript k)
        (fun ab => affineHash ab.1 ab.2 x = u ∧ affineHash ab.1 ab.2 y = v) =
      Fintype.card (Transcript (k * ℓ) × Transcript k) := _root_.NPOracle.LocalCert.affineHash_pairwise hne u v

theorem lcAffineHashHitComplete {k ℓ : Nat} (S : Finset (Transcript ℓ))
    (hbig : 4 * 2 ^ k ≤ S.card) :
    4 * eventCount (Transcript (k * ℓ) × Transcript k)
        (fun ab => ¬ ∃ x ∈ S, affineHash ab.1 ab.2 x = fun _ => false) ≤
      Fintype.card (Transcript (k * ℓ) × Transcript k) := _root_.NPOracle.LocalCert.affineHash_hit_complete S hbig

theorem lcAffineHashHitSound {k ℓ : Nat} (S : Finset (Transcript ℓ))
    (hsmall : 8 * S.card ≤ 2 ^ k) :
    8 * eventCount (Transcript (k * ℓ) × Transcript k)
        (fun ab => ∃ x ∈ S, affineHash ab.1 ab.2 x = fun _ => false) ≤
      Fintype.card (Transcript (k * ℓ) × Transcript k) := _root_.NPOracle.LocalCert.affineHash_hit_sound S hsmall

theorem lcGs86TrialCorrect {ℓ εDen M : Nat} (hε : 1 ≤ εDen) (mem : Transcript ℓ → Bool) :
    let cnt := eventCount (Transcript ℓ) (fun w => mem w = true)
    (M ≤ cnt →
      3 * eventCount (Transcript (gs86TrialCoins ℓ εDen))
        (fun r => ¬ ∃ y, gs86Trial ℓ εDen M mem r y = true) ≤
        Fintype.card (Transcript (gs86TrialCoins ℓ εDen))) ∧
    ((εDen + 1) * cnt < εDen * M →
      3 * eventCount (Transcript (gs86TrialCoins ℓ εDen))
        (fun r => ∃ y, gs86Trial ℓ εDen M mem r y = true) ≤
        Fintype.card (Transcript (gs86TrialCoins ℓ εDen))) := _root_.NPOracle.LocalCert.gs86Trial_correct hε mem

theorem lcGs86CheckCorrect {ℓ εDen δInv M : Nat} (hε : 1 ≤ εDen)
    (mem : Transcript ℓ → Bool) :
    let cnt := eventCount (Transcript ℓ) (fun w => mem w = true)
    (M ≤ cnt →
      δInv * eventCount (Transcript (gs86Coins ℓ εDen δInv))
        (fun r => ¬ ∃ y, gs86Check ℓ εDen δInv M mem r y = true) ≤
        Fintype.card (Transcript (gs86Coins ℓ εDen δInv))) ∧
    ((εDen + 1) * cnt < εDen * M →
      δInv * eventCount (Transcript (gs86Coins ℓ εDen δInv))
        (fun r => ∃ y, gs86Check ℓ εDen δInv M mem r y = true) ≤
        Fintype.card (Transcript (gs86Coins ℓ εDen δInv))) := _root_.NPOracle.LocalCert.gs86Check_correct hε mem

theorem lcGs86Counts {A : Type} {s : A → List Bool} {ℓ εDen δInv : A → Nat}
    (hℓ : Counts s ℓ) (hε : Counts s εDen) (hδ : Counts s δInv) :
    Counts s (fun a => gs86Coins (ℓ a) (εDen a) (δInv a)) ∧
    Counts s (fun a => gs86Proof (ℓ a) (εDen a) (δInv a)) := _root_.NPOracle.LocalCert.gs86_counts hℓ hε hδ

theorem lcGs86TrialWriter {A : Type} {s : A → List Bool} {ℓ εDen uW M : A → Nat}
    (hℓ : Counts s ℓ) (hε : Counts s εDen) (huW : Counts s uW)
    (hM : Writes s (fun a => lowBits (uW a) (M a))) (hMfit : ∀ a, M a < 2 ^ uW a)
    (mem : ∀ a, Transcript (ℓ a) → Bool)
    (hmem : ∀ {Y : Type} {t : Y → List Bool} (u : Y → A) (w : ∀ y, Transcript (ℓ (u y))),
      Writes t (fun y => s (u y)) → Writes t (fun y => List.ofFn (w y)) →
      Tests t (fun y => mem (u y) (w y)))
    (coins : ∀ a, Transcript (gs86TrialCoins (ℓ a) (εDen a)))
    (hcoins : Writes s (fun a => List.ofFn (coins a)))
    (proof : ∀ a, Transcript (gs86TrialProof (ℓ a) (εDen a)))
    (hproof : Writes s (fun a => List.ofFn (proof a))) :
    Tests s (fun a => gs86Trial (ℓ a) (εDen a) (M a) (mem a) (coins a) (proof a)) := _root_.NPOracle.LocalCert.gs86Trial_writer hℓ hε huW hM hMfit mem hmem coins hcoins proof hproof

theorem lcGs86CheckWriter {A : Type} {s : A → List Bool} {ℓ εDen δInv uW M : A → Nat}
    (hℓ : Counts s ℓ) (hε : Counts s εDen) (hδ : Counts s δInv) (huW : Counts s uW)
    (hM : Writes s (fun a => lowBits (uW a) (M a))) (hMfit : ∀ a, M a < 2 ^ uW a)
    (mem : ∀ a, Transcript (ℓ a) → Bool)
    (hmem : ∀ {Y : Type} {t : Y → List Bool} (u : Y → A) (w : ∀ y, Transcript (ℓ (u y))),
      Writes t (fun y => s (u y)) → Writes t (fun y => List.ofFn (w y)) →
      Tests t (fun y => mem (u y) (w y)))
    (coins : ∀ a, Transcript (gs86Coins (ℓ a) (εDen a) (δInv a)))
    (hcoins : Writes s (fun a => List.ofFn (coins a)))
    (proof : ∀ a, Transcript (gs86Proof (ℓ a) (εDen a) (δInv a)))
    (hproof : Writes s (fun a => List.ofFn (proof a))) :
    Tests s (fun a => gs86Check (ℓ a) (εDen a) (δInv a) (M a) (mem a) (coins a) (proof a)) := _root_.NPOracle.LocalCert.gs86Check_writer hℓ hε hδ huW hM hMfit mem hmem coins hcoins proof hproof

theorem lcApproxUpperBoundAmplify {witLen : Nat → Nat} {ver : List Bool → List Bool → Bool}
    {GoodCtx : List Bool → Prop} (P : ApproxUpperBoundAM witLen ver GoodCtx)
    {t : List Bool} (ht : GoodCtx t) {U εDen δInv : Nat}
    (hε : 4 ≤ εDen) (hU1 : 1 ≤ U) (hU2 : U ≤ 2 ^ witLen t.length) :
    (witCount witLen ver t ≤ U →
      δInv * eventCount (Transcript (P.ampCoins t.length εDen δInv))
        (fun r => ¬ ∃ y, P.ampCheck t U εDen δInv r y = true) ≤
        Fintype.card (Transcript (P.ampCoins t.length εDen δInv))) ∧
    ((εDen + 1) * U < εDen * witCount witLen ver t →
      δInv * eventCount (Transcript (P.ampCoins t.length εDen δInv))
        (fun r => ∃ y, P.ampCheck t U εDen δInv r y = true) ≤
        Fintype.card (Transcript (P.ampCoins t.length εDen δInv))) := _root_.NPOracle.LocalCert.approxUpperBound_amplify P ht hε hU1 hU2

theorem lcApproxUpperBoundAmpCounts {witLen : Nat → Nat} {ver : List Bool → List Bool → Bool}
    {GoodCtx : List Bool → Prop} (P : ApproxUpperBoundAM witLen ver GoodCtx)
    {A : Type} {s t : A → List Bool} {εDen δInv : A → Nat}
    (ht : Writes s t) (hε : Counts s εDen) (hδ : Counts s δInv) :
    Counts s (fun a => P.ampCoins (t a).length (εDen a) (δInv a)) ∧
    Counts s (fun a => P.ampProof (t a).length (εDen a) (δInv a)) := _root_.NPOracle.LocalCert.approxUpperBound_amp_counts P ht hε hδ

theorem lcApproxUpperBoundAmpWriter {witLen : Nat → Nat} {ver : List Bool → List Bool → Bool}
    {GoodCtx : List Bool → Prop} (P : ApproxUpperBoundAM witLen ver GoodCtx)
    {A : Type} {s t : A → List Bool} {U εDen δInv : A → Nat}
    (ht : Writes s t) (hε : Counts s εDen) (hδ : Counts s δInv)
    (hU : Writes s (fun a => lowBits (witLen (t a).length + 1) (U a)))
    (hUfit : ∀ a, U a ≤ 2 ^ witLen (t a).length)
    (coins : ∀ a, Transcript (P.ampCoins (t a).length (εDen a) (δInv a)))
    (hcoins : Writes s (fun a => List.ofFn (coins a)))
    (proof : ∀ a, Transcript (P.ampProof (t a).length (εDen a) (δInv a)))
    (hproof : Writes s (fun a => List.ofFn (proof a))) :
    Tests s (fun a => P.ampCheck (t a) (U a) (εDen a) (δInv a) (coins a) (proof a)) := _root_.NPOracle.LocalCert.approxUpperBound_amp_writer P ht hε hδ hU hUfit coins hcoins proof hproof

theorem lcGs86ComplementUpper {ℓ εDen δInv U : Nat} (hε : 1 ≤ εDen) (hU : U ≤ 2 ^ ℓ)
    (mem : Transcript ℓ → Bool) :
    let cnt := eventCount (Transcript ℓ) (fun w => mem w = true)
    (cnt ≤ U →
      δInv * eventCount (Transcript (gs86Coins ℓ εDen δInv))
        (fun r => ¬ ∃ y, gs86Check ℓ εDen δInv (2 ^ ℓ - U) (fun w => !mem w) r y = true) ≤
        Fintype.card (Transcript (gs86Coins ℓ εDen δInv))) ∧
    ((εDen + 1) * (2 ^ ℓ - cnt) < εDen * (2 ^ ℓ - U) →
      δInv * eventCount (Transcript (gs86Coins ℓ εDen δInv))
        (fun r => ∃ y, gs86Check ℓ εDen δInv (2 ^ ℓ - U) (fun w => !mem w) r y = true) ≤
        Fintype.card (Transcript (gs86Coins ℓ εDen δInv))) := _root_.NPOracle.LocalCert.gs86_complement_upper hε hU mem

end

section
open _root_.NPOracle.LocalCert
open Polynomial BitEmit BitOracleTime BitOracleReplay SATQueryCertificate RawSATBatch ThresholdEncoding AdaptiveSATBlocks BinaryResidue H2Lowness ProjectionBucket MultiRoundSim TodaExistential.Timed

theorem lcLocalCertCorollary1Budget {L : List Bool → Prop} (S : LocalCertSystem L)
    (target : Bool) (εDen mPoly ηInv : Polynomial Nat)
    (hε : ∀ n, 4 ≤ εDen.eval n) (hη : ∀ n, 1 ≤ ηInv.eval n) :
    ∃ P : AMAMProtocol, ∀ x : List Bool,
      let q := S.queries.eval x.length
      let e_R := S.errProb x
      let h_x := S.badProb x
      let ε : ℝ := 1 / ↑(εDen.eval x.length)
      let Δ : ℝ := 1 / (2 : ℝ) ^ (mPoly.eval x.length)
      let η : ℝ := 1 / ↑(ηInv.eval x.length)
      (characteristic L x = target →
        (eventCount (Transcript (P.r₁.eval x.length)) (fun a₁ =>
          ¬ ∃ y₁, ηInv.eval x.length * eventCount (Transcript (P.r₂.eval x.length))
            (fun a₂ => ¬ amamInnerAccepts P x a₁ y₁ a₂) ≤
            Fintype.card (Transcript (P.r₂.eval x.length))) : ℝ) /
          (Fintype.card (Transcript (P.r₁.eval x.length)) : ℝ) ≤ e_R + h_x + (q : ℝ) * Δ ∧
        1 - amamValue P x ≤ e_R + h_x + 6 * (q : ℝ) * ε + 4 * (q : ℝ) * Δ + η) ∧
      (characteristic L x ≠ target →
        (eventCount (Transcript (P.r₁.eval x.length)) (fun a₁ =>
          ∃ y₁, Fintype.card (Transcript (P.r₂.eval x.length)) <
            ηInv.eval x.length * eventCount (Transcript (P.r₂.eval x.length))
              (amamInnerAccepts P x a₁ y₁)) : ℝ) /
          (Fintype.card (Transcript (P.r₁.eval x.length)) : ℝ) ≤
          e_R + h_x + 6 * (q : ℝ) * ε + 3 * (q : ℝ) * Δ ∧
        amamValue P x ≤ e_R + h_x + 6 * (q : ℝ) * ε + 4 * (q : ℝ) * Δ + η) := _root_.NPOracle.LocalCert.localCert_corollary1_budget S target εDen mPoly ηInv hε hη

theorem lcLocalCertCorollary1AmCoam {L : List Bool → Prop} (S : LocalCertSystem L)
    (heventual : ∃ cut : Nat, ∀ x : List Bool, cut ≤ x.length → S.badProb x ≤ (1 / 12 : ℝ)) :
    InAMInterCoAM L := _root_.NPOracle.LocalCert.localCert_corollary1_am_coam S heventual

end

section
open _root_.NPOracle.LocalCert
open Polynomial TodaExistential TodaExistential.Quantifiers BitEmit BitOracleTime BitOracleReplay BitQuerySubstitution SATQueryCertificate RawSATBatch ThresholdEncoding AdaptiveSATBlocks BinaryResidue TodaExistential.Timed H2Lowness H2Closure

theorem lcNpSubsetAm {L : List Bool → Prop} (h : InNP L) : InAM L := _root_.NPOracle.LocalCert.np_subset_am h

theorem lcAmClosedManyOne {L K : List Bool → Prop}
    (hred : ∃ G : Generator, ∀ w : List Bool, L w ↔ K (G.generate w)) (hK : InAM K) :
    InAM L := _root_.NPOracle.LocalCert.am_closed_many_one hred hK

theorem lcCoamSatImpliesAmInterCoamSat
    (h : InAM (fun w => ¬ CircuitSATGeneratorTM.SAT w)) :
    InAMInterCoAM CircuitSATGeneratorTM.SAT := _root_.NPOracle.LocalCert.coam_sat_implies_am_inter_coam_sat h

theorem lcLowSatImpliesPhCollapse (hlow : LowForSigmaTwo CircuitSATGeneratorTM.SAT) :
    InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo := _root_.NPOracle.LocalCert.low_sat_implies_ph_collapse hlow

theorem lcBhzOfNpHard {L : List Bool → Prop} (hHard : NPHard L)
    (hcoAM : InAM (fun w => ¬ L w)) :
    (∀ K : List Bool → Prop, InNP K → InAM (fun w => ¬ K w)) ∧
      InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo := _root_.NPOracle.LocalCert.bhz_of_np_hard hHard hcoAM

theorem lcLocalCertNpHardCollapse {L : List Bool → Prop} (S : LocalCertSystem L)
    (hHard : NPHard L)
    (heventual : ∃ cut : Nat, ∀ x : List Bool, cut ≤ x.length → S.badProb x ≤ (1 / 12 : ℝ)) :
    (∀ K : List Bool → Prop, InNP K → InAM (fun w => ¬ K w)) ∧
      InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo := _root_.NPOracle.LocalCert.localCert_np_hard_collapse S hHard heventual

theorem lcBppOracleSubsetSigmaTwoOracle {O L : List Bool → Prop} (h : InBPPOracle O L) :
    InSigmaTwoOracle O L ∧ InSigmaTwoOracle O (fun w => ¬ L w) := _root_.NPOracle.LocalCert.bpp_oracle_subset_sigma_two_oracle h

end

section
open _root_.NPOracle.LocalCert
open Occupancy TodaExistential.Timed

theorem lcOccupancyHitBound {Ω Q Outcome : Type} [Fintype Ω] [Fintype Q] [DecidableEq Q]
    {p : Q → ℝ} (hp : ValidProb p) {q : Nat} (hq : 0 < q)
    (T : Ω → AdaptiveTree Q Outcome q) (bad : Q → Prop) :
    treeHitProb p T bad ≤ (q : ℝ) * eventMass (avgOccupancy p T) bad := _root_.NPOracle.LocalCert.occupancy_hit_bound hp hq T bad

theorem lcContextOccupancyHitBound {Ω Q Ctx Outcome : Type} [Fintype Ω] [Fintype Q]
    [Fintype Ctx] [DecidableEq Q] [DecidableEq Ctx]
    {p : Q → ℝ} (hp : ValidProb p) {q : Nat} (hq : 0 < q)
    (T : Ω → AdaptiveTree Q Outcome q) (τ : Q → Ctx) (badCtx : Ctx → Prop) :
    treeHitProb p T (fun z => badCtx (τ z)) ≤
      (q : ℝ) * eventMass (pushforward τ (avgOccupancy p T)) badCtx := _root_.NPOracle.LocalCert.context_occupancy_hit_bound hp hq T τ badCtx

theorem lcVariableQueryHitBound {Q Outcome : Type} [Fintype Q] [DecidableEq Q]
    {p : Q → ℝ} (hp : ValidProb p) (d : OracleDecision Q Outcome) (bad : Q → Prop) :
    decisionHitProb p bad d ≤ ∑ z : Q, countingMeasure p d z * Occupancy.indicator bad z := _root_.NPOracle.LocalCert.variable_query_hit_bound hp d bad

theorem lcSecondOrderHitBound {Ω Q Outcome : Type} [Fintype Ω] [Fintype Q] [DecidableEq Q]
    {p : Q → ℝ} (hp : ValidProb p) {q : Nat} (hq : 0 < q)
    (T : Ω → AdaptiveTree Q Outcome q) (bad : Q → Prop)
    (prior density : Q → ℝ) (hprior0 : ∀ z, 0 ≤ prior z) (hprior1 : (∑ z, prior z) = 1)
    (hdens1 : mean prior density = 1)
    (hrad : ∀ z, avgOccupancy p T z = prior z * density z) :
    let β := eventMass prior bad
    let K := secondMoment prior density
    treeHitProb p T bad ≤ min 1 ((q : ℝ) * (β + Real.sqrt ((K - 1) * (β * (1 - β))))) := _root_.NPOracle.LocalCert.second_order_hit_bound hp hq T bad prior density hprior0 hprior1 hdens1 hrad

theorem lcSecondOrderSharpDensity {Q : Type} [Fintype Q] (prior : Q → ℝ)
    (htotal : (∑ z, prior z) = 1) (bad : Q → Prop) (β v : ℝ)
    (hβ : eventMass prior bad = β) (hlo : 0 < β) (hhi : β < 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    ∃ density : Q → ℝ, (∀ z, 0 ≤ density z) ∧ mean prior density = 1 ∧
      mean prior (fun z => density z * Occupancy.indicator bad z) = v ∧
      secondMoment prior density = v ^ 2 / β + (1 - v) ^ 2 / (1 - β) ∧
      secondMoment prior density = 1 + (v - β) ^ 2 / (β * (1 - β)) := _root_.NPOracle.LocalCert.second_order_sharp_density prior htotal bad β v hβ hlo hhi hv

theorem lcSecondMomentConvex {Q : Type} [Fintype Q] {q : Nat} (hq : 0 < q)
    (prior : Q → ℝ) (hprior0 : ∀ z, 0 ≤ prior z) (density : Fin q → Q → ℝ) :
    secondMoment prior (fun z => (1 / (q : ℝ)) * ∑ i : Fin q, density i z) ≤
      (1 / (q : ℝ)) * ∑ i : Fin q, secondMoment prior (density i) := _root_.NPOracle.LocalCert.second_moment_convex hq prior hprior0 density

theorem lcRenyiHitBound {Ω Q Outcome : Type} [Fintype Ω] [Fintype Q] [DecidableEq Q]
    {α : ℝ} (hα : 1 < α) {p : Q → ℝ} (hp : ValidProb p) {q : Nat} (hq : 0 < q)
    (T : Ω → AdaptiveTree Q Outcome q) (s : Finset Q)
    (prior density : Q → ℝ) (hprior0 : ∀ z, 0 ≤ prior z) (hdens0 : ∀ z, 0 ≤ density z)
    (hrad : ∀ z, avgOccupancy p T z = prior z * density z) :
    treeHitProb p T (fun z => z ∈ s) ≤
      (q : ℝ) * (renyiMoment α prior density ^ (1 / α) * eventPrior s prior ^ ((α - 1) / α)) := _root_.NPOracle.LocalCert.renyi_hit_bound hα hp hq T s prior density hprior0 hdens0 hrad

theorem lcRenyiOccupancyBinaryDivergence {Q : Type} [Fintype Q] {α : ℝ} (hα : 1 < α)
    (s : Finset Q) {prior density : Q → ℝ}
    (hprior0 : ∀ z, 0 ≤ prior z) (hdens0 : ∀ z, 0 ≤ density z)
    (hprior1 : (∑ z, prior z) = 1) (hdens1 : mean prior density = 1) :
    Real.log (bernoulliMoment α (eventPrior s prior) (eventMean s prior density)) / (α - 1) ≤
      renyiDivergence α prior density := _root_.NPOracle.LocalCert.renyi_occupancy_binary_divergence hα s hprior0 hdens0 hprior1 hdens1

theorem lcSecondOrderEscapeLb {Q : Type} [Fintype Q] {prior density : Q → ℝ}
    (hprior0 : ∀ z, 0 ≤ prior z) (hprior1 : (∑ z, prior z) = 1) (hdens1 : mean prior density = 1)
    (bad : Q → Prop) {c : ℝ} {q : Nat} (hq : 0 < q)
    (hlo : 0 < eventMass prior bad) (hhi : eventMass prior bad < 1)
    (hv : c / (q : ℝ) ≤ mean prior (fun z => density z * Occupancy.indicator bad z)) :
    let β := eventMass prior bad
    1 + (max 0 (c / (q : ℝ) - β)) ^ 2 / (β * (1 - β)) ≤ secondMoment prior density := _root_.NPOracle.LocalCert.second_order_escape_lb hprior0 hprior1 hdens1 bad hq hlo hhi hv

theorem lcRenyiEscapeLb {Q : Type} [Fintype Q] {α c : ℝ} {q : Nat}
    (hα : 1 < α) (hc : 0 < c) (hq : 0 < q) (s : Finset Q) {prior density : Q → ℝ}
    (hprior0 : ∀ z, 0 ≤ prior z) (hdens0 : ∀ z, 0 ≤ density z)
    (hβ : 0 < eventPrior s prior)
    (hv : c / (q : ℝ) ≤ eventMean s prior density) :
    Real.log (1 / eventPrior s prior) - (α / (α - 1)) * Real.log ((q : ℝ) / c) ≤
      renyiDivergence α prior density := _root_.NPOracle.LocalCert.renyi_escape_lb hα hc hq s hprior0 hdens0 hβ hv

theorem lcLocalCertContrapositiveHit {L : List Bool → Prop} (S : LocalCertSystem L)
    (hHard : NPHard L) (hSep : InSigmaTwo ≠ InPiTwo) :
    ∀ cut : Nat, ∃ x : List Bool, cut ≤ x.length ∧ (1 / 12 : ℝ) < S.badProb x := _root_.NPOracle.LocalCert.localCert_contrapositive_hit S hHard hSep

theorem lcLocalCertEscapeConcentration {L : List Bool → Prop} (S : LocalCertSystem L)
    (hHard : NPHard L) (hSep : InSigmaTwo ≠ InPiTwo)
    (Q : Nat → Type) [∀ n, Fintype (Q n)]
    (prior : ∀ n, Q n → ℝ) (bad : ∀ n, Finset (Q n))
    (density : ∀ x : List Bool, Q x.length → ℝ)
    (hprior0 : ∀ n z, 0 ≤ prior n z)
    (hprior1 : ∀ n, (∑ z, prior n z) = 1)
    (hβlo : ∀ n, 0 < eventPrior (bad n) (prior n))
    (hβhi : ∀ n, eventPrior (bad n) (prior n) < 1)
    (hdens0 : ∀ x z, 0 ≤ density x z)
    (hdens1 : ∀ x, mean (prior x.length) (density x) = 1)
    (hhit : ∀ x, S.badProb x ≤ (↑(S.queries.eval x.length) : ℝ) *
      eventMean (bad x.length) (prior x.length) (density x)) :
    ∀ cut : Nat, ∃ x : List Bool, cut ≤ x.length ∧
      let q := S.queries.eval x.length
      let β := eventPrior (bad x.length) (prior x.length)
      1 + (max 0 ((1 / 12 : ℝ) / (q : ℝ) - β)) ^ 2 / (β * (1 - β)) ≤
        secondMoment (prior x.length) (density x) ∧
      ∀ α : ℝ, 1 < α →
        Real.log (1 / β) - (α / (α - 1)) * Real.log (12 * (q : ℝ)) ≤
          renyiDivergence α (prior x.length) (density x) := _root_.NPOracle.LocalCert.localCert_escape_concentration S hHard hSep Q prior bad density hprior0 hprior1 hβlo hβhi hdens0 hdens1 hhit

theorem lcSoftErrorTvBound {Ω Q Outcome : Type} [Fintype Ω] [Fintype Q] [Fintype Outcome]
    [DecidableEq Q] [DecidableEq Outcome]
    {p p' : Q → ℝ} (hp : ValidProb p) (hp' : ValidProb p')
    {q : Nat} (hq : 0 < q) (T : Ω → AdaptiveTree Q Outcome q)
    (prior density : Q → ℝ) (hprior0 : ∀ z, 0 ≤ prior z) (hprior1 : (∑ z, prior z) = 1)
    (hdens1 : mean prior density = 1)
    (hrad : ∀ z, avgOccupancy p T z = prior z * density z) :
    let e (z : Q) := |p z - p' z|
    let β := mean prior e
    let K := secondMoment prior density
    tv (avgTranscriptProb p T) (avgTranscriptProb p' T) ≤
      (q : ℝ) * (β + Real.sqrt ((K - 1) * variance prior e)) ∧
    (q : ℝ) * (β + Real.sqrt ((K - 1) * variance prior e)) ≤
      (q : ℝ) * (β + Real.sqrt ((K - 1) * (β * (1 - β)))) := _root_.NPOracle.LocalCert.soft_error_tv_bound hp hp' hq T prior density hprior0 hprior1 hdens1 hrad

end

section
open _root_.NPOracle.LocalCert
open Polynomial BitEmit BitOracleTime BitOracleReplay BitQuerySubstitution SATQueryCertificate RawSATBatch ThresholdEncoding AdaptiveSATBlocks BinaryResidue TodaExistential.Timed H2Lowness H2Closure RandomQuery BatchAdvice PrefixSearch MultiRoundSim

theorem lcRsrBatchTwoSidedAdvice {L : List Bool → Prop}
    (hRSR : NonAdaptiveRSR L) (hBatch : InBPPNPBatch L) : TwoSidedAdvice L := _root_.NPOracle.LocalCert.rsr_batch_two_sided_advice hRSR hBatch

theorem lcRelativizedBppSatTrans {L K : List Bool → Prop}
    (hL : InBPPNP L) (hK : InBPPOracle L K) : InBPPNP K := _root_.NPOracle.LocalCert.relativized_bpp_sat_trans hL hK

theorem lcZppNpOfPhEqSigmaTwoBpp
    (hSig : InPH = InSigmaTwo) (hBPP : InPH = InBPPNP) :
    InPH = InZPPNP ∧ InZPPNP = PrefixSearch.RestartSAT := _root_.NPOracle.LocalCert.zpp_np_of_ph_eq_sigma_two_bpp hSig hBPP

theorem lcCollapseOfLowAndBpp {L : List Bool → Prop}
    (hLow : LowForSigmaTwo L)
    (hPH : ∀ K : List Bool → Prop, InPH K → InBPPOracle L K)
    (hBPP : InBPPNP L) : Corollary2Collapse := _root_.NPOracle.LocalCert.collapse_of_low_and_bpp hLow hPH hBPP

theorem lcLocalCertCorollary2 {L : List Bool → Prop}
    (hak : ArvindKoblerNPMVLowness)
    (hRSR : NonAdaptiveRSR L) (hchk : UniformCheckable L)
    (hPH : ∀ K : List Bool → Prop, InPH K → InBPPOracle L K)
    (hBatch : InBPPNPBatch L) : Corollary2Collapse := _root_.NPOracle.LocalCert.localCert_corollary2 hak hRSR hchk hPH hBatch

theorem lcLocalCertCorollary2WithBp {L : List Bool → Prop}
    (hak : ArvindKoblerNPMVLowness)
    (hRSR : NonAdaptiveRSR L) (hchk : UniformCheckable L)
    (hPH : ∀ K : List Bool → Prop, InPH K → InBPPOracle L K)
    (hBP : ∀ K : List Bool → Prop, InPH K → RandomReduction K L)
    (hBatch : InBPPNPBatch L) : H2Collapse := _root_.NPOracle.LocalCert.localCert_corollary2_with_bp hak hRSR hchk hPH hBP hBatch

theorem lcLocalCertCorollary2Npsv {L : List Bool → Prop}
    (hchk : UniformCheckable L) (hnpsv : InNPSVPoly L)
    (hPH : ∀ K : List Bool → Prop, InPH K → InBPPOracle L K)
    (hBPP : InBPPNP L) : Corollary2Collapse := _root_.NPOracle.LocalCert.localCert_corollary2_npsv hchk hnpsv hPH hBPP

theorem lcLocalCertCorollary2NpsvWithBp {L : List Bool → Prop}
    (hchk : UniformCheckable L) (hnpsv : InNPSVPoly L)
    (hPH : ∀ K : List Bool → Prop, InPH K → InBPPOracle L K)
    (hBP : ∀ K : List Bool → Prop, InPH K → RandomReduction K L)
    (hBatch : InBPPNPBatch L) : H2Collapse := _root_.NPOracle.LocalCert.localCert_corollary2_npsv_with_bp hchk hnpsv hPH hBP hBatch

end

/-! ### AppA -/

section
open _root_.NPOracle.WeakList
variable {F : Type} [Field F] [DecidableEq F]

theorem wlGaussKernelSpec {m n : Nat} (hmn : m < n) (A : Fin m → Fin n → F) :
    (∃ c : Fin n, gaussKernel (RingOps.ofField F) A c ≠ 0) ∧
    ∀ i : Fin m, ∑ j : Fin n, A i j * gaussKernel (RingOps.ofField F) A j = 0 := _root_.NPOracle.WeakList.gaussKernel_spec hmn A

end

section
open _root_.NPOracle.WeakList

theorem wlWeightedMonomialListCardGe (D W : Nat) (hD : 0 < D) :
    W ^ 2 ≤ 2 * D * (weightedMonomialList D W).length := _root_.NPOracle.WeakList.weightedMonomialList_card_ge D W hD

end

section
open _root_.NPOracle.WeakList
open Polynomial
variable {F : Type} [Field F] [DecidableEq F]

theorem wlPolyModSpec {M : Nat} (a b : Fin M → F) (hb : vecToPoly b ≠ 0) :
    vecToPoly (polyMod (RingOps.ofField F) a b) = vecToPoly a % vecToPoly b ∧
    polyLen (RingOps.ofField F) (polyMod (RingOps.ofField F) a b) < polyLen (RingOps.ofField F) b := _root_.NPOracle.WeakList.polyMod_spec a b hb

theorem wlPolyGcdDvdIff {M : Nat} (a b d : Fin M → F) :
    ∀ g : F[X], (g ∣ vecToPoly (polyGcd (RingOps.ofField F) a b) ↔ g ∣ vecToPoly a ∧ g ∣ vecToPoly b) := _root_.NPOracle.WeakList.polyGcd_dvd_iff a b d

theorem wlPolyTraceSpec {M : Nat} (h : Nat) (f : Fin M → F) (r : F)
    (hM : 1 < M) (hf : vecToPoly f ≠ 0) :
    vecToPoly (polyTrace (RingOps.ofField F) h f r) % vecToPoly f =
      (∑ i ∈ Finset.range h, (C r * X) ^ (2 ^ i)) % vecToPoly f := _root_.NPOracle.WeakList.polyTrace_spec h f r hM hf

end

section
open _root_.NPOracle.WeakList
open Polynomial
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem wlTraceZeroCountEq [CharP F 2] {h : Nat} (hh : 0 < h) (hcard : Fintype.card F = 2 ^ h)
    {d : F} (hd : d ≠ 0) :
    2 * eventCount F (fun r => (∑ i ∈ Finset.range h, (r * d) ^ (2 ^ i)) = 0) = Fintype.card F := _root_.NPOracle.WeakList.trace_zero_count_eq hh hcard hd

theorem wlCzRootsSpec [CharP F 2] {h M t : Nat} (hh : 0 < h)
    (hcard : Fintype.card F = 2 ^ h) (rs : Fin t → F) (f : Fin M → F)
    (hf : vecToPoly f ≠ 0) :
    let S := (vecToPoly f).roots.toFinset
    let out := czRoots (RingOps.ofField F) h rs f
    (∀ i a, out i = some a → a ∈ S) ∧
    (∀ i j a, out i = some a → out j = some a → i = j) ∧
    (SeparatesAll h rs S → ∀ a ∈ S, ∃ i, out i = some a) := _root_.NPOracle.WeakList.czRoots_spec hh hcard rs f hf

end

section
open _root_.NPOracle.WeakList
open Polynomial
variable {F : Type} [Field F] [DecidableEq F]

theorem wlSudanVanishing {K L D W : Nat} {P : Bivar F K L}
    (hsupp : WeightedSupported D W P) {h : F[X]} (hh : h.natDegree ≤ D)
    {S : Finset F} (hcard : W < S.card)
    (hvan : ∀ t ∈ S, ((bivarToPoly P).map (evalRingHom t)).eval (h.eval t) = 0) :
    (bivarToPoly P).eval h = 0 := _root_.NPOracle.WeakList.sudan_vanishing hsupp hh hcard hvan

theorem wlSudanRootCardLe {K L : Nat} {P : Bivar F K L} (hP : bivarToPoly P ≠ 0)
    (S : Finset F[X]) (hS : ∀ h ∈ S, (bivarToPoly P).eval h = 0) :
    S.card ≤ L - 1 := _root_.NPOracle.WeakList.sudan_root_card_le hP S hS

theorem wlSudanMultiplicityStep {K L w W : Nat} {P : Bivar F K L}
    (hsupp : WeightedSupported w W P) (hw : 1 ≤ w) (hWK : W < K) (hL : 0 < L)
    (hP0 : vecToPoly (bivarConstT (RingOps.ofField F) P) ≠ 0) (b : F) :
    let Q := bivarShift (RingOps.ofField F) P b
    let Q' := bivarStripT (RingOps.ofField F) Q
    let m := (vecToPoly (bivarConstT (RingOps.ofField F) P)).rootMultiplicity b
    bivarToPoly Q ≠ 0 ∧
    bivarMinT (RingOps.ofField F) Q ≤ m ∧
    (vecToPoly (bivarConstT (RingOps.ofField F) Q')).natDegree ≤ m := _root_.NPOracle.WeakList.sudan_multiplicity_step hsupp hw hWK hL hP0 b

theorem wlFilterUniqueRootSpecSome {D cap : Nat}
    (cands : Fin cap → Option (Fin (D + 1) → F)) (t₀ z y : F)
    (h : filterUniqueRoot (RingOps.ofField F) cands t₀ z = some y) :
    ∃ (i : Fin cap) (p : Fin (D + 1) → F),
      cands i = some p ∧ (vecToPoly p).eval t₀ = z ∧ y = (vecToPoly p).eval 0 := _root_.NPOracle.WeakList.filterUniqueRoot_spec_some cands t₀ z y h

end

section
open _root_.NPOracle.WeakList
variable {F : Type} [Field F] [DecidableEq F]

theorem wlPinnedCurveFormula {s : Nat} (x a v : Fin s → F) {t₀ : F} (ht₀ : t₀ ≠ 0) (t : F) (i : Fin s) :
    pinnedCurve (RingOps.ofField F) x a v t₀ t i =
      (1 - t / t₀) * x i + (t / t₀) * a i + t * (t - t₀) * v i := _root_.NPOracle.WeakList.pinnedCurve_formula x a v ht₀ t i

theorem wlPinnedCurveEvalAtT₀ {s : Nat} (x a v : Fin s → F) {t₀ : F} (ht₀ : t₀ ≠ 0) :
    pinnedCurve (RingOps.ofField F) x a v t₀ t₀ = a := _root_.NPOracle.WeakList.pinnedCurve_eval_at_t₀ x a v ht₀

end

section
open _root_.NPOracle.WeakList

theorem wlPinnedCurveMarginal {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {s : Nat} (x a y : Fin s → F) {t : F} (ht : t ≠ 0) :
    eventCount ({z : F // z ≠ 0} × (Fin s → F))
        (fun p => pinnedCurve (RingOps.ofField F) x a p.2 p.1.1 t = y) =
      (if y = a then Fintype.card (Fin s → F) else 0) + (Fintype.card {z : F // z ≠ 0} - 1) := _root_.NPOracle.WeakList.pinnedCurve_marginal x a y ht

theorem wlPinnedCurveMarginalReal {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {s : Nat} (x a y : Fin s → F) {t : F} (ht : t ≠ 0) :
    let Q : ℝ := Fintype.card F
    (eventCount ({z : F // z ≠ 0} × (Fin s → F))
        (fun p => pinnedCurve (RingOps.ofField F) x a p.2 p.1.1 t = y) : ℝ) /
      Fintype.card ({z : F // z ≠ 0} × (Fin s → F)) =
      (if y = a then (1 : ℝ) else 0) / (Q - 1) + (Q - 2) / ((Q - 1) * Q ^ s) := _root_.NPOracle.WeakList.pinnedCurve_marginal_real x a y ht

theorem wlPinnedCurveWithZeroMarginalIndep {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {s : Nat} (x₁ x₂ a y : Fin s → F) {t : F} (ht : t ≠ 0) :
    eventCount (F × (Fin s → F))
        (fun p => pinnedCurveWithZero (RingOps.ofField F) x₁ a p.2 p.1 t = y) =
      eventCount (F × (Fin s → F))
        (fun p => pinnedCurveWithZero (RingOps.ofField F) x₂ a p.2 p.1 t = y) := _root_.NPOracle.WeakList.pinnedCurveWithZero_marginal_indep x₁ x₂ a y ht

theorem wlPairwiseBoolChebyshev {Ω : Type} [Fintype Ω] [Nonempty Ω] {J : Nat}
    (I : Fin J → Ω → Bool) (ρInv : Nat) (hρ : 1 ≤ ρInv)
    (hmean : ∀ j : Fin J, Fintype.card Ω ≤ ρInv * eventCount Ω (fun ω => I j ω = true))
    (hpair : ∀ i j : Fin J, i ≠ j →
      eventCount Ω (fun ω => I i ω = true ∧ I j ω = true) * Fintype.card Ω =
        eventCount Ω (fun ω => I i ω = true) * eventCount Ω (fun ω => I j ω = true)) :
    eventCount Ω (fun ω => 2 * ρInv * (Finset.univ.filter fun j : Fin J => I j ω = true).card < J) * J ≤
      4 * ρInv ^ 2 * Fintype.card Ω := _root_.NPOracle.WeakList.pairwise_bool_chebyshev I ρInv hρ hmean hpair

theorem wlQuadCurveHitBound {F R : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype R] [Nonempty R] {s B J : Nat}
    (f : (Fin s → F) → F) (A : (Fin s → F) → R → Fin B → Option F)
    (ρInv : Nat) (hρ : 1 ≤ ρInv)
    (hhit : Fintype.card ((Fin s → F) × R) ≤
      ρInv * eventCount ((Fin s → F) × R) (fun p => ListHits (A p.1 p.2) (f p.1)))
    (x : Fin s → F) (pts : Fin J → F)
    (hinj : Function.Injective pts) (hnz : ∀ j, pts j ≠ 0) :
    let Ω := ((Fin s → F) × (Fin s → F)) × (Fin J → R)
    eventCount Ω (fun ω =>
      2 * ρInv * eventCount (Fin J) (fun j : Fin J =>
        ListHits (A (quadCurve (RingOps.ofField F) x ω.1.1 ω.1.2 (pts j)) (ω.2 j))
          (f (quadCurve (RingOps.ofField F) x ω.1.1 ω.1.2 (pts j)))) < J) * J ≤
      4 * ρInv ^ 2 * Fintype.card Ω := _root_.NPOracle.WeakList.quadCurve_hit_bound f A ρInv hρ hhit x pts hinj hnz

theorem wlFilterUniqueRootCollisionBound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {D cap : Nat} (cands : Fin cap → Option (Fin (D + 1) → F)) {q : F[X]} (hq : q.natDegree ≤ D) :
    eventCount {z : F // z ≠ 0} (fun t₀ => ∃ (i : Fin cap) (p : Fin (D + 1) → F),
      cands i = some p ∧ vecToPoly p ≠ q ∧ (vecToPoly p).eval t₀.1 = q.eval t₀.1) ≤ cap * D := _root_.NPOracle.WeakList.filterUniqueRoot_collision_bound cands hq

end

section
open _root_.NPOracle.WeakList
open RandomCutSampling

theorem wlCurveDecodeErrorBound {F R : Type} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] [Fintype R] [Nonempty R] {s B J D W t h : Nat}
    (hD : 0 < D) (hh : 0 < h) (hcard : Fintype.card F = 2 ^ h)
    (hm : J * B < (weightedMonomialList D W).length)
    (ρInv : Nat) (hρ : 1 ≤ ρInv) (hW : 2 * ρInv * (W + 1) ≤ J)
    (Z : MvPolynomial (Fin s) F) (hZ : 2 * Z.totalDegree ≤ D)
    (A : (Fin s → F) → R → Fin B → Option F)
    (hhit : Fintype.card ((Fin s → F) × R) ≤
      ρInv * eventCount ((Fin s → F) × R) (fun p => ListHits (A p.1 p.2) (MvPolynomial.eval p.1 Z)))
    (pts : Fin J → F) (hinj : Function.Injective pts) (hnz : ∀ j, pts j ≠ 0)
    (x : Fin s → F) :
    let Ω := (((Fin s → F) × (Fin s → F)) × (Fin J → R)) × (Fin t → F)
    prob (X := Ω) (fun ω =>
      ∀ i : Fin (W / D),
        curveDecodeValues (RingOps.ofField F) h pts
          (fun j => A (quadCurve (RingOps.ofField F) x ω.1.1.1 ω.1.1.2 (pts j)) (ω.1.2 j))
          ω.2 i ≠ some (MvPolynomial.eval x Z)) ≤
      4 * (ρInv : ℝ) ^ 2 / J + (((D + 1) * (W / D) ^ 2 : Nat) : ℝ) / 2 ^ t := _root_.NPOracle.WeakList.curveDecode_error_bound hD hh hcard hm ρInv hρ hW Z hZ A hhit pts hinj hnz x

theorem wlLocalDecoderErrorBound {F R : Type} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] [Fintype R] [Nonempty R] {s B J D W t h : Nat}
    (hD : 0 < D) (hh : 0 < h) (hcard : Fintype.card F = 2 ^ h)
    (hm : J * B < (weightedMonomialList D W).length)
    (ρInv : Nat) (hρ : 1 ≤ ρInv) (hW : 2 * ρInv * (W + 1) ≤ J)
    (Z : MvPolynomial (Fin s) F) (hZ : 2 * Z.totalDegree ≤ D)
    (A : (Fin s → F) → R → Fin B → Option F)
    (hhit : Fintype.card ((Fin s → F) × R) ≤
      ρInv * eventCount ((Fin s → F) × R) (fun p => ListHits (A p.1 p.2) (MvPolynomial.eval p.1 Z)))
    (pts : Fin J → F) (hinj : Function.Injective pts) (hnz : ∀ j, pts j ≠ 0)
    (x : Fin s → F) :
    let Q : ℝ := Fintype.card F
    let Coin := (F × (Fin s → F)) × ((Fin J → R) × (Fin t → F))
    prob (X := (Fin s → F) × Coin) (fun p =>
      localDecoder (RingOps.ofField F) (D := D) (W := W) h pts
        (fun j => A (pinnedCurveWithZero (RingOps.ofField F) x p.1 p.2.1.2 p.2.1.1 (pts j)) (p.2.2.1 j))
        p.2.2.2 p.2.1.1 (MvPolynomial.eval p.1 Z) ≠ some (MvPolynomial.eval x Z)) ≤
      4 * (ρInv : ℝ) ^ 2 / J + (W : ℝ) / (Q - 1) +
        (((D + 1) * (W / D) ^ 2 : Nat) : ℝ) / 2 ^ t + 1 / Q := _root_.NPOracle.WeakList.localDecoder_error_bound hD hh hcard hm ρInv hρ hW Z hZ A hhit pts hinj hnz x

theorem wlSharedCheckpointErrorBound {F R : Type} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] [Fintype R] [Nonempty R] {s B J D W t h H' : Nat}
    (hD : 0 < D) (hh : 0 < h) (hcard : Fintype.card F = 2 ^ h)
    (hm : J * B < (weightedMonomialList D W).length)
    (ρInv : Nat) (hρ : 1 ≤ ρInv) (hW : 2 * ρInv * (W + 1) ≤ J)
    (Z : MvPolynomial (Fin s) F) (hZ : 2 * Z.totalDegree ≤ D)
    (A : (Fin s → F) → R → Fin B → Option F)
    (hhit : Fintype.card ((Fin s → F) × R) ≤
      ρInv * eventCount ((Fin s → F) × R) (fun p => ListHits (A p.1 p.2) (MvPolynomial.eval p.1 Z)))
    (pts : Fin J → F) (hinj : Function.Injective pts) (hnz : ∀ j, pts j ≠ 0)
    (ys : Fin H' → Fin s → F) :
    let Q : ℝ := Fintype.card F
    let BaseCoin := (((Fin s → F) × (Fin s → F)) × (Fin J → R)) × (Fin t → F)
    let TargetCoin := (F × (Fin s → F)) × ((Fin J → R) × (Fin t → F))
    let Ω := (Fin s → F) × BaseCoin × (Fin H' → TargetCoin)
    prob (X := Ω) (fun ω =>
      ¬ ((∃ i : Fin (W / D),
            curveDecodeValues (RingOps.ofField F) h pts
              (fun j => A (quadCurve (RingOps.ofField F) ω.1 ω.2.1.1.1.1 ω.2.1.1.1.2 (pts j)) (ω.2.1.1.2 j))
              ω.2.1.2 i = some (MvPolynomial.eval ω.1 Z)) ∧
         ∀ m : Fin H',
            localDecoder (RingOps.ofField F) (D := D) (W := W) h pts
              (fun j => A (pinnedCurveWithZero (RingOps.ofField F) (ys m) ω.1 (ω.2.2 m).1.2 (ω.2.2 m).1.1 (pts j))
                ((ω.2.2 m).2.1 j))
              (ω.2.2 m).2.2 (ω.2.2 m).1.1 (MvPolynomial.eval ω.1 Z) = some (MvPolynomial.eval (ys m) Z))) ≤
      4 * (H' + 1 : ℝ) * (ρInv : ℝ) ^ 2 / J +
        (H' : ℝ) * (W : ℝ) / (Q - 1) +
        (H' + 1 : ℝ) * (((D + 1) * (W / D) ^ 2 : Nat) : ℝ) / 2 ^ t +
        (H' : ℝ) / Q := _root_.NPOracle.WeakList.sharedCheckpoint_error_bound hD hh hcard hm ρInv hρ hW Z hZ A hhit pts hinj hnz ys

theorem wlSudanParamsValid {B D ρInv J : Nat} (hD : 0 < D) (hρ : 1 ≤ ρInv)
    (hJ : sudanJ B D ρInv ≤ J) :
    let W := sudanW J ρInv
    J * B < (weightedMonomialList D W).length ∧
    2 * ρInv * (W + 1) ≤ J := _root_.NPOracle.WeakList.sudan_params_valid hD hρ hJ

theorem wlSudanL1ErrorLt {B D ρInv J Q t : Nat} (_hD : 0 < D) (hρ : 1 ≤ ρInv)
    (hJ : sudanJ B D ρInv ≤ J) (hQ : 100000 * J ≤ Q - 1)
    (ht : czRounds ((D + 1) * (sudanW J ρInv / D) ^ 2) ≤ t) :
    let W := sudanW J ρInv
    4 * (ρInv : ℝ) ^ 2 / J + (W : ℝ) / ((Q : ℝ) - 1) +
      (((D + 1) * (W / D) ^ 2 : Nat) : ℝ) / 2 ^ t + 1 / (Q : ℝ) < 1 / 100 := _root_.NPOracle.WeakList.sudan_l1_error_lt _hD hρ hJ hQ ht

theorem wlSudanL3ErrorLt {B D ρInv J Q t H' : Nat} (_hD : 0 < D) (hρ : 1 ≤ ρInv)
    (hJ : sudanJ B D ρInv * (H' + 1) ≤ J) (hQ : 100000 * J * (H' + 1) ≤ Q - 1)
    (ht : czRounds ((H' + 1) * (D + 1) * (sudanW J ρInv / D) ^ 2) ≤ t) :
    let W := sudanW J ρInv
    4 * (H' + 1 : ℝ) * (ρInv : ℝ) ^ 2 / J + (H' : ℝ) * (W : ℝ) / ((Q : ℝ) - 1) +
      (H' + 1 : ℝ) * (((D + 1) * (W / D) ^ 2 : Nat) : ℝ) / 2 ^ t + (H' : ℝ) / (Q : ℝ) < 1 / 20 := _root_.NPOracle.WeakList.sudan_l3_error_lt _hD hρ hJ hQ ht

theorem wlRejectionSamplingError {d r b t : Nat} (e : Transcript b ≃ Fin d ⊕ Fin r)
    (size : d + r = 2 ^ b) (half : 2 * r ≤ 2 ^ b) (fallback : Fin d) (bad : Fin d → Prop) :
    prob (fun x => bad (sample e fallback t x)) ≤ prob bad + (1 / 2 : ℝ) ^ t := _root_.NPOracle.WeakList.rejection_sampling_error e size half fallback bad

end

section
open _root_.NPOracle.WeakList
open BinaryIrreducible BinaryResidue BinaryResidue.Uniform BitEmit
open AdaptiveSATBlocks SATQueryCertificate ThresholdEncoding TodaExistential.Timed

theorem wlQuotientFastInv {h : Nat} (hh : 0 < h) (modulus a : Coefficients h)
    [hirr : Fact (Irreducible (monicCandidate h modulus))] :
    quotientValue modulus (fastInv modulus a) = (quotientValue modulus a)⁻¹ := _root_.NPOracle.WeakList.quotient_fastInv hh modulus a

theorem wlHomOfBinary {h : Nat} (hh : 0 < h) (modulus : Coefficients h)
    [hirr : Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)] :
    RingOps.Hom (RingOps.ofBinary h modulus) (RingOps.ofField (Residue modulus))
      (quotientValue modulus) := _root_.NPOracle.WeakList.hom_ofBinary hh modulus

theorem wlBinAbscissasInjNonzero {h J : Nat} (hJ : J + 1 ≤ 2 ^ h) (modulus : Coefficients h) :
    Function.Injective (fun j : Fin J => quotientValue modulus (binAbscissas h J j)) ∧
    ∀ j : Fin J, quotientValue modulus (binAbscissas h J j) ≠ 0 := _root_.NPOracle.WeakList.binAbscissas_inj_nonzero hJ modulus

end

section
open _root_.NPOracle.WeakList
open Polynomial BinaryIrreducible BinaryResidue BinaryResidue.Uniform BitEmit SATQueryCertificate RawSATBatch AdaptiveSATBlocks ThresholdEncoding TodaExistential.Timed FiniteConcentration BatchAdvice H2Lowness H2Closure

theorem wlCheckpointFixing {X A : Type} [Fintype X] [Fintype A] [Nonempty A]
    (inputBits : Nat) (hX : Fintype.card X ≤ 2 ^ inputBits)
    (g : X → A → ℝ) (h0 : ∀ x a, 0 ≤ g x a) (h1 : ∀ x a, g x a ≤ 1)
    (hmean : ∀ x, (99 / 100 : ℝ) ≤ uniformMean (g x)) :
    let T := checkpointCount inputBits
    ∃ a : Fin T → A, ∀ x : X, (9 / 10 : ℝ) * T ≤ ∑ i : Fin T, g x (a i) := _root_.NPOracle.WeakList.checkpoint_fixing inputBits hX g h0 h1 hmean

theorem wlMajorityOptAmplify {Ω β : Type} [Fintype Ω] (eq : β → β → Bool)
    (heq : ∀ u v, eq u v = true ↔ u = v) (p : Ω → Option β) (v : β)
    (herr : 3 * eventCount Ω (fun ω => p ω ≠ some v) ≤ Fintype.card Ω) (H : Nat) :
    let M := majorityReps H
    100 * (H + 1) * eventCount (Fin M → Ω) (fun tapes => majorityOpt eq (fun i => p (tapes i)) ≠ some v) ≤
      Fintype.card (Fin M → Ω) := _root_.NPOracle.WeakList.majorityOpt_amplify eq heq p v herr H

theorem wlFeigenbaumFortnowTwoSidedAdvice {L : List Bool → Prop} (S : AdvisedSingleBatch L) :
    TwoSidedAdvice L := _root_.NPOracle.WeakList.feigenbaum_fortnow_two_sided_advice S

end

section
open _root_.NPOracle.WeakList
open Polynomial BinaryIrreducible BinaryResidue BinaryResidue.Uniform BitEmit SATQueryCertificate RawSATBatch AdaptiveSATBlocks ThresholdEncoding TodaExistential.Timed FiniteConcentration BatchAdvice BitOracleTime BitOracleReplay BitQuerySubstitution PrefixSearch H2Lowness H2Closure RandomCutSampling

theorem wlL1TwoSidedAdvice {L : List Bool → Prop} (I : WeakListInterface L) :
    TwoSidedAdvice L := _root_.NPOracle.WeakList.l1_two_sided_advice I

theorem wlRandomizedWithInSigmaTwoOracle {O K : List Bool → Prop}
    (h : RandomizedWith O K) : InSigmaTwoOracle O K := _root_.NPOracle.WeakList.randomized_with_in_sigma_two_oracle h

theorem wlL1CollapsePh {L : List Bool → Prop} (hak : ArvindKoblerNPMVLowness)
    (I : WeakListInterface L) (hchk : UniformCheckable L)
    (hcov : ∀ K, InPH K → InSigmaTwoOracle L K) :
    InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo := _root_.NPOracle.WeakList.l1_collapse_ph hak I hchk hcov

theorem wlL1CollapsePhBpp {L : List Bool → Prop} (hak : ArvindKoblerNPMVLowness)
    (I : WeakListInterface L) (hchk : UniformCheckable L)
    (hcov : ∀ K, InPH K → RandomizedWith L K) :
    InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo := _root_.NPOracle.WeakList.l1_collapse_ph_bpp hak I hchk hcov

theorem wlL1CollapsePhParity (hak : ArvindKoblerNPMVLowness)
    (I : WeakListInterface BitOracleCount.parityLanguage) :
    InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo := _root_.NPOracle.WeakList.l1_collapse_ph_parity hak I

theorem wlL1CollapseZpp {L : List Bool → Prop} (hak : ArvindKoblerNPMVLowness)
    (I : WeakListInterface L) (hchk : UniformCheckable L)
    (hcov : ∀ K, InPH K → InSigmaTwoOracle L K)
    (hbpp : ∀ K, InPH K → InBPPNP K) :
    InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo ∧ InPiTwo = InZPPNP ∧ InZPPNP = InBPPNP := _root_.NPOracle.WeakList.l1_collapse_zpp hak I hchk hcov hbpp

theorem wlL1CollapsePp {L : List Bool → Prop} (hak : ArvindKoblerNPMVLowness)
    (I : WeakListInterface L) (hchk : UniformCheckable L)
    (hcov : ∀ K, InPH K → InSigmaTwoOracle L K)
    (hsharp : ∀ K, InPSharpP K → InSigmaTwoOracle L K) :
    InPSharpP = InPH ∧ InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo := _root_.NPOracle.WeakList.l1_collapse_pp hak I hchk hcov hsharp

end

section
open _root_.NPOracle.WeakList
open Polynomial BinaryIrreducible BinaryResidue BinaryResidue.Uniform BitEmit SATQueryCertificate RawSATBatch AdaptiveSATBlocks ThresholdEncoding TodaExistential.Timed BatchAdvice BitOracleTime H2Lowness H2Closure

theorem wlL2TrajectoryUniqueness {dim fieldBits : Polynomial Nat}
    {modulus : ∀ n, Coefficients (fieldBits.eval n)}
    (M : BatchedSATProtocol dim fieldBits modulus) (O : List Bool → Bool) {n : Nat}
    (u : Fin (dim.eval n) → Coefficients (fieldBits.eval n))
    (r : Transcript (M.coins.eval n)) (m : Coefficients (fieldBits.eval n))
    (claim : ∀ i : Fin (M.rounds.eval n), Transcript (M.width n i.val))
    (hcert : M.IsCertified O u r m claim) :
    LexLe (M.claimCounts claim) (M.canonicalCounts O u r m) ∧
      (M.claimCounts claim = M.canonicalCounts O u r m →
        claim = M.canonicalAnswers O u r m ∧ M.replayOutput u r m claim = M.canonicalOutput O u r m) := _root_.NPOracle.WeakList.l2_trajectory_uniqueness M O u r m claim hcert

theorem wlCertExistsInNp {dim fieldBits : Polynomial Nat}
    {modulus : ∀ n, Coefficients (fieldBits.eval n)}
    (M : BatchedSATProtocol dim fieldBits modulus) : InNP (CertExistsLang M) := _root_.NPOracle.WeakList.cert_exists_in_np M

theorem wlCertBitInNp {dim fieldBits : Polynomial Nat}
    {modulus : ∀ n, Coefficients (fieldBits.eval n)}
    (M : BatchedSATProtocol dim fieldBits modulus) : InNP (CertBitLang M) := _root_.NPOracle.WeakList.cert_bit_in_np M

theorem wlL2TwoSidedAdvice {L : List Bool → Prop} (base : WeakListBase L)
    (M : BatchedSATProtocol base.dim base.fieldBits base.modulus) (P : TrajectoryPredictor M)
    (rhoInv : Polynomial Nat) (hrhoPos : ∀ n, base.cut ≤ n → 1 ≤ rhoInv.eval n)
    (hhit : ∀ n, base.cut ≤ n →
      Fintype.card ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n)) ≤
        rhoInv.eval n * jointPredictCount base.poly M P n)
    (hfield : ∀ n, base.cut ≤ n →
      WeakListFieldLargeAt (base.deg.eval n) (base.fieldBits.eval n) (P.listSize.eval n) (rhoInv.eval n)) :
    TwoSidedAdvice L := _root_.NPOracle.WeakList.l2_two_sided_advice base M P rhoInv hrhoPos hhit hfield

theorem wlL2CollapsePh {L : List Bool → Prop} (hak : ArvindKoblerNPMVLowness)
    (base : WeakListBase L) (hchk : UniformCheckable L)
    (hcov : ∀ K, InPH K → InSigmaTwoOracle L K)
    (M : BatchedSATProtocol base.dim base.fieldBits base.modulus) (P : TrajectoryPredictor M)
    (rhoInv : Polynomial Nat) (hrhoPos : ∀ n, base.cut ≤ n → 1 ≤ rhoInv.eval n)
    (hhit : ∀ n, base.cut ≤ n →
      Fintype.card ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n)) ≤
        rhoInv.eval n * jointPredictCount base.poly M P n)
    (hfield : ∀ n, base.cut ≤ n →
      WeakListFieldLargeAt (base.deg.eval n) (base.fieldBits.eval n) (P.listSize.eval n) (rhoInv.eval n)) :
    InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo := _root_.NPOracle.WeakList.l2_collapse_ph hak base hchk hcov M P rhoInv hrhoPos hhit hfield

theorem wlL2CollapseZpp {L : List Bool → Prop} (hak : ArvindKoblerNPMVLowness)
    (base : WeakListBase L) (hchk : UniformCheckable L)
    (hcov : ∀ K, InPH K → InSigmaTwoOracle L K)
    (hbpp : ∀ K, InPH K → InBPPNP K)
    (M : BatchedSATProtocol base.dim base.fieldBits base.modulus) (P : TrajectoryPredictor M)
    (rhoInv : Polynomial Nat) (hrhoPos : ∀ n, base.cut ≤ n → 1 ≤ rhoInv.eval n)
    (hhit : ∀ n, base.cut ≤ n →
      Fintype.card ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n)) ≤
        rhoInv.eval n * jointPredictCount base.poly M P n)
    (hfield : ∀ n, base.cut ≤ n →
      WeakListFieldLargeAt (base.deg.eval n) (base.fieldBits.eval n) (P.listSize.eval n) (rhoInv.eval n)) :
    InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo ∧ InPiTwo = InZPPNP ∧ InZPPNP = InBPPNP := _root_.NPOracle.WeakList.l2_collapse_zpp hak base hchk hcov hbpp M P rhoInv hrhoPos hhit hfield

theorem wlL2CollapsePp {L : List Bool → Prop} (hak : ArvindKoblerNPMVLowness)
    (base : WeakListBase L) (hchk : UniformCheckable L)
    (hcov : ∀ K, InPH K → InSigmaTwoOracle L K)
    (hsharp : ∀ K, InPSharpP K → InSigmaTwoOracle L K)
    (M : BatchedSATProtocol base.dim base.fieldBits base.modulus) (P : TrajectoryPredictor M)
    (rhoInv : Polynomial Nat) (hrhoPos : ∀ n, base.cut ≤ n → 1 ≤ rhoInv.eval n)
    (hhit : ∀ n, base.cut ≤ n →
      Fintype.card ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n)) ≤
        rhoInv.eval n * jointPredictCount base.poly M P n)
    (hfield : ∀ n, base.cut ≤ n →
      WeakListFieldLargeAt (base.deg.eval n) (base.fieldBits.eval n) (P.listSize.eval n) (rhoInv.eval n)) :
    InPSharpP = InPH ∧ InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo := _root_.NPOracle.WeakList.l2_collapse_pp hak base hchk hcov hsharp M P rhoInv hrhoPos hhit hfield

theorem wlL2FrequentUnpredictable {L : List Bool → Prop} (hak : ArvindKoblerNPMVLowness)
    (hno : InPH ≠ InSigmaTwo) (base : WeakListBase L) (hchk : UniformCheckable L)
    (hcov : ∀ K, InPH K → InSigmaTwoOracle L K)
    (M : BatchedSATProtocol base.dim base.fieldBits base.modulus) (P : TrajectoryPredictor M)
    (c : Nat)
    (hfield : ∃ cutF, ∀ n, cutF ≤ n →
      WeakListFieldLargeAt (base.deg.eval n) (base.fieldBits.eval n) (P.listSize.eval n) ((n + 1) ^ c)) :
    ∀ cut0 : Nat, ∃ n : Nat, cut0 ≤ n ∧
      (n + 1) ^ c * jointPredictCount base.poly M P n <
        Fintype.card ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n)) := _root_.NPOracle.WeakList.l2_frequent_unpredictable hak hno base hchk hcov M P c hfield

theorem wlL2MinEntropySuperlog {L : List Bool → Prop} (hak : ArvindKoblerNPMVLowness)
    (hno : InPH ≠ InSigmaTwo) (base : WeakListBase L) (hchk : UniformCheckable L)
    (hcov : ∀ K, InPH K → InSigmaTwoOracle L K)
    (M : BatchedSATProtocol base.dim base.fieldBits base.modulus) (c : Nat)
    (hfield : ∃ cutF, ∀ n, cutF ≤ n →
      WeakListFieldLargeAt (base.deg.eval n) (base.fieldBits.eval n) 1 ((n + 1) ^ c)) :
    ∀ cut0 : Nat, ∃ n : Nat, cut0 ≤ n ∧
      ∀ v : Fin (M.rounds.eval n) → Nat,
        (n + 1) ^ c * eventCount ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n))
          (fun p => quotientValue (base.modulus n) (M.canonicalOutput answerBit p.1 p.2 (base.modulus n)) =
            MvPolynomial.eval (fun i => quotientValue (base.modulus n) (p.1 i)) (base.poly n) ∧
            M.canonicalCounts answerBit p.1 p.2 (base.modulus n) = v) <
          Fintype.card ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n)) := _root_.NPOracle.WeakList.l2_min_entropy_superlog hak hno base hchk hcov M c hfield

theorem wlL2CondMinEntropySuperlog {L : List Bool → Prop} (hak : ArvindKoblerNPMVLowness)
    (hno : InPH ≠ InSigmaTwo) (base : WeakListBase L) (hchk : UniformCheckable L)
    (hcov : ∀ K, InPH K → InSigmaTwoOracle L K)
    (M : BatchedSATProtocol base.dim base.fieldBits base.modulus) (a c cutA : Nat)
    (hsucc : ∀ n, cutA ≤ n →
      Fintype.card ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n)) ≤
        (n + 1) ^ a * eventCount ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n))
          (fun p => quotientValue (base.modulus n) (M.canonicalOutput answerBit p.1 p.2 (base.modulus n)) =
            MvPolynomial.eval (fun i => quotientValue (base.modulus n) (p.1 i)) (base.poly n)))
    (hfield : ∃ cutF, ∀ n, cutF ≤ n →
      WeakListFieldLargeAt (base.deg.eval n) (base.fieldBits.eval n) 1 ((n + 1) ^ (a + c))) :
    ∀ cut0 : Nat, ∃ n : Nat, cut0 ≤ n ∧
      ∀ v : Fin (M.rounds.eval n) → Nat,
        (n + 1) ^ c * eventCount ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n))
          (fun p => quotientValue (base.modulus n) (M.canonicalOutput answerBit p.1 p.2 (base.modulus n)) =
            MvPolynomial.eval (fun i => quotientValue (base.modulus n) (p.1 i)) (base.poly n) ∧
            M.canonicalCounts answerBit p.1 p.2 (base.modulus n) = v) <
          eventCount ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n))
            (fun p => quotientValue (base.modulus n) (M.canonicalOutput answerBit p.1 p.2 (base.modulus n)) =
              MvPolynomial.eval (fun i => quotientValue (base.modulus n) (p.1 i)) (base.poly n)) := _root_.NPOracle.WeakList.l2_cond_min_entropy_superlog hak hno base hchk hcov M a c cutA hsucc hfield

end

section
open _root_.NPOracle.WeakList
open Polynomial BinaryIrreducible BinaryResidue BinaryResidue.Uniform BitEmit SATQueryCertificate RawSATBatch AdaptiveSATBlocks ThresholdEncoding TodaExistential.Timed BatchAdvice BitOracleTime BitQuerySubstitution RawParityWitnessVerifierTM LocalArithmetization BinarySumCheckField BitOracleCount RandomCutSampling H2Lowness H2Closure

theorem wlL3BranchSoundness (w : List Bool)
    (replyAt : Fin (UniformCheck.slots w.length) → List Bool → Bool)
    (b : Bool) (hwrong : b ≠ wordCircuitParity w) :
    4 * eventCount (Transcript (UniformCheck.coins w.length))
      (fun tape => UniformCheck.post w tape b (fun slot => replyAt slot (UniformCheck.query w tape slot)) = true) ≤
      Fintype.card (Transcript (UniformCheck.coins w.length)) := _root_.NPOracle.WeakList.l3_branch_soundness w replyAt b hwrong

theorem wlL3ParallelSoundness (w : List Bool) (K : Nat)
    (replyAt : Fin K → Fin (UniformCheck.slots w.length) → List Bool → Bool)
    (b : Bool) (hwrong : b ≠ wordCircuitParity w) :
    4 ^ K * eventCount (Fin K → Transcript (UniformCheck.coins w.length))
      (fun tapes => ∀ c : Fin K, UniformCheck.post w (tapes c) b
        (fun slot => replyAt c slot (UniformCheck.query w (tapes c) slot)) = true) ≤
      Fintype.card (Fin K → Transcript (UniformCheck.coins w.length)) := _root_.NPOracle.WeakList.l3_parallel_soundness w K replyAt b hwrong

theorem wlL3CopiesBound (deg targets listSize rhoInv : Nat → Nat) (n N : Nat) :
    20 * (l3W deg targets listSize rhoInv n N / sudanD (deg N)) <
      4 ^ l3Copies deg targets listSize rhoInv n N := _root_.NPOracle.WeakList.l3_copies_bound deg targets listSize rhoInv n N

theorem wlL3ParityBatch (I : UniformWeakListInterface) : InBPPNPBatch parityLanguage := _root_.NPOracle.WeakList.l3_parity_batch I

theorem wlL3CollapseUnconditional (I : UniformWeakListInterface) :
    InPH = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP ∧ InBPPNP = InSigmaThree ∧
      InSigmaThree = InPiThree ∧ (∀ L, InPH L → InThetaThree L) := _root_.NPOracle.WeakList.l3_collapse_unconditional I

theorem wlL3Collapse (hak : ArvindKoblerNPMVLowness) (I : UniformWeakListInterface) :
    H2Collapse := _root_.NPOracle.WeakList.l3_collapse hak I

theorem wlExpFieldAdequate {fieldBits : Polynomial Nat} (hexp : SuperpolyField fieldBits)
    (deg targets listSize rhoInv : Polynomial Nat) :
    ∃ cutL3 : Nat, ∀ n N : Nat, cutL3 ≤ n → n + 15 ≤ N →
      l3FieldAdequateAt deg.eval fieldBits.eval targets.eval listSize.eval rhoInv.eval n N := _root_.NPOracle.WeakList.exp_field_adequate hexp deg targets listSize rhoInv

theorem wlL3CollapseExpField (hak : ArvindKoblerNPMVLowness)
    (base : WeakListBase parityLanguage)
    (alg : WeakListAlgorithm base.dim base.fieldBits base.modulus base.cut base.poly)
    (hbase0 : base.advLen = 0) (halg0 : alg.advLen = 0)
    (hmod : Writes (fun w : List Bool => w) (fun w => encField (base.modulus w.length)))
    (hexp : SuperpolyField base.fieldBits) : H2Collapse := _root_.NPOracle.WeakList.l3_collapse_exp_field hak base alg hbase0 halg0 hmod hexp

theorem wlL2L3UniformParityBatch (base : WeakListBase parityLanguage)
    (hbase0 : base.advLen = 0)
    (hmod : Writes (fun w : List Bool => w) (fun w => encField (base.modulus w.length)))
    (M : BatchedSATProtocol base.dim base.fieldBits base.modulus)
    (P : TrajectoryPredictor M) (hP0 : P.advLen = 0)
    (rhoInv : Polynomial Nat) (hrhoPos : ∀ n, base.cut ≤ n → 1 ≤ rhoInv.eval n)
    (hhit : ∀ n, base.cut ≤ n →
      Fintype.card ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n)) ≤
        rhoInv.eval n * jointPredictCount base.poly M P n)
    (cutL3 : Nat)
    (hfield : ∀ n N : Nat, cutL3 ≤ n → max n base.cut + 15 ≤ N →
      l3FieldAdequateAt base.deg.eval base.fieldBits.eval base.targets.eval
        P.listSize.eval rhoInv.eval n N) :
    InBPPNPBatch parityLanguage := _root_.NPOracle.WeakList.l2_l3_uniform_parity_batch base hbase0 hmod M P hP0 rhoInv hrhoPos hhit cutL3 hfield

theorem wlL2L3UniformParityCollapse (hak : ArvindKoblerNPMVLowness)
    (base : WeakListBase parityLanguage)
    (hbase0 : base.advLen = 0)
    (hmod : Writes (fun w : List Bool => w) (fun w => encField (base.modulus w.length)))
    (M : BatchedSATProtocol base.dim base.fieldBits base.modulus)
    (P : TrajectoryPredictor M) (hP0 : P.advLen = 0)
    (rhoInv : Polynomial Nat) (hrhoPos : ∀ n, base.cut ≤ n → 1 ≤ rhoInv.eval n)
    (hhit : ∀ n, base.cut ≤ n →
      Fintype.card ((Fin (base.dim.eval n) → Coefficients (base.fieldBits.eval n)) × Transcript (M.coins.eval n)) ≤
        rhoInv.eval n * jointPredictCount base.poly M P n)
    (cutL3 : Nat)
    (hfield : ∀ n N : Nat, cutL3 ≤ n → max n base.cut + 15 ≤ N →
      l3FieldAdequateAt base.deg.eval base.fieldBits.eval base.targets.eval
        P.listSize.eval rhoInv.eval n N) :
    H2Collapse := _root_.NPOracle.WeakList.l2_l3_uniform_parity_collapse hak base hbase0 hmod M P hP0 rhoInv hrhoPos hhit cutL3 hfield

end

section
open _root_.NPOracle.WeakList

theorem wlNonnegDensityShift {Ω : Type} [Fintype Ω] (μ ν h : Ω → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (habs : ∀ x, μ x = 0 → ν x = 0)
    (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1) :
    (∑ x : Ω, ν x * h x) ^ 2 ≤
      (∑ x : Ω, μ x * (ν x / μ x) ^ 2) * (∑ x : Ω, μ x * h x) := _root_.NPOracle.WeakList.nonneg_density_shift μ ν h hμ habs hh0 hh1

theorem wlSignedDensityClipTransfer {Ω : Type} [Fintype Ω]
    (μ ν₀ ν₁ : Ω → ℝ) (B : Ω → Bool) (γ : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν₀ : ∀ x, 0 ≤ ν₀ x) (hν₁ : ∀ x, 0 ≤ ν₁ x)
    (habs : ∀ x, μ x = 0 → ν₀ x + ν₁ x = 0)
    (hγ : 0 < γ)
    (hadv : γ ≤ ∑ x : Ω, (ν₀ x - ν₁ x) * boolSign (B x))
    (hKpos : 0 < ∑ x : Ω, μ x * ((ν₀ x + ν₁ x) / μ x) ^ 2) :
    let K := ∑ x : Ω, μ x * ((ν₀ x + ν₁ x) / μ x) ^ 2
    let T := 2 * K / γ
    let g := fun x => clipUnit (((ν₀ x - ν₁ x) / μ x) / T)
    γ ^ 2 / (4 * K) ≤ ∑ x : Ω, μ x * (g x * boolSign (B x)) := _root_.NPOracle.WeakList.signed_density_clip_transfer μ ν₀ ν₁ B γ hμ hν₀ hν₁ habs hγ hadv hKpos

theorem wlRelativeErrorRatioBound (ν₀ ν₁ μ νh₀ νh₁ μh ξ : ℝ)
    (hν₀ : 0 ≤ ν₀) (hν₁ : 0 ≤ ν₁) (hμ : 0 < μ) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1)
    (e0 : (1 - ξ) * ν₀ ≤ νh₀ ∧ νh₀ ≤ (1 + ξ) * ν₀)
    (e1 : (1 - ξ) * ν₁ ≤ νh₁ ∧ νh₁ ≤ (1 + ξ) * ν₁)
    (em : (1 - ξ) * μ ≤ μh ∧ μh ≤ (1 + ξ) * μ) :
    |(νh₀ - νh₁) / μh - (ν₀ - ν₁) / μ| ≤ (2 * ξ / (1 - ξ)) * ((ν₀ + ν₁) / μ) := _root_.NPOracle.WeakList.relative_error_ratio_bound ν₀ ν₁ μ νh₀ νh₁ μh ξ hν₀ hν₁ hμ hξ0 hξ1 e0 e1 em

theorem wlSignedDensityApproxRounding {Ω : Type} [Fintype Ω]
    (μ ν₀ ν₁ fh : Ω → ℝ) (B : Ω → Bool) (good : Ω → Prop) [DecidablePred good]
    (γ ξ ζ : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x : Ω, μ x = 1)
    (hν₀ : ∀ x, 0 ≤ ν₀ x) (hν₁ : ∀ x, 0 ≤ ν₁ x)
    (hν1 : ∑ x : Ω, (ν₀ x + ν₁ x) = 1)
    (habs : ∀ x, μ x = 0 → ν₀ x + ν₁ x = 0)
    (hγ : 0 < γ)
    (hadv : γ ≤ ∑ x : Ω, (ν₀ x - ν₁ x) * boolSign (B x))
    (hKpos : 0 < ∑ x : Ω, μ x * ((ν₀ x + ν₁ x) / μ x) ^ 2)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1 / 4) (hξγ : ξ ≤ γ / 100)
    (hgood : ∀ x, good x → |fh x - (ν₀ x - ν₁ x) / μ x| ≤ (2 * ξ / (1 - ξ)) * ((ν₀ x + ν₁ x) / μ x))
    (hζ0 : 0 ≤ ζ)
    (hbad : (∑ x : Ω, if good x then 0 else μ x) ≤ ζ)
    (hζ : ζ ≤ γ ^ 2 / (200 * ∑ x : Ω, μ x * ((ν₀ x + ν₁ x) / μ x) ^ 2)) :
    let K := ∑ x : Ω, μ x * ((ν₀ x + ν₁ x) / μ x) ^ 2
    let T := 2 * K / γ
    let gh := fun x => clipUnit (fh x / T)
    γ ^ 2 / (16 * K) ≤ ∑ x : Ω, μ x * (gh x * boolSign (B x)) := _root_.NPOracle.WeakList.signed_density_approx_rounding μ ν₀ ν₁ fh B good γ ξ ζ hμ hμ1 hν₀ hν₁ hν1 habs hγ hadv hKpos hξ0 hξ1 hξγ hgood hζ0 hbad hζ

theorem wlGoldreichLevinPairwiseIndep {ℓ k : Nat} {S T : Finset (Fin ℓ)}
    (hS : S.Nonempty) (hT : T.Nonempty) (hne : S ≠ T) (y₁ y₂ : Fin k → Bool) :
    eventCount (Fin ℓ → Fin k → Bool) (fun v => subsetXor v S = y₁ ∧ subsetXor v T = y₂) *
      (Fintype.card (Fin k → Bool)) ^ 2 = Fintype.card (Fin ℓ → Fin k → Bool) := _root_.NPOracle.WeakList.goldreich_levin_pairwise_indep hS hT hne y₁ y₂

theorem wlGoldreichLevinBitError {ℓ k : Nat} {R : Type} [Fintype R] [Nonempty R]
    (P : (Fin k → Bool) → R → Bool) (z : Fin k → Bool) (τ : ℝ)
    (hτ : 0 < τ) (hcorr : τ * Fintype.card ((Fin k → Bool) × R) ≤
      ∑ p : (Fin k → Bool) × R, boolSign (xor (P p.1 p.2) (boolInner p.1 z)))
    (i : Fin k) :
    let M : Nat := 2 ^ ℓ - 1
    let Ω := (Fin ℓ → Fin k → Bool) × (Finset (Fin ℓ) → R)
    (eventCount Ω (fun ω =>
      glPredictBit (fun S j => P (flipBit (subsetXor ω.1 S) j) (ω.2 S))
        (fun j => boolInner (ω.1 j) z) i ≠ z i) : ℝ) * (τ ^ 2 * M) ≤
      Fintype.card Ω := _root_.NPOracle.WeakList.goldreich_levin_bit_error P z τ hτ hcorr i

theorem wlGoldreichLevinListHit {ℓ k : Nat} {R : Type} [Fintype R] [Nonempty R]
    (P : (Fin k → Bool) → R → Bool) (z : Fin k → Bool) (τ : ℝ)
    (hτ : 0 < τ) (hcorr : τ * Fintype.card ((Fin k → Bool) × R) ≤
      ∑ p : (Fin k → Bool) × R, boolSign (xor (P p.1 p.2) (boolInner p.1 z)))
    (hM : 8 * (k : ℝ) ≤ τ ^ 2 * ((2 ^ ℓ - 1 : Nat) : ℝ)) :
    let Ω := (Fin ℓ → Fin k → Bool) × (Finset (Fin ℓ) → R)
    8 * eventCount Ω (fun ω =>
      ∀ b : Fin ℓ → Bool,
        glCandidateList (fun S j => P (flipBit (subsetXor ω.1 S) j) (ω.2 S)) b ≠ z) ≤
      Fintype.card Ω := _root_.NPOracle.WeakList.goldreich_levin_list_hit P z τ hτ hcorr hM

theorem wlCorrelationAveraging {C : Type} [Fintype C] (p f : C → ℝ) (η : ℝ)
    (hp : ∀ c, 0 ≤ p c) (hp1 : ∑ c : C, p c = 1) (hf1 : ∀ c, f c ≤ 1) (hη : 0 ≤ η)
    (havg : 2 * η ≤ ∑ c : C, p c * f c) :
    η ≤ ∑ c : C, if η ≤ f c then p c else 0 := _root_.NPOracle.WeakList.correlation_averaging p f η hp hp1 hf1 hη havg

end

end NPOracle
