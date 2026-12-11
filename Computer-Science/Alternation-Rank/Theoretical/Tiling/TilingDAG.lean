import Theoretical.Tiling.TilingGrid
import Theoretical.Machines.Core.ClockedLayout
import Theoretical.Machines.Core.Blocks
import Paper.CompleteNegative
import Paper.FlipCountModel
import Theoretical.Witness.FinalOutput

namespace NPOracle

open ClockedLayout

namespace GridTiling

variable {w d : Nat}
variable (layout : Layout w d) (T : Instance w d)

theorem query_count (w d : Nat) : queryCount w d = 10 * w + 6 + d + 4 * d ^ 2 := by
  simp only [queryCount, Feature, Check, Matching, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_unit, Fintype.card_bool, Fintype.card_fin, pow_two]
  omega

private theorem clock_value (c : Cell w) (p : Bool) :
    binaryValue (clockBits c p) = 2 * index c + bitValue p := by
  rw [clockBits, binaryValue_snoc, addressBits, binaryValue_encode, Nat.mod_eq_of_lt (index_bound c)]

private theorem real_features (s : Selection w d) (i : Feature w) :
    features (realRecordIn layout T s) (layout.feature i) = featureBits T s.cell i := by simp [realRecordIn]

private theorem real_checks (s : Selection w d) (i : Check d) :
    replies (realRecordIn layout T s) (layout.check i) = checkBits T s i := by simp [realRecordIn]

private theorem real_clock (s : Selection w d) :
    clock (realRecordIn layout T s) = clockBits s.cell false := by simp [realRecordIn]

private theorem address_injective : Function.Injective (addressBits (w := w)) := by
  intro x y h
  have he := congrArg binaryValue h
  simp only [addressBits, binaryValue_encode, Nat.mod_eq_of_lt (index_bound x),
    Nat.mod_eq_of_lt (index_bound y)] at he
  exact index_injective he

private theorem address_guard_eq {x y : Selection w d} (a : Fin d)
    (h : ∀ j, clockGuard (.inl a) j → clock (realRecordIn layout T x) j = clock (realRecordIn layout T y) j) :
    x.cell = y.cell := by
  apply address_injective
  funext j
  have he := h j.castSucc j.isLt
  rw [real_clock, real_clock, clockBits, clockBits, Fin.snoc_castSucc, Fin.snoc_castSucc] at he
  exact he

private theorem key_eq_of_guard {x y : Selection w d} (m : Matching) (a b : Fin d)
    (h : ∀ j, featureGuard (.inr (m, a, b)) j → featureBits T x.cell j = featureBits T y.cell j) :
    matchingKey T m x.cell = matchingKey T m y.cell := by
  apply Prod.ext (h (.inr (m, .inl ())) rfl)
  apply address_injective
  funext j
  exact h (.inr (m, .inr j)) rfl

private theorem check_values_on_edge {x y : Selection w d} {m : Matching}
    (edge : matchingEdge T m x.cell y.cell) (a b : Fin d) :
    checkBits T x (.inr (m, a, b)) = (if permitted T m.1 a b then false else x.tile == a) ∧
    checkBits T y (.inr (m, a, b)) = (if permitted T m.1 a b then false else !(y.tile == b)) := by
  have hsrc := (incident_spec T m x.cell (x.cell, y.cell)).mpr ⟨edge, Or.inl rfl⟩
  have htgt := (incident_spec T m y.cell (x.cell, y.cell)).mpr ⟨edge, Or.inr rfl⟩
  have hne : y.cell ≠ x.cell := fun he =>
    Nat.ne_of_lt (oriented_order edge.2.2.1) (congrArg index he.symm)
  exact ⟨by simp [checkBits, hsrc], by simp [checkBits, htgt, hne]⟩

private theorem same_selection {x y : Selection w d} (hcell : x.cell = y.cell) (htile : x.tile = y.tile) :
    x = y := by
  cases x
  cases y
  simp_all

private theorem real_compatible_iff (x y : Selection w d) :
    Compatible (graphIn layout) (realRecordIn layout T x) (realRecordIn layout T y) ↔
      index x.cell ≤ index y.cell ∧ (x.cell = y.cell → x.tile = y.tile) ∧
      ∀ v, oriented v x.cell y.cell → matchingEdge T (v, axisCoordinate v x.cell % 2 == 1) x.cell y.cell →
        permitted T v x.tile y.tile = true := by
  let feature (i : Fin (Fintype.card (Check d))) (j : Fin (Fintype.card (Feature w))) :=
    featureGuard (layout.check.symm i) (layout.feature.symm j)
  let extra (i : Fin (Fintype.card (Check d))) (j : Fin (w + w + 1)) :=
    clockGuard (layout.check.symm i) j
  have hgraph : graphIn layout = ClockedLayout.graphWithClockGuards feature extra := rfl
  have hfeat (i : Check d) (j : Feature w) : feature (layout.check i) (layout.feature j) ↔ featureGuard i j := by
    simp [feature]
  have hclock (i : Check d) (j : Fin (w + w + 1)) : extra (layout.check i) j ↔ clockGuard i j := by
    simp [extra]
  rw [hgraph, compatible_iff_clock_guards]
  constructor
  · rintro ⟨hc, _, replies⟩
    have hle : index x.cell ≤ index y.cell := by
      rw [real_clock, real_clock, clock_value, clock_value] at hc
      omega
    refine ⟨hle, ?_, ?_⟩
    · intro hcell
      have hkeep := replies (layout.check (.inl x.tile)) (by
        intro j hj
        obtain ⟨j, rfl⟩ := layout.feature.surjective j
        simp [real_features, hcell]) (by rw [real_clock, real_clock, hcell]; exact fun _ _ => rfl)
      rw [real_checks, real_checks] at hkeep
      have ht := hkeep (by simp [checkBits])
      have hyx : y.tile = x.tile := by simpa [checkBits] using ht
      exact hyx.symm
    · intro v _ hed
      let m : Matching := (v, axisCoordinate v x.cell % 2 == 1)
      have hk : matchingKey T m x.cell = matchingKey T m y.cell :=
        (matching_keys_iff (oriented_order hed.2.2.1)).mpr hed
      have hkeep := replies (layout.check (.inr (m, x.tile, y.tile))) (by
        intro j hj
        obtain ⟨j, rfl⟩ := layout.feature.surjective j
        have hj' := (hfeat _ _).mp hj
        rw [real_features, real_features]
        rcases j with _ | ⟨m', j⟩
        · rfl
        · change m = m' at hj'
          subst m'
          cases j <;> rw [featureBits, featureBits, hk]) (fun j hj => ((hclock _ _).mp hj).elim)
      rw [real_checks, real_checks] at hkeep
      have hbits := check_values_on_edge T (m := m) hed x.tile y.tile
      rw [hbits.1, hbits.2] at hkeep
      cases he : permitted T v x.tile y.tile
      · change permitted T m.1 x.tile y.tile = false at he
        simp [he] at hkeep
      · rfl
  · rintro ⟨hc, heq, hallowed⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [real_clock, real_clock, clock_value, clock_value]
      omega
    · intro he
      have hec := congrArg binaryValue he
      rw [real_clock, real_clock, clock_value, clock_value] at hec
      have hcell : x.cell = y.cell := index_injective (by omega)
      intro i
      obtain ⟨i, rfl⟩ := layout.feature.surjective i
      intro hyes
      simpa only [real_features, hcell] using hyes
    · intro i hfeatEq hclockEq hyes
      obtain ⟨i, rfl⟩ := layout.check.surjective i
      rw [real_checks] at hyes ⊢
      cases i with
      | inl a =>
        have he := address_guard_eq layout T a (fun j h => hclockEq j ((hclock _ _).mpr h))
        simpa only [checkBits, heq he] using hyes
      | inr i =>
        obtain ⟨m, a, b⟩ := i
        by_cases hcell : x.cell = y.cell
        · have ht := heq hcell
          have he : x = y := same_selection hcell ht
          exact he ▸ hyes
        · have hv : index x.cell < index y.cell :=
            Nat.lt_of_le_of_ne hc (fun h => hcell (index_injective h))
          have hkey := key_eq_of_guard T m a b (fun j h => by
            simpa only [real_features] using hfeatEq (layout.feature j) ((hfeat _ _).mpr h))
          have hE := (matching_keys_iff hv).mp hkey
          have hm : (m.1, axisCoordinate m.1 x.cell % 2 == 1) = m := Prod.ext rfl hE.2.2.2
          have hsa : permitted T m.1 x.tile y.tile = true :=
            hallowed m.1 hE.2.2.1 (hm.symm ▸ hE)
          have hbits := check_values_on_edge T hE a b
          rw [hbits.1] at hyes
          rw [hbits.2]
          by_cases hp : permitted T m.1 a b = true
          · simp [hp] at hyes
          · have hxa : x.tile = a := by simpa [hp] using hyes
            have hyb : y.tile ≠ b := fun hy => hp (hxa ▸ hy ▸ hsa)
            simp [hp, hyb]

/-- Two strictly ordered legal records are compatible exactly when their
selected tiles satisfy every horizontal or vertical constraint between them. -/
theorem real_record_compatibility_in {x y : Selection w d} (hx : legal T x) (hy : legal T y)
    (hxy : index x.cell < index y.cell) :
    Compatible (graphIn layout) (realRecordIn layout T x) (realRecordIn layout T y) ↔ related T x y := by
  rw [real_compatible_iff]
  constructor
  · rintro ⟨_, _, hv⟩
    exact ⟨hxy, fun v h => hv v h ⟨hx.1, hy.1, h, rfl⟩⟩
  · intro h
    exact ⟨Nat.le_of_lt hxy, fun he => (Nat.ne_of_lt hxy (congrArg index he)).elim,
      fun v hv _ => h.2 v hv⟩

private theorem accepting_iff (v : RecordBits w d) :
    outputIn layout T v = true ↔ AcceptingIn layout T v :=
  ⟨@of_decide_eq_true _ (Classical.propDecidable _), @decide_eq_true _ (Classical.propDecidable _)⟩

private theorem real_phase (s : Selection w d) :
    clock (realRecordIn layout T s) (Fin.last (w + w)) = false := by
  rw [real_clock, clockBits, Fin.snoc_last]

private theorem separator_phase (c : Cell w) :
    clock (separator d c) (Fin.last (w + w)) = true := by
  rw [separator, clock_assemble, clockBits, Fin.snoc_last]

private theorem output_separator (c : Cell w) : outputIn layout T (separator d c) = false := by
  cases h : outputIn layout T (separator d c)
  · rfl
  · obtain ⟨s, _, he⟩ := (accepting_iff layout T _).mp h
    have hp := congrArg (fun x => clock x (Fin.last (w + w))) he
    rw [separator_phase, real_phase] at hp
    cases hp

private theorem output_bottom : outputIn layout T (zeroTranscript (queryCount w d)) = false := by
  cases h : outputIn layout T (zeroTranscript (queryCount w d))
  · rfl
  · obtain ⟨s, _, he⟩ := (accepting_iff layout T _).mp h
    have hf := congrArg (fun x => features x (layout.feature (Sum.inl () : Feature w))) he
    rw [real_features] at hf
    cases hf

private theorem output_top : outputIn layout T (run (topSystem (queryCount w d))) = false := by
  cases h : outputIn layout T (run (topSystem (queryCount w d)))
  · rfl
  · obtain ⟨s, _, he⟩ := (accepting_iff layout T _).mp h
    have hp := congrArg (fun x => clock x (Fin.last (w + w))) he
    rw [real_phase] at hp
    have ht : clock (run (topSystem (queryCount w d)) : RecordBits w d) (Fin.last (w + w)) = true :=
      (run_spec (topSystem _) _).mpr trivial
    rw [ht] at hp
    cases hp

private noncomputable def pairRecord (s : Selection w d) (phase : Bool) : RecordBits w d :=
  if phase then separator d s.cell else realRecordIn layout T s

private theorem pair_clock_value (s : Selection w d) (p : Bool) :
    binaryValue (clock (pairRecord layout T s p)) = 2 * index s.cell + bitValue p := by
  cases p <;> simp [pairRecord, real_clock, separator, clock_value]

private theorem paired_compatibility (x y : Selection w d) (p q : Bool)
    (hclock : binaryValue (clock (pairRecord layout T x p)) < binaryValue (clock (pairRecord layout T y q)))
    (hreal : p = false → q = false → Compatible (graphIn layout) (realRecordIn layout T x) (realRecordIn layout T y)) :
    Compatible (graphIn layout) (pairRecord layout T x p) (pairRecord layout T y q) := by
  cases p <;> cases q
  · exact hreal rfl rfl
  · unfold graphIn
    apply (compatible_iff_clock_guards _ _ _ _).mpr
    refine ⟨Nat.le_of_lt hclock, fun he => (Nat.ne_of_lt hclock (congrArg binaryValue he)).elim, ?_⟩
    intro i hf _ _
    have hflag := hf (layout.feature (Sum.inl () : Feature w)) (by
      simp [featureGuard])
    simp [pairRecord, separator, real_features, featureBits] at hflag
  · unfold graphIn
    apply (compatible_iff_clock_guards _ _ _ _).mpr
    refine ⟨Nat.le_of_lt hclock, fun he => (Nat.ne_of_lt hclock (congrArg binaryValue he)).elim, ?_⟩
    intro i _ _ hx
    simp [pairRecord, separator] at hx
  · unfold graphIn
    apply (compatible_iff_clock_guards _ _ _ _).mpr
    refine ⟨Nat.le_of_lt hclock, fun he => (Nat.ne_of_lt hclock (congrArg binaryValue he)).elim, ?_⟩
    intro i _ _ hx
    simp [pairRecord, separator] at hx

private theorem binary_lt_of_clock_lt {layout : Layout w d} {x y : RecordBits w d}
    (ho : Compatible (graphIn layout) x y) (h : binaryValue (clock x) < binaryValue (clock y)) :
    binaryValue x < binaryValue y :=
  compatible_binary_lt ho (fun he => Nat.ne_of_lt h (congrArg (binaryValue ∘ clock) he))

private theorem partial_of_positive_records {k : Nat} (v : Fin k → RecordBits w d)
    (yes : ∀ i, outputIn layout T (v i) = true) (compatible : ∀ i j, i < j →
      Compatible (graphIn layout) (v i) (v j) ∧ v i ≠ v j) : PartialCount T k := by
  have opening (i : Fin k) : AcceptingIn layout T (v i) := (accepting_iff layout T _).mp (yes i)
  let recs i := Classical.choose (opening i)
  have hrs (i : Fin k) : legal T (recs i) ∧ v i = realRecordIn layout T (recs i) :=
    Classical.choose_spec (opening i)
  refine ⟨recs, fun i => (hrs i).1, ?_⟩
  intro i j hij
  obtain ⟨hco, hne⟩ := compatible i j hij
  rw [(hrs i).2, (hrs j).2] at hco
  obtain ⟨hle, hsame, _⟩ := (real_compatible_iff layout T _ _).mp hco
  have hlt : index (recs i).cell < index (recs j).cell := by
    apply Nat.lt_of_le_of_ne hle
    intro he
    have hc := index_injective he
    have hr := same_selection hc (hsame hc)
    exact hne ((hrs i).2.trans ((congrArg (realRecordIn layout T) hr).trans (hrs j).2.symm))
  exact (real_record_compatibility_in layout T (hrs i).1 (hrs j).1 hlt).mp hco

theorem tiling_blocks_iff_in (k : Nat) :
    IndependentBlocks (graphIn layout) (outputIn layout T) (topSystem (queryCount w d)) k ↔ PartialCount T k := by
  constructor
  · rintro ⟨b, hb, horder⟩
    apply partial_of_positive_records layout T (fun i => b i false)
    · intro i
      have hn := (hb i).2.2.1
      rw [output_bottom] at hn
      cases h : outputIn layout T (b i false)
      · exact (hn h).elim
      · rfl
    · intro i j hij
      have ho := horder i j hij
      have ht := ((hb i).1).trans ho.1
      exact ⟨ho.2 false false, fun h => Nat.ne_of_lt ht (congrArg binaryValue h)⟩
  · rintro ⟨v, hv, hord⟩
    refine ⟨fun i => pairRecord layout T (v i), ?_, ?_⟩
    · intro i
      have hlt : binaryValue (clock (pairRecord layout T (v i) false)) <
          binaryValue (clock (pairRecord layout T (v i) true)) := by
        rw [pair_clock_value, pair_clock_value]
        simp [bitValue]
      have hco := paired_compatibility layout T _ _ false true hlt (by intro _ h; cases h)
      have htrue : outputIn layout T (pairRecord layout T (v i) false) = true :=
        (accepting_iff layout T _).mpr ⟨v i, hv i, rfl⟩
      have hfalse : outputIn layout T (pairRecord layout T (v i) true) = false := output_separator layout T (v i).cell
      exact ⟨binary_lt_of_clock_lt hco hlt, hco, by rw [htrue, output_bottom]; decide,
        hfalse.trans (output_bottom layout T).symm, fun _ _ _ _ => trivial⟩
    · intro i j hij
      have hrel := hord i j hij
      have hclk (p q : Bool) : binaryValue (clock (pairRecord layout T (v i) p)) <
          binaryValue (clock (pairRecord layout T (v j) q)) := by
        rw [pair_clock_value, pair_clock_value]
        have hl := hrel.1
        cases p <;> cases q <;> simp [bitValue] <;> omega
      have hco (p q : Bool) := paired_compatibility layout T _ _ p q (hclk p q)
        (fun _ _ => (real_record_compatibility_in layout T (hv i) (hv j) hrel.1).mpr hrel)
      exact ⟨binary_lt_of_clock_lt (hco true false) (hclk true false), hco⟩

/-- T1. The finite tiling gadget has exactly two output flips per cell in an
optimal partial tiling, with the original four matching classes. -/
theorem tiling_rank_exact_in {k : Nat} (h : MaxPartialCount T k) :
    IsRank (graphIn layout) (outputIn layout T) (topSystem (queryCount w d)) (2 * k) := by
  have htop : Respects (graphIn layout) (topSystem (queryCount w d)) := fun _ _ _ _ _ => trivial
  obtain ⟨a, ha⟩ := rank_exists _ _ _ htop
  obtain ⟨b, hb, hvalue⟩ := block_number_exact htop ha
  have he : b = k := Nat.le_antisymm (h.2 _ ((tiling_blocks_iff_in layout T _).mp hb.1))
    (hb.2 _ ((tiling_blocks_iff_in layout T _).mpr h.1))
  have htotal : a = 2 * k := by simpa [output_bottom layout T, output_top layout T, he] using hvalue
  exact htotal ▸ ha

/-- T3's designated last-bit realization of the same finite tiling value. -/
theorem tiling_last_output_rank_in {k : Nat} (h : MaxPartialCount T k) :
    IsRank (FinalOutput.graph (graphIn layout)) FinalOutput.out (FinalOutput.actual (outputIn layout T)) (2 * k) := by
  have hr : Respects (FinalOutput.graph (graphIn layout)) (FinalOutput.actual (outputIn layout T)) :=
    FinalOutput.actual_respects
  obtain ⟨a, ha⟩ := rank_exists _ _ _ hr
  obtain ⟨b, hb, hvalue⟩ := block_number_exact hr ha
  have upper : b ≤ k := by
    obtain ⟨blocks, hblocks, horder⟩ := hb.1
    obtain ⟨hy, hp⟩ := FinalOutput.opening_prefixes hblocks horder
    exact h.2 _ (partial_of_positive_records layout T _ hy hp)
  have lower : k ≤ b := hb.2 _ (FinalOutput.append_blocks (output_bottom layout T) ((tiling_blocks_iff_in layout T _).mpr h.1))
  have hb' := Nat.le_antisymm upper lower
  have hone : run (topSystem (queryCount w d)) = FinalOutput.ones (queryCount w d) :=
    funext fun i => (run_spec _ i).mpr trivial
  have hlast : FinalOutput.out (run (FinalOutput.actual (outputIn layout T))) = false := by
    rw [FinalOutput.appended_output, ← hone, output_top]
  rw [hlast] at hvalue
  have htotal : a = 2 * k := by
    simpa [FinalOutput.out, zeroTranscript, hb'] using hvalue
  exact htotal ▸ ha

private theorem threshold_iff_all_sites {n k : Nat} {G : SignedDAG n} {g : Transcript n → Bool}
    {F : System n} (hm : MaxPartialCount T k) (hr : IsRank G g F (2 * k)) :
    RankAtLeast G g F (2 * (T.side * T.side)) ↔ FullTiling T := by
  rw [full_iff_maximal_size]
  have hm' := partial_count_bound hm.1
  constructor
  · intro h
    have hle := hr.2 _ h
    have he : k = T.side * T.side := by omega
    exact he ▸ hm.1
  · intro h
    have hle := hm.2 _ h
    have he : k = T.side * T.side := by omega
    exact he ▸ hr.1

/-- The two semantic threshold reductions use exactly the original bound
`2 * side²`. The statements are independent of a machine cost model. -/
theorem full_tiling_thresholds_in :
    (RankAtLeast (graphIn layout) (outputIn layout T) (topSystem (queryCount w d)) (2 * (T.side * T.side)) ↔
      FullTiling T) ∧
    (RankAtLeast (FinalOutput.graph (graphIn layout)) FinalOutput.out (FinalOutput.actual (outputIn layout T))
      (2 * (T.side * T.side)) ↔ FullTiling T) := by
  obtain ⟨k, hk⟩ := max_partial_exists T
  exact ⟨threshold_iff_all_sites T hk (tiling_rank_exact_in layout T hk),
    threshold_iff_all_sites T hk (tiling_last_output_rank_in layout T hk)⟩

theorem real_record_compatibility {x y : Selection w d} (hx : legal T x) (hy : legal T y)
    (hxy : index x.cell < index y.cell) :
    Compatible (graph w d) (realRecord T x) (realRecord T y) ↔ related T x y :=
  real_record_compatibility_in (abstractLayout w d) T hx hy hxy

theorem tiling_blocks_iff (k : Nat) :
    IndependentBlocks (graph w d) (output T) (topSystem (queryCount w d)) k ↔ PartialCount T k :=
  tiling_blocks_iff_in (abstractLayout w d) T k

theorem tiling_rank_exact {k : Nat} (h : MaxPartialCount T k) :
    IsRank (graph w d) (output T) (topSystem (queryCount w d)) (2 * k) :=
  tiling_rank_exact_in (abstractLayout w d) T h

theorem tiling_last_output_rank {k : Nat} (h : MaxPartialCount T k) :
    IsRank (FinalOutput.graph (graph w d)) FinalOutput.out (FinalOutput.actual (output T)) (2 * k) :=
  tiling_last_output_rank_in (abstractLayout w d) T h

theorem full_tiling_thresholds :
    (RankAtLeast (graph w d) (output T) (topSystem (queryCount w d)) (2 * (T.side * T.side)) ↔
      FullTiling T) ∧
    (RankAtLeast (FinalOutput.graph (graph w d)) FinalOutput.out (FinalOutput.actual (output T))
      (2 * (T.side * T.side)) ↔ FullTiling T) :=
  full_tiling_thresholds_in (abstractLayout w d) T

end GridTiling

end NPOracle
