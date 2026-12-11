import Theoretical.Quantum.BitBatchGram
import Theoretical.Quantum.GramRealization
import Theoretical.Quantum.OrderedBitPhase
import Theoretical.Quantum.OrderedGramSDPModel

open scoped BigOperators

namespace NPOracle.QuantumQuery

private abbrev Pairs (a : Nat) := Fin ((a + 1) / 2)

/-- The last even address is a constant false threshold when the last pair
has only one proper threshold. -/
private def pairedCut {a : Nat} (j : Pairs a) (choice : Bool) : ThresholdPhase a :=
  (⟨2 * j.val + 1 + (if choice then 1 else 0), by
      have := j.isLt
      split <;> omega⟩, true)

private def cutList {a : Nat} (choice : Pairs a → Bool) : List (ThresholdPhase a) :=
  List.ofFn fun j => pairedCut j (choice j)

private theorem pair_difference {a : Nat} (j : Pairs a) (b : Bool) (i : Fin (a + 1)) :
    Bool.xor (thresholdPhase (pairedCut j (!b)) i) (thresholdPhase (pairedCut j b) i) =
      decide (i.val = 2 * j.val + 1) := by
  have hd : Bool.xor (decide (2 * j.val + 1 ≤ i.val)) (decide (2 * j.val + 1 + 1 ≤ i.val)) =
      decide (i.val = 2 * j.val + 1) := by
    by_cases h₀ : 2 * j.val + 1 ≤ i.val
    · by_cases h₁ : 2 * j.val + 1 + 1 ≤ i.val
      · rw [decide_eq_true h₀, decide_eq_true h₁, decide_eq_false (by omega)]
        rfl
      · rw [decide_eq_true h₀, decide_eq_false h₁, decide_eq_true (by omega)]
        rfl
    · rw [decide_eq_false h₀, decide_eq_false (by omega), decide_eq_false (by omega)]
      rfl
  cases b
  · exact (Bool.xor_comm _ _).trans hd
  · exact hd

private def registerXor {n : Nat} (f : Fin n → Bool) : Bool :=
  (List.ofFn f).foldr Bool.xor false

private theorem xor_cons {n : Nat} (f : Fin (n + 1) → Bool) :
    registerXor f = Bool.xor (f 0) (registerXor (Fin.tail f)) := by
  rw [registerXor, List.ofFn_succ]
  rfl

private theorem xor_cut_list {a : Nat} (b : Pairs a → Bool) (i : Fin (a + 1)) :
    batchPhaseWord (cutList b) i = registerXor (fun j => thresholdPhase (pairedCut j (b j)) i) := by
  simp only [cutList, batchPhaseWord, registerXor, ← List.foldr_map (f := fun cut => thresholdPhase cut i)
    (g := Bool.xor), List.map_ofFn]
  rfl

private theorem xor_single_change {n : Nat} (f g : Fin n → Bool) (t : Fin n) (v : Bool)
    (h : ∀ j, g j = Bool.xor (f j) (if j = t then v else false)) :
    registerXor g = Bool.xor (registerXor f) v := by
  induction n with
  | zero => exact Fin.elim0 t
  | succ n ih =>
    rw [xor_cons, xor_cons]
    refine Fin.cases ?_ (fun u => ?_) t h
    · intro hh
      have he : Fin.tail g = Fin.tail f := funext fun j => by
        simpa [Fin.tail] using hh j.succ
      have hh₀ : g 0 = Bool.xor (f 0) v := by simpa using hh 0
      rw [he, hh₀, Bool.xor_assoc, Bool.xor_comm v, ← Bool.xor_assoc]
    · intro hh
      have he (j : Fin n) : Fin.tail g j =
          Bool.xor (Fin.tail f j) (if j = u then v else false) := by
        simpa [Fin.tail] using hh j.succ
      have hne : (0 : Fin (n + 1)) ≠ u.succ := by
        intro heq
        have hv : 0 = u.val + 1 := congrArg Fin.val heq
        omega
      have hh₀ : g 0 = f 0 := by simpa only [ite_eq_right hne, Bool.xor_false] using hh 0
      rw [ih (Fin.tail f) (Fin.tail g) u he, hh₀, Bool.xor_assoc]

private def toggle {n : Nat} (j : Fin n) (b : Fin n → Bool) : Fin n → Bool :=
  Function.update b j (! b j)

private theorem toggle_involutive {n : Nat} (j : Fin n) : Function.Involutive (toggle j) := by
  intro b
  funext u
  by_cases h : u = j <;> simp [toggle, Function.update_apply, h]

private theorem phase_toggle {a : Nat} (t : Pairs a) (b : Pairs a → Bool) (i : Fin (a + 1)) :
    batchPhaseWord (cutList (toggle t b)) i =
      Bool.xor (batchPhaseWord (cutList b) i) (decide (i.val = 2 * t.val + 1)) := by
  rw [xor_cut_list, xor_cut_list]
  apply xor_single_change _ _ t
  intro j
  by_cases h : j = t
  · subst j
    simp only [toggle, Function.update_self, ite_true]
    rw [← pair_difference t (b t) i]
    cases thresholdPhase (pairedCut t (!b t)) i <;>
      cases thresholdPhase (pairedCut t (b t)) i <;> rfl
  · simp [toggle, h]

private theorem differing_pair {a : Nat} (i j : Fin (a + 1)) (h : parityLabel i ≠ parityLabel j) :
    ∃ t : Pairs a, (decide (i.val = 2 * t.val + 1) : Bool) ≠ decide (j.val = 2 * t.val + 1) := by
  have fromOdd (i j : Fin (a + 1)) (hi : i.val % 2 = 1) (hj : j.val % 2 ≠ 1) :
      ∃ t : Pairs a, (decide (i.val = 2 * t.val + 1) : Bool) ≠ decide (j.val = 2 * t.val + 1) := by
    refine ⟨⟨i.val / 2, by have := i.isLt; omega⟩, ?_⟩
    have hfirst : i.val = 2 * (i.val / 2) + 1 := by omega
    have hsecond : j.val ≠ 2 * (i.val / 2) + 1 := by omega
    change (decide (i.val = 2 * (i.val / 2) + 1) : Bool) ≠ decide (j.val = 2 * (i.val / 2) + 1)
    rw [decide_eq_true hfirst, decide_eq_false hsecond]
    decide
  unfold parityLabel at h
  by_cases hi : i.val % 2 = 1 <;> by_cases hj : j.val % 2 = 1
  · simp [hi, hj] at h
  · exact fromOdd i j hi hj
  · obtain ⟨t, ht⟩ := fromOdd j i hj hi
    exact ⟨t, Ne.symm ht⟩
  · simp [hi, hj] at h

private noncomputable def equalAmplitudes (B : Type) [Fintype B] : EuclideanSpace ℂ B :=
  WithLp.toLp 2 fun _ => (Real.sqrt ((Fintype.card B : ℝ)⁻¹) : ℂ)

private theorem equal_amplitudes_unit (B : Type) [Fintype B] [Nonempty B] :
    ‖equalAmplitudes B‖ = 1 := by
  have hcard : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := B)).ne'
  have hs : ‖equalAmplitudes B‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ _ : B, ‖(Real.sqrt ((Fintype.card B : ℝ)⁻¹) : ℂ)‖ ^ 2) = _
    simp [Complex.norm_real, Real.norm_eq_abs, Real.sq_sqrt, hcard]
  nlinarith only [hs, norm_nonneg (equalAmplitudes B)]

private theorem paired_gram_zero {a : Nat} (i j : Fin (a + 1)) (h : parityLabel i ≠ parityLabel j) :
    inner ℂ (phaseState (fun b => batchPhaseWord (cutList b) i) (equalAmplitudes (Pairs a → Bool)))
      (phaseState (fun b => batchPhaseWord (cutList b) j) (equalAmplitudes (Pairs a → Bool))) = 0 := by
  obtain ⟨t, ht⟩ := differing_pair i j h
  let v (k : Fin (a + 1)) := phaseState (fun b => batchPhaseWord (cutList b) k)
    (equalAmplitudes (Pairs a → Bool))
  let E : Equiv.Perm (Pairs a → Bool) := (toggle_involutive t).toPerm (toggle t)
  let f (b : Pairs a → Bool) : ℂ := inner ℂ (v i b) (v j b)
  have hv (k : Fin (a + 1)) (b : Pairs a → Bool) :
      v k (E b) = if k.val = 2 * t.val + 1 then -(v k b) else v k b := by
    change (if batchPhaseWord (cutList (toggle t b)) k then -_ else _) = _
    rw [phase_toggle]
    change (if Bool.xor (batchPhaseWord (cutList b) k) (decide (k.val = 2 * t.val + 1)) then -_ else _) =
      if k.val = 2 * t.val + 1 then -(if batchPhaseWord (cutList b) k then -_ else _) else
        if batchPhaseWord (cutList b) k then -_ else _
    cases batchPhaseWord (cutList b) k <;> by_cases hk : k.val = 2 * t.val + 1 <;>
      simp [hk, equalAmplitudes]
  have hf (b : Pairs a → Bool) : f (E b) = - f b := by
    dsimp only [f]
    rw [hv, hv]
    by_cases hi : i.val = 2 * t.val + 1 <;> by_cases hj : j.val = 2 * t.val + 1
    · simp [hi, hj] at ht
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj] at ht
  have hs := Equiv.sum_comp E f
  simp only [hf, Finset.sum_neg_distrib] at hs
  have hzero : (2 : ℂ) * ∑ b, f b = 0 := by linear_combination -hs
  rw [PiLp.inner_apply]
  exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)

private theorem bit_gram_separates_parity (a m : Nat) (hm : (a + 1) / 2 ≤ m) :
    ∃ G : Fin (a + 1) → Fin (a + 1) → ℂ, PhaseGram.BitBatchGram m G ∧
      ∀ i j, parityLabel i ≠ parityLabel j → G i j = 0 := by
  let B := Pairs a → Bool
  let x := equalAmplitudes B
  let v (i : Fin (a + 1)) := phaseState (fun b => batchPhaseWord (cutList b) i) x
  refine ⟨fun i j => inner ℂ (v i) (v j), ?_, fun i j h => paired_gram_zero i j h⟩
  apply (PhaseGram.bit_batch_gram_iff_phase _).mpr
  exact ⟨B, inferInstance, cutList, x, fun _ => List.length_ofFn.le.trans hm,
    equal_amplitudes_unit B, fun _ _ => rfl⟩

private def labelState {B : Type} (c : Bool) (x : EuclideanSpace ℂ B) :
    EuclideanSpace ℂ (B × Bool) :=
  WithLp.toLp 2 fun z => if z.2 = c then x z.1 else 0

private theorem label_inner {B : Type} [Fintype B] (c d : Bool) (x y : EuclideanSpace ℂ B) :
    inner ℂ (labelState c x) (labelState d y) = if c = d then inner ℂ x y else 0 := by
  cases c <;> cases d <;> simp [PiLp.inner_apply, labelState, Fintype.sum_prod_type]

private theorem label_norm {B : Type} [Fintype B] (c : Bool) (x : EuclideanSpace ℂ B) :
    ‖labelState c x‖ = ‖x‖ := by
  have h := congrArg Complex.re (label_inner c c x x)
  rw [ite_eq_left rfl] at h
  change RCLike.re (inner ℂ (labelState c x) (labelState c x)) = RCLike.re (inner ℂ x x) at h
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private theorem label_probability {B : Type} [Fintype B] (c : Bool) (x : EuclideanSpace ℂ B) :
    eventProbability (fun z => z.2 = c) (labelState c x) = ‖x‖ ^ 2 := by
  classical
  cases c <;> simp [eventProbability, labelState, Fintype.sum_prod_type,
    EuclideanSpace.norm_sq_eq]

private def liftBatch {Q B : Type} {m : Nat} (batch : Batch Q B m) : Batch Q (B × Bool) m where
  Label := batch.Label
  Work := batch.Work × Bool
  layout := (Equiv.prodCongr batch.layout (Equiv.refl Bool)).trans
    { toFun := fun z => (z.1.1, z.1.2.1, z.1.2.2, z.2)
      invFun := fun z => ((z.1, z.2.1, z.2.2.1), z.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  key := batch.key

private theorem lift_bit_state {Q B : Type} {m : Nat} (batch : Batch Q B m) (answer : Q → Bool)
    (c : Bool) (x : EuclideanSpace ℂ B) :
    (liftBatch batch).bitState answer (labelState c x) = labelState c (batch.bitState answer x) := by
  apply PiLp.ext
  rintro ⟨b, d⟩
  rfl

private theorem bit_state_norm {Q B : Type} [Fintype B] {m : Nat} (batch : Batch Q B m)
    (answer : Q → Bool) (x : EuclideanSpace ℂ B) : ‖batch.bitState answer x‖ = ‖x‖ := by
  let _ : Fintype (BatchBasis batch.Label batch.Work m) := Fintype.ofEquiv B batch.layout
  simp only [Batch.bitState, basisRelabel_norm]

private theorem deutsch_bit_plan {a m : Nat} (hm : (a + 1) / 2 ≤ m) :
    ∃ (B : Type) (finite : Fintype B),
      letI := finite
      ∃ P : Plan (Fin (a + 2)) B (fun _ => m),
        (∃ gate : EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B, ∀ t x, gate x = P.post t x) ∧
        ∀ i, 1 ≤ eventProbability (fun b => P.output b = parityLabel i) (P.state 1 (thresholdAnswer i)) := by
  obtain ⟨G, ⟨B, finite, batch, initial, hunit, hG⟩, hzero⟩ := bit_gram_separates_parity a m hm
  let _ : Fintype B := finite
  let state (i : Fin (a + 1)) := batch.bitState (thresholdAnswer i) initial
  have hs (i j : Fin (a + 1)) :
      inner ℂ (labelState false (state i)) (labelState false (state j)) =
        inner ℂ (labelState (parityLabel i) (state i)) (labelState (parityLabel j) (state j)) := by
    rw [label_inner, label_inner, ite_eq_left rfl]
    by_cases h : parityLabel i = parityLabel j
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact (hG i j).trans (hzero i j h)
  obtain ⟨U, hU⟩ := exists_isometry_of_equal_gram (fun i => labelState false (state i))
    (fun i => labelState (parityLabel i) (state i)) (Matrix.ext hs)
  let plan : Plan (Fin (a + 2)) (B × Bool) (fun _ => m) :=
    { initial := labelState false initial
      initial_unit := (label_norm _ _).trans hunit
      batch := fun _ => liftBatch batch
      post := fun _ => U
      post_isometry := fun _ => U.isometry
      post_zero := fun _ => U.map_zero
      output := Prod.snd }
  refine ⟨B × Bool, inferInstance, plan, ⟨U, fun _ _ => rfl⟩, fun i => ?_⟩
  change 1 ≤ eventProbability (fun z => z.2 = parityLabel i)
    (U ((liftBatch batch).bitState (thresholdAnswer i) (labelState false initial)))
  rw [lift_bit_state]
  change 1 ≤ eventProbability (fun z => z.2 = parityLabel i) (U (labelState false (state i)))
  rw [hU, label_probability, bit_state_norm, hunit, one_pow]

/-- Parallel Deutsch pairs compute ordered parity with certainty. Extra
slots may be padded, and the empty batch covers zero proper thresholds. -/
theorem ordered_parity_bit_batch_upper {a m : Nat} (hm : (a + 1) / 2 ≤ m) :
    Achieves (thresholdAnswer (a := a)) parityLabel (fun _ => m) 1 1 := by
  obtain ⟨B, finite, P, _, hp⟩ := deutsch_bit_plan hm
  exact ⟨B, finite, P, hp⟩

/-- The Deutsch construction uses a complex-linear gate. It therefore attains
the exact bound in the same linear model used for the hidden-witness transfer. -/
theorem ordered_parity_linear_bit_batch_upper {a m : Nat} (hm : (a + 1) / 2 ≤ m) :
    OrderedGramSDP.LinearBitAchieves a (fun _ => m) 1 1 := by
  obtain ⟨B, finite, P, ⟨U, hU⟩, hp⟩ := deutsch_bit_plan (a := a) hm
  let _ : Fintype B := finite
  let empty : Batch (Fin (a + 2)) B 0 :=
    { Label := Unit
      Work := B
      layout := ⟨fun b => (Fin.elim0, Fin.elim0, b), fun b => b.2.2,
        fun _ => rfl, fun _ => Prod.ext (funext fun i => i.elim0) (Prod.ext (funext fun i => i.elim0) rfl)⟩
      key := fun _ => 0 }
  let Q : Plan (Fin (a + 2)) B (stoppedWidth (fun _ => m) 1) :=
    { initial := P.initial
      initial_unit := P.initial_unit
      batch t := if h : t < 1 then
        (show m = stoppedWidth (fun _ => m) 1 t by simp [stoppedWidth, h]) ▸ P.batch t
        else (show 0 = stoppedWidth (fun _ => m) 1 t by simp [stoppedWidth, h]) ▸ empty
      post := P.post
      post_isometry := P.post_isometry
      post_zero := P.post_zero
      output := P.output }
  exact ⟨B, finite, Q, ⟨fun _ => U, fun t _ x => hU t x⟩, hp⟩

/-- The exact one-batch query cost of ordered parity is `⌈a/2⌉`. -/
theorem ordered_parity_exact_bit_batch_iff (a m : Nat) :
    Achieves (thresholdAnswer (a := a)) parityLabel (fun _ => m) 1 1 ↔ (a + 1) / 2 ≤ m := by
  refine ⟨?_, ordered_parity_bit_batch_upper⟩
  rintro ⟨B, finite, plan, h⟩
  let _ : Fintype B := finite
  have hzero := bounded_error_ordered_bit_queries plan 0 (by norm_num) (by norm_num) (by simpa using h)
  norm_num at hzero
  exact_mod_cast hzero

end NPOracle.QuantumQuery
