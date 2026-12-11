import Theoretical.Quantum.BitBatchGram
import Theoretical.Quantum.GramRealization
import Theoretical.Quantum.OrderedAdversaryModel

open scoped BigOperators

namespace NPOracle.QuantumQuery

open OrderedAdversary PhaseGram

private abbrev Registers {rounds : Nat} (a : Nat) (width : Nat → Nat) (t : Fin rounds) :=
  (Fin (width t.val) → Fin (a + 2)) × (Fin (width t.val) → Bool)

private abbrev AllRegisters (a : Nat) (width : Nat → Nat) (rounds : Nat) :=
  (t : Fin rounds) → Registers a width t

private abbrev Basis (B : Type) (a : Nat) (width : Nat → Nat) (rounds : Nat) :=
  B × AllRegisters a width rounds

private def activeBatch {B : Type} {a r : Nat} {width : Nat → Nat} (t : Fin r) :
    Batch (Fin (a + 2)) (Basis B a width r) (width t.val) where
  Label := Fin (a + 2)
  Work := B × ((u : {u : Fin r // u ≠ t}) → Registers a width u.val)
  layout := (Equiv.prodCongr (Equiv.refl B) (Equiv.piSplitAt t (Registers a width))).trans
    { toFun := fun z => (z.2.1.1, z.2.1.2, z.1, z.2.2)
      invFun := fun z => (z.2.2.1, (z.1, z.2.1), z.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  key := id

private def dormantBatch (Q B : Type) : Batch Q B 0 where
  Label := Q
  Work := B
  layout :=
    { toFun := fun b => (Fin.elim0, Fin.elim0, b)
      invFun := fun z => z.2.2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨a, c, b⟩
        have ha : (Fin.elim0 : Fin 0 → Q) = a := funext fun i => Fin.elim0 i
        have hc : (Fin.elim0 : Fin 0 → Bool) = c := funext fun i => Fin.elim0 i
        rw [← ha, ← hc] }
  key := id

private def castBatch {Q B : Type} {m n : Nat} (h : m = n) (batch : Batch Q B m) : Batch Q B n :=
  h ▸ batch

private theorem cast_batch_response {Q B : Type} {m n : Nat} (h : m = n) (batch : Batch Q B m)
    (f : Q → Bool) (b : B) : (castBatch h batch).responsePhase f b = batch.responsePhase f b := by
  cases h
  rfl

private def bitBatch {B : Type} {a r : Nat} {width : Nat → Nat} (t : Nat) :
    Batch (Fin (a + 2)) (Basis B a width r) (stoppedWidth width r t) :=
  if h : t < r then castBatch (by simp [stoppedWidth, h]) (activeBatch ⟨t, h⟩)
  else castBatch (by simp [stoppedWidth, h]) (dormantBatch _ _)

private theorem bit_batch_response_of_active {B : Type} {a r : Nat} {width : Nat → Nat}
    (t : Fin r) (f : Fin (a + 2) → Bool) (b : Basis B a width r) :
    (bitBatch t.val).responsePhase f b = (activeBatch t).responsePhase f b := by
  rcases t with ⟨t, ht⟩
  rw [bitBatch, dite_eq_left ht, cast_batch_response]

private noncomputable def encodeRegisters {B C : Type} (registers : B → C) (x : EuclideanSpace ℂ B) :
    EuclideanSpace ℂ (B × C) := by
  classical
  exact WithLp.toLp 2 fun z => if z.2 = registers z.1 then x z.1 else 0

private theorem encode_inner {B C : Type} [Fintype B] [Fintype C] (registers : B → C)
    (x y : EuclideanSpace ℂ B) :
    inner ℂ (encodeRegisters registers x) (encodeRegisters registers y) = inner ℂ x y := by
  classical
  simp only [PiLp.inner_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  have hc (c : C) : inner ℂ (encodeRegisters registers x (b, c)) (encodeRegisters registers y (b, c)) =
      if c = registers b then inner ℂ (x b) (y b) else 0 := by
    by_cases h : c = registers b <;> simp [encodeRegisters, h]
  rw [Finset.sum_congr rfl (fun c _ => hc c)]
  simp

private theorem encode_norm {B C : Type} [Fintype B] [Fintype C] (registers : B → C)
    (x : EuclideanSpace ℂ B) : ‖encodeRegisters registers x‖ = ‖x‖ := by
  have h := congrArg (RCLike.re : ℂ → ℝ) (encode_inner registers x x)
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private theorem encode_event {B C : Type} [Fintype B] [Fintype C] (registers : B → C)
    (event : B → Prop) (x : EuclideanSpace ℂ B) :
    eventProbability (fun z => event z.1) (encodeRegisters registers x) = eventProbability event x := by
  classical
  unfold eventProbability
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : event b
  · simp only [h, ite_true]
    have hc (c : C) : ‖encodeRegisters registers x (b, c)‖ ^ 2 =
        if c = registers b then ‖x b‖ ^ 2 else 0 := by
      by_cases hc : c = registers b <;> simp [encodeRegisters, hc]
    simp [hc]
  · simp [h]

private theorem encode_phase {B C : Type} (registers : B → C) (f : B × C → Bool) (g : B → Bool)
    (h : ∀ b, f (b, registers b) = g b) (x : EuclideanSpace ℂ B) :
    phaseState f (encodeRegisters registers x) = encodeRegisters registers (phaseState g x) := by
  classical
  apply PiLp.ext
  rintro ⟨b, c⟩
  by_cases hc : c = registers b
  · subst c
    change (if f (b, registers b) then -(encodeRegisters registers x (b, registers b))
      else encodeRegisters registers x (b, registers b)) = _
    rw [h b]
    simp [encodeRegisters, phaseState]
  · simp [encodeRegisters, phaseState, hc]

private def registerContents {B : Type} [Fintype B] {a r : Nat} {width : Nat → Nat}
    (P : PhasePlan B a width) (b : B) (t : Fin r) : Registers a width t :=
  (fun j => (paddedCut (P.cuts t b) (P.bounded t b) j).1,
   fun j => (paddedCut (P.cuts t b) (P.bounded t b) j).2)

private theorem bit_phase_at_encoding {B : Type} [Fintype B] {a r : Nat} {width : Nat → Nat}
    (P : PhasePlan B a width) (t : Fin r) (i : Fin (a + 1)) (b : B) :
    (bitBatch t.val).responsePhase (thresholdAnswer i)
      ((b, registerContents P b) : Basis B a width r) = batchPhaseWord (P.cuts t b) i := by
  rw [bit_batch_response_of_active t, Batch.responsePhase_threshold]
  change batchPhaseWord (List.ofFn (paddedCut (P.cuts t b) (P.bounded t b))) i = _
  rw [padded_cuts_code, pad_cuts_word]

/-- A finite phase plan has a bit-query realization with the same active
widths and the same output probabilities at every rank. -/
theorem phase_plan_to_bit_plan {B : Type} [Fintype B] {a : Nat} {width : Nat → Nat}
    (P : PhasePlan B a width) (rounds : Nat) (out : B → Bool) :
    ∃ (D : Type) (finite : Fintype D)
      (Q : @Plan (Fin (a + 2)) D finite (stoppedWidth width rounds)),
      (∃ gates : Nat → (EuclideanSpace ℂ D →ₗᵢ[ℂ] EuclideanSpace ℂ D),
        ∀ t x, gates t x = Q.post t x) ∧
      ∀ (i : Fin (a + 1)) (c : Bool),
        @eventProbability D finite (fun d => Q.output d = c) (Q.state rounds (thresholdAnswer i)) =
          eventProbability (fun b => out b = c) (P.state rounds i) := by
  classical
  let D := Basis B a width rounds
  let batch (t : Nat) : Batch (Fin (a + 2)) D (stoppedWidth width rounds t) := bitBatch t
  let encode : EuclideanSpace ℂ B → EuclideanSpace ℂ D := encodeRegisters (registerContents P)
  let U (t : Nat) := Classical.choose ((batch t).response_conjugacy)
  let frame (t : Nat) := if t < rounds then (U t).symm else
    LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ D)
  let stage (t : Nat) (i : Fin (a + 1)) := frame t (encode (P.state t i))
  let queried (t : Nat) (i : Fin (a + 1)) := (batch t).bitState (thresholdAnswer i) (stage t i)
  let phase (t : Nat) (i : Fin (a + 1)) :=
    phaseState (fun b => batchPhaseWord (P.cuts t b) i) (P.state t i)
  have hquery (t : Nat) (ht : t < rounds) (i : Fin (a + 1)) : U t (queried t i) = encode (phase t i) := by
    have h := Classical.choose_spec ((batch t).response_conjugacy) (thresholdAnswer i) (stage t i)
    change U t (queried t i) = phaseState ((batch t).responsePhase (thresholdAnswer i)) (U t (stage t i)) at h
    rw [h]
    have hs : U t (stage t i) = encode (P.state t i) := by
      simp [stage, frame, ht]
    rw [hs]
    exact encode_phase _ _ _ (bit_phase_at_encoding P ⟨t, ht⟩ i) _
  have hgates (t : Nat) (ht : t < rounds) :
      ∃ gate : EuclideanSpace ℂ D →ₗᵢ[ℂ] EuclideanSpace ℂ D, ∀ i, gate (queried t i) = stage (t + 1) i := by
    apply exists_isometry_of_equal_gram
    apply Matrix.ext
    intro i j
    change inner ℂ (queried t i) (queried t j) = inner ℂ (stage (t + 1) i) (stage (t + 1) j)
    calc
      _ = inner ℂ (U t (queried t i)) (U t (queried t j)) := ((U t).inner_map_map _ _).symm
      _ = inner ℂ (phase t i) (phase t j) := by rw [hquery t ht, hquery t ht, encode_inner]
      _ = inner ℂ (P.state (t + 1) i) (P.state (t + 1) j) := ((P.post t).inner_map_map _ _).symm
      _ = _ := by
        change _ = inner ℂ (frame (t + 1) (encode (P.state (t + 1) i)))
          (frame (t + 1) (encode (P.state (t + 1) j)))
        rw [(frame (t + 1)).inner_map_map, encode_inner]
  let gates (t : Nat) := if h : t < rounds then Classical.choose (hgates t h) else LinearIsometry.id
  let Q : Plan (Fin (a + 2)) D (stoppedWidth width rounds) :=
    { initial := frame 0 (encode P.initial)
      initial_unit := ((frame 0).norm_map _).trans ((encode_norm _ _).trans P.unit_initial)
      batch := batch
      post t := gates t
      post_isometry t := (gates t).isometry
      post_zero t := (gates t).map_zero
      output d := out d.1 }
  have hstate (t : Nat) (ht : t ≤ rounds) (i : Fin (a + 1)) :
      Q.state t (thresholdAnswer i) = stage t i := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have h : t < rounds := ht
      change gates t ((batch t).bitState (thresholdAnswer i) (Q.state t (thresholdAnswer i))) = _
      rw [ih h.le]
      change (if h : t < rounds then Classical.choose (hgates t h) else LinearIsometry.id) (queried t i) = _
      rw [dite_eq_left h]
      exact Classical.choose_spec (hgates t h) i
  refine ⟨D, inferInstance, Q, ⟨gates, fun _ _ => rfl⟩, fun i c => ?_⟩
  rw [hstate rounds le_rfl]
  have hfinal : stage rounds i = encode (P.state rounds i) := by simp [stage, frame]
  rw [hfinal]
  exact encode_event (registerContents (r := rounds) P) (fun b => out b = c) (P.state rounds i)

end NPOracle.QuantumQuery
