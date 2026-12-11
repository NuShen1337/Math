import Theoretical.Quantum.DeutschPair
import Theoretical.Quantum.ResponsePhaseModel
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open scoped BigOperators

namespace NPOracle

private noncomputable def relabelIsometry {C D : Type} [Fintype C] [Fintype D] (e : C ≃ D) :
    EuclideanSpace ℂ C →ₗᵢ[ℂ] EuclideanSpace ℂ D where
  toFun := basisRelabel e
  map_add' _ _ := by apply PiLp.ext; intro d; rfl
  map_smul' _ _ := by apply PiLp.ext; intro d; rfl
  norm_map' := basisRelabel_norm e

private def pairSlice {C : Type} (x : EuclideanSpace ℂ (C × Bool)) (c : C) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b => x (c, b)

private noncomputable def pairOnLast {C : Type} [Fintype C] :
    EuclideanSpace ℂ (C × Bool) →ₗᵢ[ℂ] EuclideanSpace ℂ (C × Bool) where
  toFun x := WithLp.toLp 2 fun cb => pairHadamard (pairSlice x cb.1) cb.2
  map_add' x y := by
    apply PiLp.ext
    rintro ⟨c, b⟩
    cases b <;> simp [pairHadamard, pairSlice] <;> ring
  map_smul' c x := by
    apply PiLp.ext
    rintro ⟨d, b⟩
    cases b <;> simp [pairHadamard, pairSlice] <;> ring
  norm_map' x := by
    have he : ‖WithLp.toLp 2 (fun cb : C × Bool => pairHadamard (pairSlice x cb.1) cb.2)‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro c _
      change (∑ b, ‖pairHadamard (pairSlice x c) b‖ ^ 2) = ∑ b, ‖pairSlice x c b‖ ^ 2
      rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, pairHadamard_norm]
    exact le_antisymm (le_of_sq_le_sq he.le (norm_nonneg _)) (le_of_sq_le_sq he.ge (norm_nonneg _))

private theorem pairOnLast_apply {C : Type} [Fintype C] (x : EuclideanSpace ℂ (C × Bool)) (c : C) (b : Bool) :
    pairOnLast x (c, b) = pairHadamard (pairSlice x c) b := rfl

private def splitHead (C : Type) (k : Nat) :
    C × (Fin (k + 1) → Bool) ≃ (C × (Fin k → Bool)) × Bool where
  toFun z := ((z.1, Fin.tail z.2), z.2 0)
  invFun z := (z.1.1, Fin.cons z.2 z.1.2)
  left_inv := by rintro ⟨c, v⟩; simp
  right_inv := by rintro ⟨⟨c, v⟩, b⟩; simp

private def splitTail (C : Type) (k : Nat) :
    C × (Fin (k + 1) → Bool) ≃ (C × Bool) × (Fin k → Bool) where
  toFun z := ((z.1, z.2 0), Fin.tail z.2)
  invFun z := (z.1.1, Fin.cons z.1.2 z.2)
  left_inv := by rintro ⟨c, v⟩; simp
  right_inv := by rintro ⟨⟨c, b⟩, v⟩; simp

private noncomputable def responseHadamard : (k : Nat) → (C : Type) → [Fintype C] →
    EuclideanSpace ℂ (C × (Fin k → Bool)) →ₗᵢ[ℂ] EuclideanSpace ℂ (C × (Fin k → Bool))
  | 0, _, _ => LinearIsometry.id
  | k + 1, C, _ =>
    let tail := splitTail C k
    let head := splitHead C k
    let rest := (responseHadamard k (C × Bool)).comp (relabelIsometry tail)
    let first := pairOnLast.comp ((relabelIsometry head).comp (relabelIsometry tail.symm))
    (relabelIsometry head.symm).comp (first.comp rest)

private theorem response_hadamard_succ {C : Type} [Fintype C] {k : Nat}
    (x : EuclideanSpace ℂ (C × (Fin (k + 1) → Bool))) (c : C) (r : Fin (k + 1) → Bool) :
    responseHadamard (k + 1) C x (c, r) =
      pairHadamard (WithLp.toLp 2 fun b =>
        responseHadamard k (C × Bool) (WithLp.toLp 2 fun z => x (z.1.1, Fin.cons z.1.2 z.2))
          ((c, b), Fin.tail r)) (r 0) := rfl

private def shiftedResponse {C : Type} {k : Nat} (context : C → C) (shift : C → Fin k → Bool)
    (x : EuclideanSpace ℂ (C × (Fin k → Bool))) : EuclideanSpace ℂ (C × (Fin k → Bool)) :=
  WithLp.toLp 2 fun z => x (context z.1, fun i => Bool.xor (z.2 i) (shift z.1 i))

private theorem response_parity_succ {k : Nat} (f r : Fin (k + 1) → Bool) :
    responseParity f r =
      Bool.xor (r 0 && f 0) (responseParity (Fin.tail f) (Fin.tail r)) := by
  rw [responseParity, List.ofFn_succ]
  rfl

private theorem response_hadamard_xor {C : Type} [Fintype C] {k : Nat}
    (context : C → C) (shift : C → Fin k → Bool) (x : EuclideanSpace ℂ (C × (Fin k → Bool)))
    (c : C) (r : Fin k → Bool) :
    responseHadamard k C (shiftedResponse context shift x) (c, r) =
      if responseParity (shift c) r then -(responseHadamard k C x (context c, r))
      else responseHadamard k C x (context c, r) := by
  induction k generalizing C with
  | zero =>
    simp only [responseParity, List.ofFn_zero, List.foldr_nil, Bool.false_eq_true, ite_false]
    change x (context c, fun i => Bool.xor (r i) (shift c i)) = x (context c, r)
    rw [show (fun i => Bool.xor (r i) (shift c i)) = r from funext fun i => Fin.elim0 i]
  | succ k ih =>
    let y : EuclideanSpace ℂ ((C × Bool) × (Fin k → Bool)) :=
      WithLp.toLp 2 fun z => x (z.1.1, Fin.cons z.1.2 z.2)
    let next (cb : C × Bool) : C × Bool := (context cb.1, Bool.xor cb.2 (shift cb.1 0))
    let rest (cb : C × Bool) := Fin.tail (shift cb.1)
    have hslice :
        (WithLp.toLp 2 (fun z => shiftedResponse context shift x (z.1.1, Fin.cons z.1.2 z.2)) :
          EuclideanSpace ℂ ((C × Bool) × (Fin k → Bool))) = shiftedResponse next rest y := by
      apply PiLp.ext
      rintro ⟨⟨d, b⟩, v⟩
      change x (context d, fun j => Bool.xor (@Fin.cons k (fun _ => Bool) b v j) (shift d j)) =
        x (context d, Fin.cons (Bool.xor b (shift d 0)) (fun j => Bool.xor (v j) (Fin.tail (shift d) j)))
      have he : (fun j => Bool.xor (@Fin.cons k (fun _ => Bool) b v j) (shift d j)) =
          Fin.cons (Bool.xor b (shift d 0)) (fun j => Bool.xor (v j) (Fin.tail (shift d) j)) := by
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp
        · simp [Fin.tail]
      rw [he]
    rw [response_parity_succ]
    simp only [response_hadamard_succ, hslice, ih, next, rest]
    generalize h : responseParity (Fin.tail (shift c)) (Fin.tail r) = tailSign
    generalize hf : shift c 0 = flip
    generalize hr : r 0 = bit
    cases tailSign <;> cases flip <;> cases bit <;> simp [pairHadamard, y] <;> ring

namespace QuantumQuery

variable {Q B : Type} {a k : Nat}

theorem Batch.thresholdCuts_length (batch : Batch (Fin (a + 2)) B k) (b : B) :
    (batch.thresholdCuts b).length = k := List.length_ofFn

theorem Batch.responsePhase_threshold (batch : Batch (Fin (a + 2)) B k) (i : Fin (a + 1)) (b : B) :
    batch.responsePhase (thresholdAnswer i) b = batchPhaseWord (batch.thresholdCuts b) i := by
  simp only [Batch.responsePhase, Batch.thresholdCuts, responseParity, batchPhaseWord,
    ← List.foldr_map (f := fun cut : ThresholdPhase a => thresholdPhase cut i) (g := Bool.xor),
    List.map_ofFn]
  rfl

/-- The response-register Hadamards change an arbitrary parallel bit query into
a diagonal phase query. The change of basis is independent of the answers. -/
theorem Batch.response_conjugacy [Fintype B] (batch : Batch Q B k) :
    ∃ U : EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B,
      ∀ (answer : Q → Bool) (x : EuclideanSpace ℂ B),
        U (batch.bitState answer x) = phaseState (batch.responsePhase answer) (U x) := by
  classical
  let C := (Fin k → batch.Label) × batch.Work
  let layout : B ≃ C × (Fin k → Bool) :=
    batch.layout.trans
      { toFun := fun z => ((z.1, z.2.2), z.2.1)
        invFun := fun z => (z.1.1, z.2, z.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let _ : Finite C := Finite.of_injective (fun c => layout.symm (c, fun _ => false))
    (fun _ _ h => congrArg Prod.fst (layout.symm.injective h))
  let _ := Fintype.ofFinite C
  let H := responseHadamard k C
  let linear := (relabelIsometry layout.symm).comp (H.comp (relabelIsometry layout))
  let U := LinearIsometryEquiv.ofSurjective linear
    (LinearMap.injective_iff_surjective.mp linear.injective)
  refine ⟨U, fun answer x => ?_⟩
  let shift (c : C) (i : Fin k) := answer (batch.key (c.1 i))
  have hshift :
      basisRelabel layout (basisRelabel batch.layout.symm
        (basisPermutation (batchPermutation (answer ∘ batch.key)) (basisRelabel batch.layout x))) =
        shiftedResponse id shift (basisRelabel layout x) := by
    apply PiLp.ext
    intro z
    change x (batch.layout.symm ((batchPermutation (answer ∘ batch.key)).symm
      (batch.layout (layout.symm z)))) = _
    have hz : batch.layout (layout.symm z) = (z.1.1, z.2, z.1.2) := by
      change batch.layout (batch.layout.symm (z.1.1, z.2, z.1.2)) = _
      rw [Equiv.apply_symm_apply]
    rw [hz]
    rfl
  apply PiLp.ext
  intro b
  change H (basisRelabel layout (basisRelabel batch.layout.symm
      (basisPermutation (batchPermutation (answer ∘ batch.key)) (basisRelabel batch.layout x)))) (layout b) = _
  rw [hshift]
  exact response_hadamard_xor id shift (basisRelabel layout x) (layout b).1 (layout b).2

end QuantumQuery

end NPOracle
