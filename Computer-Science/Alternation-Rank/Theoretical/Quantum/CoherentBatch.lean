import Theoretical.Quantum.QuantumHybrid
import Theoretical.Quantum.CoherentModel

open scoped BigOperators

namespace NPOracle

section BasisPermutation

variable {B C : Type} [Fintype B] [Fintype C]

omit [Fintype B] [Fintype C] in
@[simp] theorem basisRelabel_apply (p : B ≃ C) (x : EuclideanSpace ℂ B) (c : C) :
    basisRelabel p x c = x (p.symm c) := rfl

theorem basisRelabel_isometry (p : B ≃ C) : Isometry (basisRelabel p) := by
  apply Isometry.of_dist_eq
  intro x y
  simp only [EuclideanSpace.dist_eq, basisRelabel_apply]
  exact congrArg Real.sqrt (Equiv.sum_comp p.symm fun b => dist (x b) (y b) ^ 2)

theorem basisRelabel_norm (p : B ≃ C) (x : EuclideanSpace ℂ B) :
    ‖basisRelabel p x‖ = ‖x‖ := by
  simp only [EuclideanSpace.norm_eq, basisRelabel_apply]
  exact congrArg Real.sqrt (Equiv.sum_comp p.symm fun b => ‖x b‖ ^ 2)

noncomputable def basisMask (bad : B → Prop) (x : EuclideanSpace ℂ B) : EuclideanSpace ℂ B :=
  WithLp.toLp 2 fun b => if @decide (bad b) (Classical.propDecidable _) then x b else 0

omit [Fintype B] in
@[simp] theorem basisMask_apply (bad : B → Prop) (x : EuclideanSpace ℂ B) (b : B) :
    basisMask bad x b = @ite ℂ (bad b) (Classical.propDecidable _) (x b) 0 := by
  classical
  by_cases hb : bad b <;> simp [basisMask, hb]

theorem basisMask_norm (bad : B → Prop) (x : EuclideanSpace ℂ B) :
    ‖basisMask bad x‖ = Real.sqrt (∑ b,
      ‖x b‖ ^ 2 * (@ite ℝ (bad b) (Classical.propDecidable _) 1 0)) := by
  classical
  rw [EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : bad b <;> simp [hb]

theorem basis_mismatch_norm (p q : Equiv.Perm B) (bad : B → Prop)
    (hagree : ∀ b, ¬ bad b → p b = q b)
    (x : EuclideanSpace ℂ B) :
    dist (basisPermutation p x) (basisPermutation q x) ≤ 2 * ‖basisMask bad x‖ := by
  classical
  have hf : ∀ b, ¬ bad (q.symm b) → p.symm b = q.symm b := by
    intro b hb
    apply p.injective
    rw [p.apply_symm_apply, hagree _ hb, q.apply_symm_apply]
  have hmask : ∀ b, bad (q.symm b) → bad (p.symm b) := by
    intro b hb
    by_contra! hp
    have he := hagree (p.symm b) hp
    rw [p.apply_symm_apply] at he
    have he' : q.symm b = p.symm b := q.injective (by rw [q.apply_symm_apply, ← he])
    exact hp (he' ▸ hb)
  have he : basisPermutation p x - basisPermutation q x =
      basisPermutation p (basisMask bad x) - basisPermutation q (basisMask bad x) := by
    ext b
    change x (p.symm b) - x (q.symm b) = basisMask bad x (p.symm b) - basisMask bad x (q.symm b)
    by_cases hb : bad (q.symm b)
    · simp [hb, hmask b hb]
    · simp [hb, hf b hb]
  rw [dist_eq_norm, he]
  exact (norm_sub_le _ _).trans (by rw [basisRelabel_norm, basisRelabel_norm, two_mul])

end BasisPermutation

section Batch

variable {Addr Work : Type} {k : Nat}

theorem batch_dist_le_mask [Fintype (BatchBasis Addr Work k)] (f g : Addr → Bool)
    (x : EuclideanSpace ℂ (BatchBasis Addr Work k)) :
    dist (basisPermutation (batchPermutation f) x) (basisPermutation (batchPermutation g) x) ≤
      2 * ‖basisMask (batchMismatch f g) x‖ := by
  apply basis_mismatch_norm
  · intro b hb
    rcases b with ⟨a, x, w⟩
    have he : (fun i => Bool.xor (x i) (f (a i))) =
        (fun i => Bool.xor (x i) (g (a i))) := by
      funext i
      have ha : f (a i) = g (a i) := Classical.byContradiction fun h => hb ⟨i, h⟩
      rw [ha]
    simp only [batchPermutation, Function.Involutive.toPerm, Equiv.coe_fn_mk, batchFlip, he]

/-- The conditional mean disturbance for k parallel bit queries on an arbitrary state. -/
theorem coherent_batch_bound {Ω : Type} [Fintype Ω] [Fintype (BatchBasis Addr Work k)]
    (prior : Ω → ℝ) (hp : ∀ z, 0 ≤ prior z) (hprior : ∑ z, prior z = 1)
    (f : Addr → Bool) (g : Ω → Addr → Bool) (x : EuclideanSpace ℂ (BatchBasis Addr Work k))
    (hx : ‖x‖ = 1) (ε : ℝ)
    (hcollision : ∀ a, ∑ z, prior z * (if f a ≠ g z a then 1 else 0) ≤ ε) :
    ∑ z, prior z * dist (basisPermutation (batchPermutation f) x)
        (basisPermutation (batchPermutation (g z)) x) ≤ 2 * Real.sqrt (k * ε) := by
  classical
  let B := BatchBasis Addr Work k
  let weights (b : B) := ‖x b‖ ^ 2
  let bad (z : Ω) (b : B) := batchMismatch f (g z) b
  let mass (z : Ω) := ∑ b : B, weights b * (if bad z b then 1 else 0)
  have hweights : ∑ b : B, weights b = 1 := by
    have hn := EuclideanSpace.norm_sq_eq x
    simpa [hx, weights] using hn.symm
  have hmass : ∀ z, 0 ≤ mass z := by
    intro z
    apply Finset.sum_nonneg
    intro b _
    by_cases h : bad z b <;> simp [weights, h]
  have hbad (b : B) : ∑ z, prior z * (if bad z b then 1 else 0) ≤ k * ε := by
    calc
      _ ≤ ∑ z, prior z * (∑ i : Fin k, if f (b.1 i) ≠ g z (b.1 i) then 1 else 0) := by
        apply Finset.sum_le_sum
        intro z _
        apply mul_le_mul_of_nonneg_left _ (hp z)
        by_cases hb : bad z b
        · obtain ⟨i, hi⟩ := hb
          have hm := Finset.single_le_sum (s := Finset.univ)
            (f := fun i : Fin k => if f (b.1 i) ≠ g z (b.1 i) then (1 : ℝ) else 0)
            (fun j _ => by split <;> positivity) (Finset.mem_univ i)
          simpa [show bad z b from ⟨i, hi⟩, hi] using hm
        · simp only [hb, ite_false]
          apply Finset.sum_nonneg
          intro i _
          split <;> positivity
      _ = ∑ i : Fin k, ∑ z, prior z * (if f (b.1 i) ≠ g z (b.1 i) then 1 else 0) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
      _ ≤ ∑ _ : Fin k, ε := Finset.sum_le_sum (fun i _ => hcollision (b.1 i))
      _ = _ := by simp
  have hmean := conditional_address_mass prior weights bad (k * ε) (fun _ => sq_nonneg _) hweights hbad
  calc
    _ ≤ ∑ z, prior z * (2 * Real.sqrt (mass z)) := by
      apply Finset.sum_le_sum
      intro z _
      apply mul_le_mul_of_nonneg_left _ (hp z)
      have hb := batch_dist_le_mask f (g z) x
      rw [basisMask_norm] at hb
      exact hb
    _ = 2 * ∑ z, prior z * Real.sqrt (mass z) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ ≤ 2 * Real.sqrt (k * ε) :=
      mul_le_mul_of_nonneg_left ((mean_sqrt_le_sqrt_mean prior mass hp hprior hmass).trans
        (Real.sqrt_le_sqrt hmean)) (by norm_num)

end Batch

end NPOracle
