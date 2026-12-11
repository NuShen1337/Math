import Theoretical.Transfer.CryptographicKernels

/-! # Total variation of finite real-weight laws

This is the half-L1 distance of the actual normalized laws. All postprocessing
and kernel bounds preserve every outcome; no conditioning is introduced.
-/
namespace NuSeal.FiniteRealLaw
open scoped BigOperators
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

noncomputable def totalVariation (μ ν : FiniteRealLaw A) : ℝ :=
  (∑ a, |μ.weight a - ν.weight a|) / 2

noncomputable abbrev tv := @totalVariation

theorem totalVariation_nonneg (μ ν : FiniteRealLaw A) : 0 ≤ totalVariation μ ν := by
  exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

@[simp] theorem totalVariation_self (μ : FiniteRealLaw A) : totalVariation μ μ = 0 := by
  simp [totalVariation]

theorem totalVariation_symm (μ ν : FiniteRealLaw A) :
    totalVariation μ ν = totalVariation ν μ := by
  simp only [totalVariation, abs_sub_comm]

theorem totalVariation_triangle (μ ν κ : FiniteRealLaw A) :
    totalVariation μ κ ≤ totalVariation μ ν + totalVariation ν κ := by
  unfold totalVariation
  rw [← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun a _ => abs_sub_le (μ.weight a) (ν.weight a) (κ.weight a))
    (by norm_num)

theorem totalVariation_map_le (μ ν : FiniteRealLaw A) (f : A → B) :
    totalVariation (μ.map f) (ν.map f) ≤ totalVariation μ ν := by
  classical
  unfold totalVariation map
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b, ∑ a, |(if f a = b then μ.weight a else 0) -
        (if f a = b then ν.weight a else 0)| :=
      Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, |μ.weight a - ν.weight a| := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      have h : ∀ b, |(if f a = b then μ.weight a else 0) -
          (if f a = b then ν.weight a else 0)| =
          if f a = b then |μ.weight a - ν.weight a| else 0 := by
        intro b
        split_ifs <;> simp
      simp_rw [h]
      simp

theorem totalVariation_joint_same_kernel (μ ν : FiniteRealLaw A)
    (K : A → FiniteRealLaw B) :
    totalVariation (μ.joint K) (ν.joint K) = totalVariation μ ν := by
  unfold totalVariation
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [joint_weight, ← sub_mul, abs_mul, abs_of_nonneg ((K a).nonneg _),
    ← Finset.mul_sum, (K a).total, mul_one]

theorem totalVariation_bind_le (μ ν : FiniteRealLaw A)
    (K : A → FiniteRealLaw B) :
    totalVariation (μ.bind K) (ν.bind K) ≤ totalVariation μ ν := by
  exact (totalVariation_map_le (μ.joint K) (ν.joint K) Prod.snd).trans_eq
    (totalVariation_joint_same_kernel μ ν K)

theorem totalVariation_joint_same_base (μ : FiniteRealLaw A)
    (K L : A → FiniteRealLaw B) :
    totalVariation (μ.joint K) (μ.joint L) =
      μ.expect (fun a => totalVariation (K a) (L a)) := by
  unfold totalVariation expect
  simp only [Fintype.sum_prod_type, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [joint_weight, ← mul_sub, abs_mul, abs_of_nonneg (μ.nonneg a),
    ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

theorem totalVariation_joint_le (μ ν : FiniteRealLaw A)
    (K L : A → FiniteRealLaw B) :
    totalVariation (μ.joint K) (ν.joint L) ≤
      totalVariation μ ν + ν.expect (fun a => totalVariation (K a) (L a)) := by
  exact (totalVariation_triangle (μ.joint K) (ν.joint K) (ν.joint L)).trans_eq
    (by rw [totalVariation_joint_same_kernel, totalVariation_joint_same_base])

theorem totalVariation_bind_kernel_le (μ : FiniteRealLaw A)
    (K L : A → FiniteRealLaw B) :
    totalVariation (μ.bind K) (μ.bind L) ≤
      μ.expect (fun a => totalVariation (K a) (L a)) := by
  exact (totalVariation_map_le (μ.joint K) (μ.joint L) Prod.snd).trans_eq
    (totalVariation_joint_same_base μ K L)

theorem totalVariation_product_le (μ ν : FiniteRealLaw A) (κ η : FiniteRealLaw B) :
    totalVariation (μ.joint (fun _ => κ)) (ν.joint (fun _ => η)) ≤
      totalVariation μ ν + totalVariation κ η := by
  simpa only [expect_const] using
    totalVariation_joint_le μ ν (fun _ => κ) (fun _ => η)

/-- Bijections transport the full uniform law exactly. -/
theorem uniform_map_equivalence [Nonempty A] [Nonempty B] (e : A ≃ B) :
    (uniform A).map e = uniform B := by
  classical
  apply eq_of_weight_eq
  funext b
  simp only [map, uniform, Fintype.card_congr e]
  have he : ∀ a, e a = b ↔ a = e.symm b := by
    intro a
    exact e.eq_symm_apply.symm
  simp [he]

theorem map_map (μ : FiniteRealLaw A) (f : A → B) (g : B → C) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  apply eq_of_expect_eq
  intro test
  simp only [expect_map, Function.comp_def]

@[simp] theorem map_id (μ : FiniteRealLaw A) : μ.map id = μ := by
  apply eq_of_expect_eq
  intro test
  simp only [expect_map, id_eq]

theorem totalVariation_map_of_leftInverse (μ ν : FiniteRealLaw A)
    (f : A → B) (g : B → A) (h : Function.LeftInverse g f) :
    totalVariation (μ.map f) (ν.map f) = totalVariation μ ν := by
  apply le_antisymm (totalVariation_map_le μ ν f)
  have hh : g ∘ f = id := funext h
  have ht := totalVariation_map_le (μ.map f) (ν.map f) g
  simpa only [map_map, hh, map_id] using ht

theorem totalVariation_map_equiv (μ ν : FiniteRealLaw A) (e : A ≃ B) :
    totalVariation (μ.map e) (ν.map e) = totalVariation μ ν :=
  totalVariation_map_of_leftInverse μ ν e e.symm e.left_inv

end NuSeal.FiniteRealLaw
