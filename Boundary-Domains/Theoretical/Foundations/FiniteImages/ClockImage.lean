import Statement.Foundations.Groups.ClockImageData
import Theoretical.Foundations.FiniteImages.ImageSigns

/-! # The signed commutator is scalar in characteristic p -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem tone_pair (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    tone K * reverseTone K = 1 ∧ reverseTone K * tone K = 1 := by
  simp [tone,reverseTone,diagonal_mul_diagonal]

theorem shifts_mul (u v : Kˣ) : shift u * shift v = shift (u*v) := by
  ext i j
  simp [Matrix.mul_apply,shift,mul_ite,mul_assoc]

theorem shift_pair (w : Kˣ) : shift w * shift w⁻¹ = 1 ∧ shift w⁻¹ * shift w = 1 := by
  have h : shift (1 : Kˣ) = 1 := by ext; simp [shift,one_apply]
  simp [shifts_mul,h]

theorem tone_commutes (w : Kˣ) :
    tone K * shift w = algebraMap K (Carrier K) w.val * (shift w * tone K) := by
  rw [← Algebra.smul_def]
  ext i j
  simp only [tone,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul,shift,of_apply]
  split
  · subst i
    simp
  simp

theorem reverse_commutes (w : Kˣ) :
    reverseTone K * shift w⁻¹ =
      algebraMap K (Carrier K) w.val * (shift w⁻¹ * reverseTone K) := by
  rw [← Algebra.smul_def]
  ext i j
  simp only [reverseTone,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul,shift,of_apply]
  split
  · subst i
    simp [mul_comm]
  simp

theorem scalar_value (w : Kˣ) :
    (scalarUnit w).val = repeatedSigns
      (algebraMap K (Carrier K) w.val) (algebraMap K (Carrier K) w.val) := by
  change algebraMap K (SixRows (Carrier K)) w.val = _
  rw [Matrix.algebraMap_eq_diagonal]
  unfold repeatedSigns twoSigns
  congr 1
  funext i
  change algebraMap K (PairBlock (Carrier K)) w.val = _
  rw [Matrix.algebraMap_eq_diagonal]
  simp only [ite_self]
  rfl

theorem scalar_central (w : Kˣ) : scalarUnit w ∈ Subgroup.center (SixRows (Carrier K))ˣ := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Units.ext
  exact (Algebra.commutes w.val g.val).symm

theorem scalar_order (w : Kˣ) : orderOf (scalarUnit w) = orderOf w := by
  apply orderOf_injective (Units.map (algebraMap K (SixRows (Carrier K))).toMonoidHom)
  intro x y h
  apply Units.ext
  apply (algebraMap K (SixRows (Carrier K))).injective
  exact congrArg Units.val h

variable {p : ℕ} [Algebra (ZMod p) K]

theorem image_main (w : Kˣ) (X : Fin 3 → Root p → (SixRows (Carrier K))ˣ)
    (hx : ∀ a x, (X a x).val = rootValue (clockAlphabet w) a x) :
    readWord X (mainWord p) = scalarUnit w := by
  apply Units.ext
  unfold mainWord
  apply read_comm_eq
  rw [image_diagonal (clockAlphabet w) X hx rfl 1 2 (tone_pair K).1 (tone_pair K).2,
    image_diagonal (clockAlphabet w) X hx rfl 3 4 (shift_pair w).1 (shift_pair w).2,
    signs_product,scalar_value,signs_product,signs_product]
  change repeatedSigns (tone K * shift w) (reverseTone K * shift w⁻¹) = _
  rw [tone_commutes,reverse_commutes]
  rfl

end BoundaryDomains.RootTable
