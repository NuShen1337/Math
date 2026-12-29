import Theoretical.Bounds.LocalSmith.PowerResidues

/-! # The input lattice after two invertible local changes of basis -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open scoped Classical

open Matrix

variable {d p : ℕ} [Fact p.Prime] {T : Block ℚ d d}
  {U V : (Block ℤ_[p] d d)ˣ} {k : Fin d → Option ℤ}

theorem local_action (A : Block ℤ_[p] d d) (x : Fin d → ℤ_[p]) :
    A.map PadicInt.Coe.ringHom *ᵥ (fun i => (x i:ℚ_[p])) =
      (fun i => ((A *ᵥ x) i:ℚ_[p])) := by
  funext i
  exact (RingHom.map_mulVec PadicInt.Coe.ringHom A x i).symm

theorem integral_image (U : (Block ℤ_[p] d d)ˣ) (z : Fin d → ℚ_[p]) :
    (∃ w : Fin d → ℤ_[p], ∀ i, z i = (w i:ℚ_[p])) ↔
    ∃ w : Fin d → ℤ_[p], ∀ i, (U.val.map PadicInt.Coe.ringHom *ᵥ z) i = (w i:ℚ_[p]) := by
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨U.val *ᵥ w,?_⟩
    rw [show z = fun i => (w i:ℚ_[p]) from funext hw,local_action]
    exact fun _ => rfl
  · rintro ⟨w,hw⟩
    refine ⟨(U⁻¹).val *ᵥ w,?_⟩
    have he : U.val.map PadicInt.Coe.ringHom *ᵥ z = fun i => (w i:ℚ_[p]) := funext hw
    have hu : (U⁻¹).val * U.val = 1 := Units.inv_mul U
    have h := local_action (U⁻¹).val w
    rw [← he,mulVec_mulVec,← Matrix.map_mul,hu,
      Matrix.map_one _ (map_zero _) (map_one _),one_mulVec] at h
    exact congrFun h

theorem changed_kernel
    (h : U.val.map PadicInt.Coe.ringHom * T.map (Rat.castHom ℚ_[p]) *
        V.val.map PadicInt.Coe.ringHom = diagonal (localPower p ∘ k)) :
    inputs T p = (changedDigits V k).ker := by
  ext x
  let y := (V⁻¹).val *ᵥ x
  have hv : V.val *ᵥ y = x := by
    have hm : V.val * (V⁻¹).val = 1 := Units.mul_inv V
    unfold y
    rw [mulVec_mulVec,hm,one_mulVec]
  have he : U.val.map PadicInt.Coe.ringHom *ᵥ readQ T p x =
      diagonal (localPower p ∘ k) *ᵥ (fun i => (y i:ℚ_[p])) := by
    rw [← h,← mulVec_mulVec,← mulVec_mulVec,local_action,hv]
    rfl
  change (∃ w : Fin d → ℤ_[p], ∀ i, readQ T p x i = (w i:ℚ_[p])) ↔ changedDigits V k x = 0
  rw [integral_image U,he,funext_iff]
  simp only [Matrix.mulVec_diagonal,Function.comp_apply]
  constructor
  · rintro ⟨w,hw⟩ i
    exact (integral_power (y i) (k i)).mp ⟨w i,hw i⟩
  · intro hz
    choose w hw using fun i => (integral_power (y i) (k i)).mpr (hz i)
    exact ⟨w,hw⟩

end BoundaryDomains.Bounds.LocalIndex
