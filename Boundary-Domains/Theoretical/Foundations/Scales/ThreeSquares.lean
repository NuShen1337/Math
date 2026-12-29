import Theoretical.Foundations.Scales.ClearSquares

/-! # Three is not a sum of two rational squares -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix
open scoped Classical Matrix ComplexOrder ComplexConjugate

variable {d k m n : ℕ} {F : Coeff} {c : ℚ}

theorem three_local (x y : ℤ) (h : (3:ℤ) ∣ x^2 + y^2) :
    (3:ℤ) ∣ x ∧ (3:ℤ) ∣ y := by
  have h₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x^2 + y^2) 3).2 h
  push_cast at h₁
  have hh : ∀ u v : ZMod 3, u^2 + v^2 = 0 → u = 0 ∧ v = 0 := by decide
  obtain ⟨ha,hb⟩ := hh _ _ h₁
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y 3).mp hb⟩

theorem three_numerator (x y : ℤ) (s : ℕ)
    (h : x^2+y^2=3*(s:ℤ)^2) : (3:ℤ) ∣ x ∧ (3:ℤ) ∣ y ∧ 3 ∣ s := by
  obtain ⟨hx,hy⟩ := three_local x y ⟨_,h⟩
  refine ⟨hx,hy,Int.natCast_dvd_natCast.mp ?_⟩
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  have he : (s:ℤ)^2 + 0^2 = 3*(u^2+v^2) := by nlinarith only [h]
  exact (three_local _ _ ⟨_,he⟩).1

theorem no_three (x y : ℚ) : x^2+y^2 ≠ 3 := by
  intro he
  obtain ⟨s,a,b,z,hs,h,hz⟩ := clear_three 3 (z := 0) (by simpa using he)
  refine square_descent (p := 3) (by decide) ?_ s hs a b z (fun _ => hz rfl) h
  intro u v w r ha hw
  rw [hw rfl] at ha ⊢
  obtain ⟨hu,hv,hr⟩ := three_numerator u v r (by simpa using ha)
  exact ⟨hu,hv,dvd_zero _,hr⟩

end BoundaryDomains.Factor
