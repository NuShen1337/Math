import Theoretical.Foundations.Scales.SevenSquares
import Theoretical.Foundations.Scales.SmallScale

/-! # Small skew-adjoint matrices cannot carry the factor 63 -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix
open scoped Matrix.Norms.L2Operator Classical Matrix ComplexOrder ComplexConjugate

variable {d k m n : ℕ} {F : Coeff} {c : ℚ}

theorem skew_re {B : Square d} (h : Bᴴ = -B) (i : Fin d) : (B i i).re = 0 := by
  have he : star (B i i) = -(B i i) := congrFun (congrFun h i) i
  have hh := congrArg Complex.re he
  simp at hh
  linarith

theorem skew_real_zero {B : Square d} (h : Bᴴ = -B) (i : Fin d)
    (hr : Coeff.real.admits (B i i)) : B i i = 0 := by
  exact Complex.ext (skew_re h i) hr

theorem skew_one {B : Square 1} (hf : ∀ i j, Coeff.real.admits (B i j))
    (h : Bᴴ = -B) (he : Bᴴ*B = (63:ℂ) • (1 : Square 1)) : False := by
  have hc := scale_column (c := 63) (T := B) (by simpa using he) 0
  rw [Fin.sum_univ_one,skew_real_zero h 0 (hf 0 0)] at hc
  norm_num at hc

theorem skew_two {B : Square 2} (hf : ∀ i j, Coeff.gaussian.admits (B i j))
    (h : Bᴴ = -B) (he : Bᴴ*B = (63:ℂ) • (1 : Square 2)) : False := by
  obtain ⟨a,b,ha⟩ := hf 0 0
  obtain ⟨u,v,hu⟩ := hf 1 0
  have hr := skew_re h 0
  rw [ha] at hr
  have hz : a = 0 := by simpa using hr
  have hc := scale_column (c := 63) (T := B) (by simpa using he) 0
  rw [Fin.sum_univ_two,ha,hu,gaussian_modulus,gaussian_modulus,hz] at hc
  have hh : (0:ℚ)^2 + b^2 + (u^2 + v^2) = 63 := by exact_mod_cast hc
  exact no_sixty_three b u v (by linarith)

theorem skew_four {B : Square 4} (hf : ∀ i j, Coeff.rational.admits (B i j))
    (h : Bᴴ = -B) (he : Bᴴ*B = (63:ℂ) • (1 : Square 4)) : False := by
  obtain ⟨a,ha⟩ := hf 1 0
  obtain ⟨b,hb⟩ := hf 2 0
  obtain ⟨c,hc⟩ := hf 3 0
  have hr : Coeff.real.admits (B 0 0) := by
    obtain ⟨x,hx⟩ := hf 0 0
    rw [hx]
    exact Coeff.real.rational_scalar x
  have hd := scale_column (c := 63) (T := B) (by simpa using he) 0
  rw [Fin.sum_univ_four,skew_real_zero h 0 hr,ha,hb,hc,star_ratCast,star_ratCast,
    star_ratCast,mul_zero,zero_add] at hd
  exact no_sixty_three a b c (by simp only [sq];exact_mod_cast hd)

end BoundaryDomains.Factor
