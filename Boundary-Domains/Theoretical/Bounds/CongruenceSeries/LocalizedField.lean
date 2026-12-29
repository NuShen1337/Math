import Statement.Bounds.CongruenceSeries.IntegralData
import Theoretical.Bounds.LocalRing.PrimeBase

/-! # Entries in the localization give rational matrices at any prime -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem rational_local (hp : p.Prime) (h : localAt p x) : ∃ a : ℚ, (x : ℂ) = a := by
  obtain ⟨n,z,hz⟩ := h
  have hq : (p:ℝ)^n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have he := (eq_div_iff hq).mpr hz
  refine ⟨(z:ℚ)/p^n,?_⟩
  rw [he]
  push_cast
  rfl

theorem embed_local {A : Mat s} (h : rationalAt p A) : localized p (embedReal A) := by
  exact fun i j => ⟨A i j,h i j,rfl⟩

theorem embed_rational (hp : p.Prime) {A : Mat s} (h : rationalAt p A) : Entries .rational (embedReal A) := by
  exact fun i j => rational_local hp (h i j)

theorem mod_zero (p k : ℕ) : ModZero p k (0 : Square s) := by
  exact fun _ _ => ⟨0,multiple_zero p k,by simp⟩

theorem ModZero.local (h : ModZero p k M) : localized p M := by
  intro i j
  obtain ⟨a,ha,he⟩ := h i j
  exact ⟨a,ha.local,he⟩

theorem ModZero.divide (h : ModZero p k M) (hk : 0 < k) : localized p (shrink k M) := by
  intro i j
  obtain ⟨a,⟨b,hb,rfl⟩,he⟩ := h i j
  refine ⟨b,hb,?_⟩
  rw [shrink,Matrix.smul_apply,he,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_natCast,
    inv_mul_cancel_left₀ (show (k:ℂ) ≠ 0 by exact_mod_cast hk.ne')]

end BoundaryDomains.Bounds.Capacity
