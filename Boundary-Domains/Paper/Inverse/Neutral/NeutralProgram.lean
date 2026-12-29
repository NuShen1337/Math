import Paper.Inverse.Neutral.NeutralRate

/-! # A neutral clock for each rational exponent strictly between zero and one -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

open Real

theorem clock_parameters {α : ℚ} (ha : 0 < α) (hb : α < 1) :
    let r := 1-α
    0 < r.num.toNat ∧ r.num.toNat < r.den ∧ exponent r.den r.num.toNat = (α:ℝ) := by
  intro r
  have hr : 0 < r := sub_pos.mpr hb
  have hr' : r < 1 := sub_lt_self _ ha
  have hd : (0:ℚ) < r.den := by exact_mod_cast r.den_pos
  have hn : (r.num.toNat:ℚ) = r.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr.le)
  have he : (r.num.toNat:ℚ)/r.den = r := by rw [hn,r.num_div_den]
  have hq : 0 < r.num.toNat := by
    have hh := (lt_div_iff₀ hd).mp (hr.trans_eq he.symm)
    rw [zero_mul] at hh
    exact_mod_cast hh
  have hp : r.num.toNat < r.den := by
    have hh := (div_lt_iff₀ hd).mp (he.trans_lt hr')
    rw [one_mul] at hh
    exact_mod_cast hh
  refine ⟨hq,hp,?_⟩
  rw [exponent,inv_div]
  have hx : (r.num.toNat:ℝ)/r.den = (r:ℝ) := by
    simpa using congrArg (fun x : ℚ => (x:ℝ)) he
  rw [hx]
  simp [r]

theorem clock_ratio {α : ℚ} (ha : 0 < α) (hb : α < 1) :
    ∃ p q : ℕ, 0 < q ∧ q < p ∧ exponent p q = (α:ℝ) :=
  ⟨(1-α).den, (1-α).num.toNat, clock_parameters ha hb⟩

theorem neutral_program {α : ℚ} (ha : 0 < α) (hb : α < 1) :
    ∃ p q : ℕ, 0 < q ∧ q < p ∧ exponent p q = (α:ℝ) ∧
      (∃ a : Trajectory p q, ∀ N : ℕ,
        price .rational (neutral p q) (8*2^N) 0 ≤ (1/2:ℝ)^N ∧
        price .rational (neutral p q) (8*2^N) (a.error N) = 0) ∧
      (∀ d : ℕ, 0 < d → 0 < price .complex (neutral p q) d 0) ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ F : Coeff, ∃ d : ℕ,
        IsLeast {m : ℕ | 0 < m ∧ price F (neutral p q) m t = 0} d ∧
        c*t^(-(α:ℝ)) ≤ log d ∧ log d ≤ C*t^(-(α:ℝ))) ∧
      ∀ F : Coeff, best F (neutral p q) 0 = 0 ∧ limiting F (neutral p q) = 0 := by
  obtain ⟨p,q,hq,hp,he⟩ := clock_ratio ha hb
  obtain ⟨a⟩ := trajectory hq hp.le
  refine ⟨p,q,hq,hp,he,⟨a,fun N => a.cost hq hp.le .rational N⟩,
    fun _ hd => no_exact hd hq hp _,?_,fun F => neutral_endpoints F hq hp.le⟩
  rw [← he]
  exact least_order hq hp

end BoundaryDomains.Clock
