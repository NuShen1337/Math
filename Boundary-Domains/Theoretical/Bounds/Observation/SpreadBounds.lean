import Theoretical.Bounds.Observation.LogDirection

/-! # A square completion for the logarithmic velocity of a line -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

theorem center_energy {A : Table V d} (hp : ∀ i, IsProjection (A i))
    (hr : totalRank A = totalRank P) (hg : 0 < totalRank P) (hd : 0 < d) :
    energy (mass A + (-score P) • (1 : Square d)) =
      (totalRank P:ℝ)*(value P A-score P) := by
  have ht : pair (mass A) 1 = (totalRank P:ℝ) := by
    rw [pair,mass_star (fun i => (hp i).hermitian),Matrix.mul_one]
    exact (trace_mass hp).trans (by rw [hr])
  have hh : energy (mass A) = ((mass A)*(mass A)).trace.re := by
    rw [energy,pair,mass_star (fun i => (hp i).hermitian)]
    rfl
  have hi : energy (1 : Square d) = (d:ℝ) := by simp [energy,pair]
  rw [energy_expand,hi,ht,hh,score,value]
  field_simp
  ring

theorem direction_square {A : Table V d} (hp : ∀ i, IsProjection (A i))
    (hr : totalRank A = totalRank P) (hg : 0 < totalRank P) (hd : 0 < d)
    (hc : IsProjection R) (hm : R.rank = 1) (z : ℝ) :
    2*z*(pair (mass A) R-score P) ≤ (totalRank P:ℝ)*(value P A-score P)+z^2 := by
  have hi : pair R 1 = 1 := by
    rw [pair,hc.hermitian,Matrix.mul_one,hc.trace_eq_rank,hm]
    simp
  have hn := energy_nonneg (mass A+(-score P) • (1 : Square d)+(-z) • R)
  rw [energy_expand,center_energy hp hr hg hd,pair_comm _ R,pair_add,pair_smul,hi,
    pair_comm R,projection_energy hc,hm,Nat.cast_one] at hn
  linarith

end BoundaryDomains.Bounds.Flow
