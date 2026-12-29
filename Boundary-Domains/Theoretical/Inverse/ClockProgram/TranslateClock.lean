import Statement.Inverse.ClockProgram.RegisterFacts
import Theoretical.Inverse.Pullback.EnergyNorm

/-! # Contraction estimates for the averages of unitary variables -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

open RankRing

variable [Algebra ℂ R] {p : ℚ} {M : Local V I J} {k : ℕ} {f : Code V → R}

omit [StarRing R] in
theorem half_eq (A B : R) : half A B = ((1/2:ℝ):ℂ) • (A+B) := by
  simp only [half,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]

theorem Metric.half_adj (h : Metric D) (A B : R) : star (half A B) = half (star A) (star B) := by
  rw [half_eq,h.scalar,star_add,half_eq]

theorem Metric.half_small (h : Metric D) (ha : Bound D 1 A) (hb : Bound D 1 B) :
    Bound D 1 (half A B) := by
  rw [half_eq]
  exact ((ha.add h hb).scale h (1/2)).mono h (by norm_num)

theorem Metric.paired (h : Metric D) {Y : Bool × V → R} (hy : ∀ v, Y v ∈ unitary R) :
    Prepared D (joinPair Y) := by
  intro v
  have he (i) := Unitary.mem_iff.mp (hy (i,v))
  rw [joinPair,h.half_adj]
  refine ⟨h.half_small (.iso _ (he _).1) (.iso _ (he _).1),h.half_small ?_ ?_⟩
  · exact .iso _ (by rw [star_star,(he _).2])
  · exact .iso _ (by rw [star_star,(he _).2])

theorem Prepared.dial_bound (h : Metric D) (g : Prepared D f) :
    Bound D 1 (split f).H :=
  h.half_small (g dial).1 (g dial).2

theorem Metric.dial_adj (h : Metric D) (f : Code V → R) : star (split f).H = (split f).H := by
  change star (half (f dial) (star (f dial)))=_
  rw [h.half_adj,star_star]
  change half _ _ = half _ _
  rw [half,add_comm,half]

end BoundaryDomains.Controller
