import Statement.Inverse.Pullback.SplitData
import Theoretical.Inverse.Pullback.EnergyNorm

/-! # The linear identities for a sum of two conjugations -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

variable {f : Bool → R}

theorem pull_add (f : Bool → R) (A B : R) : pull f (A+B)=pull f A+pull f B := by
  simp only [pull,mul_add,add_mul]
  abel

theorem pull_adj (f : Bool → R) (A : R) : pull f (star A) = star (pull f A) := by
  simp only [pull,star_add,star_mul,star_star,mul_assoc]

theorem pull_zero (f : Bool → R) : pull f 0 = 0 := by
  simp only [pull,mul_zero,zero_mul,add_zero]

theorem pull_scale [Algebra ℂ R] (f : Bool → R) (c : ℂ) (A : R) :
    pull f (c • A) = c • pull f A := by
  simp only [pull,mul_smul_comm,smul_mul_assoc,smul_add]

theorem pull_close (f : Bool → R) (h : D.Close x A B) :
    D.Close (2*x) (pull f A) (pull f B) := by
  rw [two_mul]
  exact ((h.left (star (f false))).right _).add ((h.left (star (f true))).right _)

theorem Acts.bound [Algebra ℂ R] (hf : Acts D f) (m : Metric D) (h : Bound D a A) :
    Bound D (4*a) (pull f A) := by
  have hw (i) := ((hf i).2.mul h).mul (hf i).1
  exact ((hw false).add m (hw true)).mono m (by linarith)

end BoundaryDomains.Controller
