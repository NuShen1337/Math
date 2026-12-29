import Statement.Inverse.Shortening.GateData
import Statement.Inverse.GraphScore.LightData
import Theoretical.Inverse.TestGraphs.ReferenceSigns
import Theoretical.Inverse.Programs.ProgramPrice

/-! # Preserving a unit coefficient on each missing data direction -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {L : J → Row V}

open Program

theorem paid_columns (B a c x n r m q : ℕ) (hb : 11*r ≤ B)
    (hx : x+n ≤ q*m + r*c) :
    B*a + 11*x + 11*n + (B - 11*r)*c ≤ (B*(a+c) + q*(11*m)) := by
  calc
    _ = B*a + 11*(x+n) + (B - 11*r)*c := by ring
    _ ≤ B*a + 11*(q*m+r*c) + (B - 11*r)*c := by gcongr
    _ = B*a + q*(11*m) + (11*r+(B - 11*r))*c := by ring
    _ = _ := by rw [Nat.add_sub_of_le hb];ring

theorem data_price {I : Type} [Fintype I] [Fintype J] (f : J → Program.Expr V)
    {U : V → Forms.Frame m} {S : Table I (11*m)} {q r : ℕ}
    (h : ∀ j, ∀ X : Table V m, (L j).value X = eval X (f j))
    (hm : 0 < m)
    (he : totalRank S + 11*shortCount L (tuple U) t + r ≤ q * (11*m)) :
    price .complex f m t + (r:ℝ)/(11*m) ≤ (q:ℝ) - score S := by
  have hr : numerator f t (tuple U) = shortCount L (tuple U) t := by
    simp only [shortCount,h,numerator]
  apply le_trans (add_le_add_left (price_le f t (tuple_feasible U)) _)
  rw [hr,score,Nat.cast_mul,Nat.cast_ofNat]
  have hv : (totalRank S:ℝ) + 11*(shortCount L (tuple U) t:ℝ) + r ≤ (q:ℝ)*(11*m) := by
    exact_mod_cast he
  field_simp
  linarith

end BoundaryDomains.Compiler
