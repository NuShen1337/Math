import Paper.Inverse.Recovery.SharpRecovery
import Paper.Inverse.GraphScore.SquarePrice
import Paper.Inverse.Programs.CostEndpoints
import Theoretical.Inverse.GraphScore.SimpleEdges

/-! # One finite simple graph for the original polynomial list -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

open Short Program

variable [Fintype J] (f : J → Expr V)

theorem compiler_factor : 1 ≤ factor f * 2^107 := by
  exact one_le_mul_of_one_le_of_one_le (factor_one f) (by norm_num)

theorem compile_complex [IndexOrder J]
    (p : Fin (rows f).length → Row (Wires f))
    (h : ∀ j, ∀ X : Table (Wires f) m, (p j).value X = eval X (shorten f j))
    (hm : 0 < m) (hz : 0 ≤ z) (ht : z ≤ 1/2^102) :
    price .complex f m (factor f * 2^107 * z) ≤
        (quota p (2^240):ℝ) - optimum .complex (sharpGraph p (2^240)) (11*m) z ∧
    (quota p (2^240):ℝ) - optimum .complex (sharpGraph p (2^240)) (11*m) z ≤
        price .complex f m (z / (factor f * 2^107)) := by
  obtain ⟨ha,hb⟩ := sharp_comparison (shorten f) h hm hz ht
  rw [mul_assoc]
  have hf := zero_lt_one.trans_le (factor_one f)
  have hx : factor f * (z / (factor f * 2^107)) ≤ z := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have hc : 1 ≤ (2:ℝ)^107 := by norm_num
    rw [mul_comm (factor f) z,← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hc
  exact ⟨(read_price f .complex m _ (by positivity)).trans ha,
    hb.trans ((price_antitone .complex _ _ (by positivity) hx).trans
      (build_price f m _ (by positivity)))⟩

theorem compiled_endpoints :
    ∃ p : Fin (rows f).length → Row (Wires f), ∃ H : SimpleGraph (Sharp p (2^240)),
      (∀ m, 0 < m → (quota p (2^240):ℝ) - optimum .complex H.Adj (11*m) 0 =
        price .complex f m 0) ∧
      (quota p (2^240):ℝ) - strict .complex H.Adj = best .complex f 0 ∧
      (quota p (2^240):ℝ) - soft .complex H.Adj = limiting .complex f ∧
      soft .complex H.Adj - strict .complex H.Adj =
        best .complex f 0 - limiting .complex f := by
  obtain ⟨p,hp⟩ := short_rows f
  obtain ⟨H,he⟩ := sharp_simple p (2^240)
  refine ⟨p,H,cost_endpoints (by decide) (zero_lt_one.trans_le (compiler_factor f))
    (by norm_num : (0:ℝ) < 1/2^102) ?_⟩
  intro m hm z hz ht
  rw [he]
  exact compile_complex f p (fun j => hp j) hm hz ht

end BoundaryDomains.Compiler
