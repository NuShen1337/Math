import Theoretical.Foundations.ClauseGraph.ConflictPrinter
import Theoretical.Foundations.FiniteDecision.TermBounds
import Theoretical.Foundations.FiniteDecision.GraphCode
import Theoretical.Foundations.ClauseGraph.LiteralNumbers

/-! # Exact query length and its quadratic bound in the source word length -/

noncomputable section
namespace BoundaryDomains.ThreeCNF

open Effective Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A : Type} {S : Frame A} {p : A → Formula} {i j : A → ℕ}

theorem request_length (z : ℚ) (p : Formula) :
    (queryCode z (request p)).length = 9*p.rows^2 + 3*p.rows + 2*p.rows.size +
      8 + (ratCode z).length := by
  simp only [queryCode,request,List.length_append,unit_length,natural_code,binary_size,
    graph_length,vertices,show Nat.size 0 = 0 by decide,show Nat.size 1 = 1 by decide]
  ring

theorem request_bound (z : ℚ) (p : Formula) :
    let w := (formulaCode p).length
    (queryCode z (request p)).length ≤ 9*w^2 + 5*w + 8 + (ratCode z).length := by
  have hm : p.rows ≤ (formulaCode p).length := by
    rw [formulaCode,List.length_append,unit_length]
    omega
  dsimp only
  rw [request_length]
  have hs := FiniteTest.size_bound p.rows
  have hp := Nat.pow_le_pow_left hm 2
  omega

end BoundaryDomains.ThreeCNF
