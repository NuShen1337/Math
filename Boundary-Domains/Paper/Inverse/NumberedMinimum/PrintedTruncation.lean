import Paper.Inverse.NumberedMinimum.ConstantQuota
import Paper.Inverse.NumberedMinimum.PrintedMinimum

/-! # The strict and limiting values of the printed truncation -/

noncomputable section
namespace BoundaryDomains.CodeGraph

open Program Short Compiler Compiler.SharpCode
open scoped Classical

variable {V J : Type} {A B : Diagram} {d n : ℕ} {z : ℝ}

theorem Diagram.truncated_spec (A : Diagram) (t : ℚ) (ht : 0 ≤ t) :
    let Z := A.truncated t
    strict .complex Z.1.G.Adj - Z.2 = min (strict .complex A.G.Adj) (t:ℝ) ∧
    soft .complex Z.1.G.Adj - Z.2 = min (soft .complex A.G.Adj) (t:ℝ) := by
  let T := constantGraph t
  let Z := (A.addPoints T.2).lowerOf T.1
  obtain ⟨ha,hb⟩ := A.extra_endpoints T.2
  obtain ⟨hc,hd⟩ := constant_spec t ht
  obtain ⟨_,he,hf,_⟩ := (A.addPoints T.2).lower_spec T.1
  change strict .complex Z.1.G.Adj - ↑(Z.2+T.2) = _ ∧ soft .complex Z.1.G.Adj - ↑(Z.2+T.2) = _
  have step (a : ℝ) : (Z.2:ℝ) + min (a + T.2) (T.2 + (t:ℝ)) - ↑(Z.2+T.2) =
      min a (t:ℝ) := by
    rw [Nat.cast_add,add_comm (T.2:ℝ),min_add_add_right]
    ring
  rw [he,hf,ha,hb,hc,hd]
  exact ⟨step _,step _⟩

end BoundaryDomains.CodeGraph
