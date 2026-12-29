import Theoretical.Inverse.RateWriter.ShiftOutput
import Theoretical.Inverse.RateWriter.LayerValues

/-! # Placing all rows on one physical space -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem emit_rows (F : Coeff) (hr : 0 ≤ r) (hr' : r ≤ 1) (h k n : ℕ) :
    ∃ X : Table (Wire h) (8*(radix h)^n), Feasible F X ∧
      (∀ i, read X i = display (layer h k r n i)) ∧
      ∀ i s, eval X (test i s) = 0 := by
  let v := layer h k r n
  choose Y hY hd he using fun i => realize_row F (v i)
    (fun j => level_bounds hr hr' _ _ _ _)
  let X : Table (Wire h) (8*(radix h)^n) := fun u => Y u.1 u.2
  have hs (i) : read X i = display (v i) := hd i
  refine ⟨X,fun u => hY u.1 u.2,hs,fun i => stage_zero i ?_⟩
  have h₁ : v i.castSucc ∘ high = fun _ => 1 := funext (fun j => layer_high i j)
  have h₂ : v i.castSucc ∘ low = v i.succ := funext (fun j => layer_low i j)
  unfold residual
  dsimp only
  rw [hs,hs,show row X i.castSucc = Y i.castSucc by rfl,he,h₁,h₂,display_one,sub_self]

end BoundaryDomains.Rates
