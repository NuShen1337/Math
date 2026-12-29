import Theoretical.Inverse.FieldBalance.LiftRemainder
import Paper.Inverse.Repair.PartitionChoice
import Theoretical.Inverse.CostGraph.Restriction

/-! # One common lift preserves the assignment problem and all original ranks -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

open Factor

variable {R K : Type}

theorem layout_bundle {D : Layout R K} {T : Table (Site R K) (11*m)}
    (h : Fits F D.edge 0 T) :
    Nonempty (FieldBundle F D (fun i => amplify (copies F) (T i)) (m*copies F)) := by
  choose Q Z hr ho hf hb using fun k => frame_bundle (Layout.frame_fits h k)
  choose Y hy he using fun r q =>
    strict_repair (Layout.label_fits (h.amplified (copies F)) (.inr (r,q))) (.inl (false,false))
  exact ⟨⟨⟨Q,Y⟩,Z,⟨hr,hy⟩,ho,hf,he,hb⟩⟩

theorem input_at_order {P : Table (Node L) (11*m)} {X : Table J (11*m)}
    (h : Fits F (sharpEdge L) 0 (Sum.elim P X)) (hd : 11*m*copies F = d) :
    ∃ (T : Table (Node L) d) (W : Table J d),
      Fits F (sharpEdge L) 0 (Sum.elim T W) ∧
      Nonempty (FieldBundle F (setup L).layout T (m*copies F)) ∧
      (∀ i, (T i).rank = (P i).rank*copies F) ∧
      ∀ j, (W j).rank = (X j).rank*copies F := by
  subst d
  have hb := layout_bundle (layout_fits (sharp_control h))
  let k := copies F
  refine ⟨fun i => amplify k (P i),fun j => amplify k (X j),?_,hb,
    fun i => amplify_rank k (h.proj (.inl i)),fun j => amplify_rank k (h.proj (.inr j))⟩
  have he : Sum.elim (fun i => amplify k (P i)) (fun j => amplify k (X j)) =
      fun i => amplify k (Sum.elim P X i) := by funext i;cases i <;> rfl
  rw [he]
  exact h.amplified k

end BoundaryDomains.Compiler
