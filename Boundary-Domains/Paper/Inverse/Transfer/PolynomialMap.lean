import Paper.Inverse.FiniteTrace.SourceFactor
import Paper.Inverse.Transfer.RankTarget

/-! # Evaluating a rational expression inside the fixed factor -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

open Tracial

theorem source_value {w : Filter ℕ} (X : I → Product w) (f : Expr I) :
    ringValue (algebraMap ℂ (Product w)) X f = polynomial X f := by
  induction f with
  | var v => rfl
  | const q => rfl
  | mul f g hf hg => rw [ringValue,polynomial,hf,hg]
  | add f g hf hg => rw [ringValue,polynomial,hf,hg]
  | adj f hf => rw [ringValue,polynomial,hf]

theorem source_transfer {w : Ultrafilter ℕ} (hw : (w:Filter ℕ) ≤ atTop)
    (h : MapsToRank (Product w)) : ModelsTransfer := by
  intro V J _ _ L hm
  obtain ⟨X,hx,he⟩ := (equations_iff L w hw).mp hm
  exact transfer_by_map (algebraMap ℂ (Product w)) h L X hx
    (fun j => (source_value X (L j)).trans (he j))

end BoundaryDomains.RankRing
