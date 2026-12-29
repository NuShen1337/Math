import Paper.Inverse.Separable.SeparableImage
import Paper.Inverse.Separable.GeneratedFactor
import Paper.Inverse.Separable.TraceContinuum

/-! # Passing from a separable factor assertion to simultaneous rank models -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

open Tracial

theorem separable_transfer {w : Ultrafilter ℕ} (hw : (w:Filter ℕ) ≤ atTop)
    (h : SeparableFactors) : ModelsTransfer := by
  intro V J _ _ L hm
  obtain ⟨X,hx,he⟩ := (equations_iff L w hw).mp hm
  have F := fixed_factor w hw
  let _ : StarModule ℂ (Product w) := ⟨F.star_scale⟩
  obtain ⟨B,hb,hf,hs⟩ := generated_factor F (flag_seed w hw) (Set.countable_range X)
  have hi : Function.Injective B.subtype.toAlgHom := fun _ _ he => Subtype.ext he
  have ht := source_embedding (R:=B) hw B.subtype.toAlgHom hi (fun _ => rfl)
  exact subsolution B X hx (fun i => hb (Set.mem_range_self i)) L
    (fun j => (source_value X _).trans (he j)) (h B _ hf hs ht)

end BoundaryDomains.RankRing
