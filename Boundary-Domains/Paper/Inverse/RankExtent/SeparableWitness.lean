import Paper.Inverse.Separable.SeparableTransfer
import Paper.Inverse.Transfer.SeparationWitness

/-! # A separable subfactor of the fixed source with no rank map -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} [Fintype I] [Fintype J] {D : Tower}

open Tracial RootTable

theorem separable_obstruction {w : Ultrafilter ℕ} (hw : (w:Filter ℕ) ≤ atTop) :
    ∃ (_ : StarModule ℂ (Product w)) (B : StarSubalgebra ℂ (Product w)),
      FiniteFactor (fun Z : B => tau w Z.val) ∧ TwoSeparable (fun Z : B => tau w Z.val) ∧
      Nonempty (MatrixEmbedding (fun Z : B => tau w Z.val)) ∧ ¬MapsToRank B := by
  obtain ⟨X,hx,he⟩ := (equations_iff firstProgram w hw).mp first_hs
  have F := fixed_factor w hw
  let sm : StarModule ℂ (Product w) := ⟨F.star_scale⟩
  obtain ⟨B,hb,hf,hs⟩ := generated_factor F (flag_seed w hw) (Set.countable_range X)
  have hi : Function.Injective B.subtype.toAlgHom := fun _ _ he => Subtype.ext he
  have ht := source_embedding (R:=B) hw B.subtype.toAlgHom hi (fun _ => rfl)
  refine ⟨sm,B,hf,hs,ht,?_⟩
  intro hm
  exact first_no_rank (subsolution B X hx (fun i => hb (Set.mem_range_self i)) firstProgram
    (fun j => (source_value X _).trans (he j)) hm)

end BoundaryDomains.RankRing
