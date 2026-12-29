import Paper.Inverse.TracePacking.LiftUpper
import Paper.Inverse.TracePacking.TracialImage

/-! # Exact realization of the vanishing-window endpoint in the fixed tracial product -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Tracial Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
variable {E : V → V → Prop} {w : Ultrafilter ℕ}

theorem product_maximum [Fintype V] (w : Ultrafilter ℕ) (hw : (w : Filter ℕ) ≤ atTop)
    (E : V → V → Prop) :
    IsGreatest (values (fun X : Tracial.Product w => (tau w X).re) E) (soft .complex E) := by
  obtain ⟨X,hx,hv⟩ := packed_witness w hw E
  refine ⟨⟨X,hx,(packed_upper hw hx).antisymm hv⟩,?_⟩
  rintro _ ⟨Y,hy,rfl⟩
  exact packed_upper hw hy

end BoundaryDomains.Free
