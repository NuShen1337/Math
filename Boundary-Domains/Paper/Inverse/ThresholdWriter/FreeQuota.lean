import Paper.Inverse.ThresholdWriter.SameWriter
import Theoretical.Foundations.Clipping.IndependentValues
import Theoretical.Foundations.Clipping.UnionWindows
import Theoretical.Foundations.Tables.Edge

/-! # Adding a known integer to the physical and limiting scores -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

open Clip

theorem extra_vertices [Fintype V] (G : SimpleGraph V) (n : ℕ) (hd : 0 < d) (hz : 0 ≤ z) :
    optimum .complex (G ⊕g isolated n).Adj d z = optimum .complex G.Adj d z + n := by
  rw [optimum_add _ _ _ _ hz]
  have h : optimum .complex (isolated n).Adj d z = n := by
    change optimum .complex (fun _ _ : Fin n => False) d z = n
    rw [edgeless _ hd hz,Fintype.card_fin]
  rw [h]

theorem extra_endpoints [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    strict .complex (G ⊕g isolated n).Adj = strict .complex G.Adj + n ∧
    soft .complex (G ⊕g isolated n).Adj = soft .complex G.Adj + n := by
  rw [strict_add,soft_add,(isolated_endpoints n .complex).1,(isolated_endpoints n .complex).2]
  exact ⟨rfl,rfl⟩

end BoundaryDomains.Minimum
