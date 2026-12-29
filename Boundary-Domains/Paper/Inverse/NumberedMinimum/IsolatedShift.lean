import Theoretical.Inverse.NumberedMinimum.PairingWords
import Paper.Inverse.Continuity.LightModels
import Paper.Inverse.ThresholdWriter.FreeQuota

/-! # Adding a computed number of isolated vertices -/

noncomputable section
namespace BoundaryDomains.CodeGraph

open Program Short Compiler Compiler.SharpCode
open scoped Classical

variable {V J : Type} {A B : Diagram} {d n : ℕ} {z : ℝ}

theorem Diagram.extra_order (A : Diagram) (n : ℕ) (hd : 0 < d) (hz : 0 ≤ z) :
    optimum .complex (A.addPoints n).G.Adj d z = optimum .complex A.G.Adj d z + n :=
  (addPoints_value A n .complex d z).trans (Minimum.extra_vertices A.G n hd hz)

theorem Diagram.extra_endpoints (A : Diagram) (n : ℕ) :
    strict .complex (A.addPoints n).G.Adj = strict .complex A.G.Adj + n ∧
    soft .complex (A.addPoints n).G.Adj = soft .complex A.G.Adj + n := by
  obtain ⟨ha,hb⟩ := same_endpoints (addPoints_value A n .complex)
  obtain ⟨hc,hd⟩ := Minimum.extra_endpoints A.G n
  exact ⟨ha.trans hc,hb.trans hd⟩

end BoundaryDomains.CodeGraph
