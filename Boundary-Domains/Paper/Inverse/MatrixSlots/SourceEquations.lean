import Paper.Inverse.MatrixSlots.SourceSlots
import Paper.Inverse.MatrixSlots.FiberLift

/-! # The rational list has arbitrarily accurate normalized HS models -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

open Tracial

theorem lifted_model [Fintype I] {w : Ultrafilter ℕ} (hw : (w : Filter ℕ) ≤ atTop)
    (G : I → I → Prop) (P : I → Product w)
    (hp : ∀ v, star (P v)=P v ∧ P v*P v=P v) (hg : ∀ u v, G u v → P u*P v=0)
    (q : I → ℕ) (hk : 0 < k) (hl : ∀ v, q v ≤ k) (he : ∀ v, (q v:ℝ)/k ≤ (tau w (P v)).re) :
    Nonempty (HSModel .complex (gateChecks G q k)) := by
  choose A ha hm using fun v => reserved_lift hw (hp v).1 (hp v).2 hk (hl v) (he v)
  apply gate_model G q hl (w:=(w:Filter ℕ)) (D:=id)
    ((eventually_gt_atTop 0).filter_mono hw) (fun n v => (A v).val n) (fun n v => hm v n)
  intro u v huv
  have h : quotient w (A u * A v) = 0 := by rw [map_mul,ha,ha,hg u v huv]
  exact (quotient_zero (ω:=(w:Filter ℕ)) (A u * A v)).mp h

end BoundaryDomains.RankRing
