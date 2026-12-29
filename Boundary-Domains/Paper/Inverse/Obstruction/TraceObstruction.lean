import Paper.Inverse.Obstruction.ProfilesGate
import Paper.Inverse.Obstruction.GateGap

/-! # Every strict graph gap produces a finite obstruction -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem list_from_gap [Fintype I] (G : I → I → Prop)
    (h : strict .complex G < soft .complex G) :
    ∃ (k : ℕ) (q : I → Fin (k+1)), 0 < k ∧
      Nonempty (HSModel .complex (gateChecks G (fun v => (q v).val) k)) ∧
      0 < best .complex (gateChecks G (fun v => (q v).val) k) 0 := by
  have hl : Tendsto (fun n : ℕ => (Fintype.card I:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨k,hk,he⟩ := ((eventually_gt_atTop 0).and
    (hl.eventually_lt_const (sub_pos.mpr h))).exists
  obtain ⟨q,hq,hp⟩ := repeated_quota G hk (x:=strict .complex G) (by linarith)
  exact ⟨k,q,hk,pins_have_model G q hp,gate_lower G hk q hq⟩

end BoundaryDomains.RankRing
