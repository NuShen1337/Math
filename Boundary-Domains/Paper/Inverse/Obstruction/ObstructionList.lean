import Paper.Inverse.MatrixSlots.SourceReading
import Paper.Inverse.MatrixSlots.SourceEquations
import Paper.Inverse.Obstruction.TableCharge

/-! # The finite obstruction and the bound in every physical order -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

open Tracial

theorem finite_obstruction [Fintype I] {w : Ultrafilter ℕ} (hw : (w : Filter ℕ) ≤ atTop)
    (G : I → I → Prop) (P : I → Product w)
    (hp : ∀ v, star (P v)=P v ∧ P v*P v=P v) (hg : ∀ u v, G u v → P u*P v=0)
    (q : I → ℕ) (hk : 0 < k) (he : ∀ v, (q v:ℝ)/k ≤ (tau w (P v)).re) :
    Nonempty (HSModel .complex (gateChecks G q k)) ∧
      ∀ d : ℕ, 0 < d → ∀ Δ : ℕ,
        (∑ v, (q v:ℝ)/k) - (1+Δ:ℝ)*price .complex (gateChecks G q k) d 0 ≤
          optimum .complex G d 0 := by
  have hl (v : I) := quota_le hw (hp v).1 (hp v).2 hk (he v)
  refine ⟨lifted_model hw G P hp hg q hk hl he,fun d hd Δ => ?_⟩
  apply le_trans _ (price_bound G q hk hl hd)
  exact sub_le_sub_left (le_mul_of_one_le_left (price_nonneg _ _ _ _) (by simp)) _

end BoundaryDomains.RankRing
