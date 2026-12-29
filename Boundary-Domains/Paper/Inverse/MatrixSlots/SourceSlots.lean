import Theoretical.Inverse.MatrixSlots.SlotWitness
import Paper.Inverse.MatrixSlots.ModelLift
import Theoretical.Inverse.Obstruction.SignEval

/-! # All errors but the edge products vanish identically -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem gate_model [Fintype I] (G : I → I → Prop) (q : I → ℕ) (hl : ∀ v, q v ≤ k)
    {w : Filter ℕ} [w.NeBot] {D : ℕ → ℕ} (hd : ∀ᶠ n in w, 0 < D n)
    (P : ∀ n, Table I (D n)) (hp : ∀ n v, IsProjection (P n v) ∧ q v*D n ≤ k*(P n v).rank)
    (he : ∀ u v, G u v → Tendsto (fun n => hsSquare (P n u * P n v)) w (𝓝 0)) :
    Nonempty (HSModel .complex (gateChecks G q k)) := by
  choose T ht hv hs hx hy using fun n => install_slots q hl (P n) (hp n)
  apply model_from_filter _ hd T ht
  rintro ⟨v,(_|⟨i,j⟩|⟨i,j⟩|u)⟩
  · simp only [gateChecks,sign_test,hs,sub_self]
    simp [hsSquare]
  · simp only [gateChecks,zone_test,hx,sub_self,Matrix.zero_apply]
    simp [hsSquare]
  · simp only [gateChecks,range_test,hv,hy,sub_self,Matrix.zero_apply]
    simp [hsSquare]
  · by_cases h : G u v
    · simpa only [gateChecks,edge_test,hv,h,↓reduceIte] using he u v h
    · simp only [gateChecks,edge_test,h,↓reduceIte]
      simp [hsSquare]

end BoundaryDomains.RankRing
