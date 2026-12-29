import Paper.Inverse.CostSwitching.IndependentBranch
import Paper.Inverse.CostSwitching.LayerSum
import Paper.Inverse.CostSwitching.ProgramLayers
import Paper.Foundations.Packing.JoinStrict
import Paper.Foundations.Packing.JoinSoft

/-! # The independent branch changes only the rational reading -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock Factor
open scoped Classical

variable {V W U : Type} [Fintype V] [Fintype W] [Fintype U]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k M : ℕ}

theorem complementary_branch (h : CostLayer L G q 4 u) (h₂ : 2 ≤ u) (h₃ : u < 3) :
    let M := q-4
    let R := graphJoin G (Clip.isolated M)
    (∀ d : ℕ, 0 < d → optimum .rational R.Adj d 0 = M) ∧
      strict .complex R.Adj = M+4-u ∧ soft .complex R.Adj = M+4 := by
  have hq := h.cap_room h₂
  have hM : 0 < q-4 := by omega
  have hv : ((q-4:ℕ):ℝ) = (q:ℝ)-4 := by
    rw [Nat.cast_sub hq.le]
    norm_num
  dsimp only
  refine ⟨fun d hd => independent_branch hM (by linarith [h.rat]) hd,?_,?_⟩
  · rw [strict_join,h.analytic,(Clip.isolated_endpoints _ _).1,
      max_eq_left (by linarith)]
    linarith
  · rw [soft_join,h.soft_value,(Clip.isolated_endpoints _ _).2,
      max_eq_left (by linarith)]
    linarith

end BoundaryDomains.Joint
