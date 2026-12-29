import Theoretical.Foundations.Tables.Edge
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! # Every scalar table below tolerance one has an independent support -/

noncomputable section
namespace BoundaryDomains.ThreeCNF

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V : Type} [Fintype V]

theorem binary_projection {A : Square 1} (h : IsProjection A) : A = 0 ∨ A = 1 := by
  have he : A 0 0 * A 0 0 = A 0 0 := by
    simpa [Matrix.mul_apply] using congrArg (fun B : Square 1 => B 0 0) h.idem
  have hm : A 0 0 * (A 0 0-1) = 0 := by rw [mul_sub,mul_one,he,sub_self]
  rcases mul_eq_zero.mp hm with hz|ho
  · left
    ext i j
    simpa [Fin.eq_zero i,Fin.eq_zero j] using hz
  · right
    ext i j
    simpa [Matrix.one_apply,Fin.eq_zero i,Fin.eq_zero j] using sub_eq_zero.mp ho

theorem scalar_support {G : SimpleGraph V} {F : Coeff} {P : Table V 1} {z : ℝ}
    (hp : Fits F G.Adj z P) (hz : z < 1) :
    let s := univ.filter (fun i => P i = 1)
    G.IsIndepSet ↑s ∧ score P = s.card := by
  refine ⟨?_,?_⟩
  · intro i hi j hj _ he
    have hr := hp.edge_rank he hz
    rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2,Matrix.rank_one,Fintype.card_fin] at hr
    omega
  · have hu (i : V) : (P i).rank = if P i = 1 then 1 else 0 := by
      rcases binary_projection (hp.proj i) with h|h <;> simp [h]
    simp only [score,totalRank,hu,card_filter,Nat.cast_one,div_one]

end BoundaryDomains.ThreeCNF
