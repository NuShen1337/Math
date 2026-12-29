import Theoretical.Inverse.Transfer.SelectRank

/-! # A sequence of finite models chosen on the common filter -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem quotient_model [Fintype J] {D : Tower} {X : I → D.Space}
    (hx : ∀ v, X v ∈ unitary D.Space) (L : J → Expr I)
    (he : ∀ j, ringValue (scalars D) X (L j) = 0) :
    Nonempty (RankModel .complex L) := by
  obtain ⟨T,ht,hv⟩ := unitary_rows hx L he
  obtain ⟨u,_,hp,hu⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have h := rank_limit_zero (D:=D) L T hv
  choose i hi using fun n => (h.eventually (gt_mem_nhds (hp n))).exists
  refine ⟨⟨fun n => D.ord (i n),fun n => D.pos _,fun n => T (i n),fun n => ht _,?_⟩⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => by unfold rankCost; positivity) (fun n => (hi n).le)

end BoundaryDomains.RankRing
