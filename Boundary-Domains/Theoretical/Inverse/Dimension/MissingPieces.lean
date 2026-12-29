import Theoretical.Inverse.Dimension.BalancePiece

/-! # Allocating the missing mass inside the common orthogonal complement -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

variable [Fintype I] {F G : I → R}

theorem Scale.restore (D : Scale R) (h : Family F) (hg : ∀ i, IsStarProjection (G i))
    (ht : ∑ i, (D.tr (F i) + D.tr (G i)) = 1) :
    ∃ L : I → R, Family L ∧ (∀ i, L i * F i = F i) ∧
      (∀ i, D.tr (L i)=D.tr (F i) + D.tr (G i)) ∧ ∑ i, L i = 1 := by
  let P := ∑ i, F i
  have hp : IsStarProjection P := h.total _
  obtain ⟨T,ha,hb⟩ := D.below univ G hg hp.one_sub (by
    rw [sum_add_distrib] at ht
    rw [map_sub,D.unit]
    unfold P
    rw [map_sum]
    linarith)
  have he : Family T := ⟨fun i => (ha i (mem_univ _)).1,
    fun i j => hb _ (mem_univ i) _ (mem_univ j)⟩
  have hd : ∀ i j, F i*T j=0 := fun i j =>
    kill (flip hp (h.proj _) (h.select _ (mem_univ _))) (ha _ (mem_univ j)).2.1
      hp.mul_one_sub_self
  let L := fun i => F i + T i
  have hl : Family L := by
    refine ⟨fun i => (h.proj i).add (he.proj i) (hd i i),fun i j hij => ?_⟩
    unfold L
    rw [add_mul,mul_add,mul_add,h.disj _ _ hij,he.disj _ _ hij,hd,
      rev (h.proj _) (he.proj _) (hd j i),add_zero,add_zero]
  have hm : ∀ i, D.tr (L i)=D.tr (F i)+D.tr (G i) := by
    intro i
    unfold L
    rw [map_add,(ha i (mem_univ _)).2.2]
  refine ⟨L,hl,?_,hm,hl.full D _ (by simp_rw [hm]; exact ht)⟩
  intro i
  unfold L
  rw [add_mul,sq (h.proj i),rev (h.proj _) (he.proj _) (hd i i),add_zero]

end BoundaryDomains.Free
