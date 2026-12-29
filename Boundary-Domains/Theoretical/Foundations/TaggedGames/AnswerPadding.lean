import Statement.Foundations.TaggedGames.TaggedTest

/-! # Zero projections account for all unused answers -/

noncomputable section
namespace BoundaryDomains.Effective

open Finset Filter Topology
open scoped Classical ComplexOrder

open Saturation Reader Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {m n a b p q d e k : ℕ} {G : Arena m n} {A : Arena a p} {B : Arena b q}
  {t s : ℝ}

theorem pad_on_range {f : Fin n → Fin p} {j : Fin p → Fin n}
    (h : Function.LeftInverse f j) (P : Table (Fin p) d) (u : Fin p) :
    padAnswer f j P (j u) = P u := by
  simp [padAnswer,h u]

theorem pad_off_range {f : Fin n → Fin p} {j : Fin p → Fin n}
    (P : Table (Fin p) d) (u : Fin n) (hu : u ∉ Set.range j) : padAnswer f j P u = 0 := by
  exact ite_eq_right fun he => hu ⟨f u,he⟩

theorem pad_clique {f : Fin n → Fin p} {j : Fin p → Fin n}
    {P : Table (Fin p) d} (h : Clique P) : Clique (padAnswer f j P) := by
  constructor
  · intro u
    unfold padAnswer
    split
    · exact h.proj _
    exact ⟨by simp,by simp⟩
  intro u v huv
  unfold padAnswer
  split
  · rename_i hu
    split
    · rename_i hv
      exact h.orth _ _ fun he => huv (hu.symm.trans ((congrArg j he).trans hv))
    rw [mul_zero]
  rw [zero_mul]

theorem pad_total {f : Fin n → Fin p} {j : Fin p → Fin n} (h : Function.LeftInverse f j)
    {P : Table (Fin p) d} (hp : ∑ u, P u = 1) : ∑ u, padAnswer f j P u = 1 := by
  exact (Fintype.sum_of_injective j h.injective P (padAnswer f j P)
    (pad_off_range P) (fun u => (pad_on_range h P u).symm)).symm.trans hp

theorem pad_commute {f : Fin n → Fin p} {j : Fin p → Fin n}
    {P Q : Table (Fin p) d} (h : ∀ i k, Commute (P i) (Q k)) (u v : Fin n) :
    Commute (padAnswer f j P u) (padAnswer f j Q v) := by
  unfold padAnswer
  split
  · split
    · exact h _ _
    exact Commute.zero_right _
  exact Commute.zero_left _

theorem pad_loss {f : Fin n → Fin p} {j : Fin p → Fin n} (h : Function.LeftInverse f j)
    (M : Strategy a p d) (S : Strategy m n d) {i l : Fin a} {x y : Fin m}
    (hx : S x = padAnswer f j (M i)) (hy : S y = padAnswer f j (M l))
    (hr : ∀ u v, G.bad x y (j u) (j v) = A.bad i l u v) :
    G.lossAt S x y = A.lossAt M i l := by
  unfold Arena.lossAt
  congr 1
  symm
  apply Fintype.sum_of_injective j h.injective
  · intro u hu
    apply sum_eq_zero
    intro v _
    simp [Arena.cost,hx,pad_off_range _ u hu]
  intro u
  apply Fintype.sum_of_injective j h.injective
  · intro v hv
    simp [Arena.cost,hy,pad_off_range _ v hv]
  intro v
  simp [Arena.cost,hx,hy,hr,pad_on_range h]

end BoundaryDomains.Effective
