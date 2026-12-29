import Theoretical.Bounds.PortTests.PortLift

/-! # Hard columns and the degree of a distance test -/

noncomputable section
namespace BoundaryDomains.Bounds.Port

open Finset Filter Topology
open scoped Classical ComplexOrder

open Worst Bridge
variable {V : Type} {r : ℕ} {G : Test V 2 21} {H : Test (V × Fin r) (2*r) (2*r-1+20)}

theorem hard_columns (h : lifts G H) (u : V × Fin r) :
    ((H.adj u).filter fun v => H.fixed u v = true).card + 1 =
      (hardSet G u.1).card * r := by
  have he : insert u ((H.adj u).filter fun v => H.fixed u v = true) =
      hardSet G u.1 ×ˢ (univ : Finset (Fin r)) := by
    ext v
    simp only [mem_insert,mem_filter,test_iff h,is_hard h,mem_product,mem_univ,and_true,hard_iff]
    by_cases ht : v = u
    · simp [ht]
    rw [eq_comm (a := u.1)]
    tauto
  have hn : u ∉ (H.adj u).filter fun v => H.fixed u v = true :=
    fun hm => H.loopless _ (mem_filter.mp hm).1
  rw [← card_insert_of_notMem hn,he,card_product,card_univ,Fintype.card_fin]

theorem metric_count {W : Type} {s Δ p : ℕ} {J : Test W s Δ} (x : W × Bridge.Label p) :
    (neighbors J p x).card + 1 = ((J.adj x.1).card + 1) * (2*p) := by
  unfold neighbors
  rw [card_erase_add_one (mem_product.mpr ⟨mem_insert_self _ _,mem_univ _⟩),
    card_product,card_insert_of_notMem (J.loopless _),card_univ]
  simp [Bridge.Label]

theorem port_clique {p : ℕ} (h : lifts G H) (a : V) :
    let L := ({a} : Finset V) ×ˢ (univ : Finset (Fin r))
    let S := L ×ˢ (univ : Finset (Bridge.Label p))
    S.card = 2*p*r ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → y ∈ neighbors H p x ∧ H.fixed x.1 y.1 = true := by
  dsimp only
  constructor
  · simp [card_product,Bridge.Label,mul_comm]
  intro x hx y hy hn
  have he : y.1.1 = x.1.1 :=
    (mem_singleton.mp (mem_product.mp (mem_product.mp hy).1).1).trans
      (mem_singleton.mp (mem_product.mp (mem_product.mp hx).1).1).symm
  refine ⟨?_,(is_hard h).mpr (.inl he.symm)⟩
  simp only [neighbors,mem_erase,mem_product,mem_insert,mem_univ,and_true]
  refine ⟨hn.symm,?_⟩
  by_cases ht : y.1 = x.1
  · exact .inl ht
  exact .inr ((test_iff h).mpr ⟨ht,.inl he⟩)

theorem width_degree {p : ℕ} (h : lifts G H)
    (x : (V × Fin r) × Bridge.Label p) :
    r ≤ ((H.adj x.1).filter fun v => H.fixed x.1 v = true).card + 1 ∧
    2*p*r ≤ (neighbors H p x).card + 1 := by
  have hd : r ≤ ((H.adj x.1).filter fun v => H.fixed x.1 v = true).card + 1 := by
    rw [hard_columns h]
    exact Nat.le_mul_of_pos_left r (card_pos.mpr ⟨_,mem_insert_self _ _⟩)
  refine ⟨hd,?_⟩
  rw [metric_count,Nat.mul_comm (2*p)]
  exact Nat.mul_le_mul_right _ (hd.trans (Nat.add_le_add_right (card_filter_le _ _) 1))

end BoundaryDomains.Bounds.Port
