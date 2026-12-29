import Statement.Foundations.EdgeContexts.EdgeAnswers
import Theoretical.Foundations.Reader.CliqueRank

/-! # The full score forces each context separately to be a measurement -/

noncomputable section
namespace BoundaryDomains.Oracular

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
variable {d : ℕ} {F : Coeff} {P : Table (V × W) d}
variable {Q : Table (Cell G H) d}

omit [Fintype W] in
theorem vertex_clique (hq : Fits F (graph G H).Adj 0 Q) (x : V) :
    Reader.Clique (fun y => singles Q (x,y)) :=
  Reader.from_edges hq (fun y => .inl (x,y)) (fun _ _ h => ⟨false,false,rfl,h⟩)

omit [Fintype W] in
theorem link_clique (hq : Fits F (graph G H).Adj 0 Q) (e : Link G) :
    Reader.Clique (joint Q e) := by
  apply Reader.from_edges hq (fun a => .inr (e,a))
  intro a b h
  by_cases hl : a.val.1 = b.val.1
  · exact ⟨true,true,rfl,fun hr => h (Subtype.ext (Prod.ext hl hr))⟩
  exact ⟨false,false,rfl,hl⟩

theorem clique_count {I : Type*} [Fintype I] {T : Table I d} (ht : Reader.Clique T) :
    totalRank T ≤ d := by
  rw [← ht.rank_total]
  exact (rank_le_card_height _).trans_eq (Fintype.card_fin _)

theorem split_count (Q : Table (Cell G H) d) : totalRank Q =
    (∑ x : V, totalRank (fun y => singles Q (x,y))) +
    (∑ e : Link G, totalRank (joint Q e)) := by
  rw [totalRank,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  rfl

theorem upper_count (hq : Fits F (graph G H).Adj 0 Q) :
    totalRank Q ≤ count G * d := by
  rw [split_count,count,add_mul]
  apply Nat.add_le_add
  · simpa using sum_le_sum (s:=univ) (fun x _ => clique_count (vertex_clique hq x))
  · simpa using sum_le_sum (s:=univ) (fun e _ => clique_count (link_clique hq e))

theorem full_family {I J : Type*} [Fintype I] [Fintype J] {X : I → Table J d}
    (hx : ∀ i, Reader.Clique (X i)) :
    (∑ i, totalRank (X i)) = Fintype.card I * d ↔ ∀ i, ∑ j, X i j = 1 := by
  constructor
  · intro h i
    apply (hx i).full_iff.mp
    by_contra he
    have hlt := sum_lt_sum (s:=univ) (fun i _ => clique_count (hx i))
      ⟨i,mem_univ _,lt_of_le_of_ne (clique_count (hx i)) he⟩
    rw [h,sum_const,card_univ,smul_eq_mul] at hlt
    exact lt_irrefl _ hlt
  intro h
  simp [fun i => (hx i).full_iff.mpr (h i)]

theorem contexts_full (hq : Fits F (graph G H).Adj 0 Q) :
    totalRank Q = count G * d ↔
      (∀ x, ∑ y, singles Q (x,y) = 1) ∧ (∀ e, ∑ a, joint Q e a = 1) := by
  rw [split_count,count,add_mul,← full_family (X:=fun x y => singles Q (x,y)) (vertex_clique hq),
    ← full_family (X:=joint Q) (link_clique hq)]
  have hv : (∑ x, totalRank (fun y => singles Q (x,y))) ≤ Fintype.card V * d := by
    simpa using sum_le_sum (s:=univ) (fun x _ => clique_count (vertex_clique hq x))
  have he : (∑ e, totalRank (joint Q e)) ≤ Fintype.card (Link G) * d := by
    simpa using sum_le_sum (s:=univ) (fun e _ => clique_count (link_clique hq e))
  omega

end BoundaryDomains.Oracular
