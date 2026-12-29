import Theoretical.Foundations.EdgeContexts.ContextRanks

/-! # Recovering both endpoint marginals and the commutation test -/

noncomputable section
namespace BoundaryDomains.Oracular

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
variable {d : ℕ} {F : Coeff} {P : Table (V × W) d}
variable {Q : Table (Cell G H) d}

theorem singleton_action (hq : Fits F (graph G H).Adj 0 Q)
    (ht : totalRank Q = count G * d) (c : Cell G H) (i : Bool) (y : W) :
    singles Q ((point c i).1,y) * Q c =
      if y = (point c i).2 then Q c else 0 := by
  have off (z : W) (h : z ≠ (point c i).2) : singles Q ((point c i).1,z) * Q c = 0 :=
    hq.strictEdge (u:=.inl ((point c i).1,z)) (v:=c) ⟨false,i,rfl,h⟩
  split
  · rename_i hy
    subst y
    have he := congrArg (fun M => M * Q c) (((contexts_full hq).mp ht).1 (point c i).1)
    rw [Matrix.one_mul,Matrix.sum_mul,sum_eq_single (point c i).2] at he
    · exact he
    · exact fun z _ hn => off z hn
    · simp
  exact off _ ‹_›

theorem endpoint_marginal (hq : Fits F (graph G H).Adj 0 Q)
    (ht : totalRank Q = count G * d) (e : Link G) (i : Bool) (y : W) :
    singles Q ((if i then e.val.2 else e.val.1),y) =
      ∑ a : Answer H, if y = (if i then a.val.2 else a.val.1) then joint Q e a else 0 := by
  conv => lhs; rw [← Matrix.mul_one (singles Q _),← ((contexts_full hq).mp ht).2 e,Matrix.mul_sum]
  apply sum_congr rfl
  intro a _
  cases i
  · exact singleton_action hq ht (.inr (e,a)) false y
  · exact singleton_action hq ht (.inr (e,a)) true y

theorem product_marginal (hq : Fits F (graph G H).Adj 0 Q)
    (ht : totalRank Q = count G * d) (e : Link G) (y z : W) :
    singles Q (e.val.1,y) * singles Q (e.val.2,z) =
      ∑ a : Answer H, if (y,z) = a.val then joint Q e a else 0 := by
  have he := endpoint_marginal hq ht e true z
  simp only [↓reduceIte] at he
  rw [he,Matrix.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have hl : singles Q (e.val.1,y) * joint Q e a =
      if y = a.val.1 then joint Q e a else 0 :=
    singleton_action hq ht (.inr (e,a)) false y
  by_cases hz : z = a.val.2
  · simp [hz,hl,Prod.ext_iff]
  · simp [hz,Prod.ext_iff]

theorem link_test (hq : Fits F (graph G H).Adj 0 Q)
    (ht : totalRank Q = count G * d) (e : Link G) (y z : W) :
    Commute (singles Q (e.val.1,y)) (singles Q (e.val.2,z)) ∧
    (¬ H.Adj y z → singles Q (e.val.1,y) * singles Q (e.val.2,z) = 0) := by
  have hp := product_marginal hq ht e y z
  constructor
  · have ha := congrArg Matrix.conjTranspose hp
    have hst (a : Answer H) : (if (y,z) = a.val then joint Q e a else 0)ᴴ =
        if (y,z) = a.val then joint Q e a else 0 := by
      split
      · exact (hq.proj (.inr (e,a))).hermitian
      simp
    simp only [conjTranspose_mul,((vertex_clique hq _).proj _).hermitian,
      conjTranspose_sum,hst] at ha
    exact hp.trans ha.symm
  intro hn
  rw [hp]
  refine sum_eq_zero fun a _ => ite_eq_right fun h => hn ?_
  have he : H.Adj (y,z).1 (y,z).2 := h.symm ▸ a.property
  exact he

theorem read_measurement (hq : Fits F (graph G H).Adj 0 Q)
    (ht : totalRank Q = count G * d) : Map F G H (singles Q) := by
  have hr (x x' : V) (he : G.Adj x x') (y z : W) :
      Commute (singles Q (x,y)) (singles Q (x',z)) ∧
      (¬ H.Adj y z → singles Q (x,y) * singles Q (x',z) = 0) := by
    have hne := (Fintype.equivFin V).injective.ne he.ne
    rcases lt_or_gt_of_ne hne with h|h
    · exact link_test hq ht ⟨(x,x'),he,h⟩ y z
    obtain ⟨hc,hn⟩ := link_test hq ht ⟨(x',x),he.symm,h⟩ z y
    exact ⟨hc.symm,fun hh => hc.eq.symm.trans (hn (fun a => hh a.symm))⟩
  exact ⟨⟨fun x y => hq.proj (.inl (x,y)),fun x y => hq.coeff (.inl (x,y)),
    ((contexts_full hq).mp ht).1,fun x => (vertex_clique hq x).orth,
    fun x x' he y z => (hr x x' he y z).2⟩,fun x x' he y z => (hr x x' he y z).1⟩

end BoundaryDomains.Oracular
