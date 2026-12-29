import Theoretical.Foundations.FiniteTestFormula.WordPrefix
import Theoretical.Foundations.FiniteDecision.PrefixCode

/-! # A scan stops at the first delimiter -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem unit_prefix_true (u v : List Bool) (n i : ℕ) :
    (∀ j ≤ i, (u ++ unitCode n ++ v)[u.length+j]? = some true) ↔ i < n := by
  simp only [unitCode,List.append_assoc]
  constructor
  · intro h
    by_contra! hn
    have he := h n hn
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_right (by simp)] at he
    simp at he
  · intro hi j hj
    have h : j < n := by omega
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa),List.getElem?_replicate,ite_eq_left h]

theorem read_after (u v : List Bool) (n : ℕ) :
    unaryAt (u ++ unitCode n ++ v) u.length = n := by
  have hu : n ≤ (u ++ unitCode n ++ v).length := by
    simp only [List.length_append,unit_length]
    omega
  have eq : (Finset.range (u ++ unitCode n ++ v).length).filter (fun i => i < n) =
      Finset.range n := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  simp only [unaryAt,unit_prefix_true,← Finset.sum_filter,eq,Finset.sum_const,
    Finset.card_range,smul_eq_mul,mul_one]

theorem graph_order : Quick graphInput Graph.n := by
  apply (read_unary (Quick.const 0)).ext
  intro G
  exact read_after [] _ _

theorem input_vars : Quick inversionInput Inversion.vars := by
  apply (read_unary (Quick.const 0)).ext
  intro p
  change unaryAt (inversionCode p) 0 = _
  rw [inversionCode,List.append_assoc]
  exact read_after [] _ _

theorem input_count : Quick inversionInput Inversion.count := by
  apply (read_unary input_vars.succ).ext
  intro p
  change unaryAt (inversionCode p) (p.vars + 1) = _
  rw [← unit_length]
  exact read_after _ _ _

end BoundaryDomains.Bounded
