import Statement.Foundations.ClauseGraph.ShortClauses
import Mathlib.Data.List.OfFn

/-! # Padding preserves the satisfying assignments, even for the empty conjunction -/

noncomputable section
namespace BoundaryDomains.ThreeCNF

open Finset Filter Topology
open scoped Classical ComplexOrder

open FiniteTest

theorem expands_iff (c : ShortClause) (a : List Bool → Bool) :
    (∀ r ∈ expandClause c, ∃ j : Fin 3, a (r j).1 = (r j).2) ↔
      ∃ l ∈ literals c, a l.1 = l.2 := by
  cases c <;> simp [expandClause,literals,triple,Fin.exists_fin_succ]

theorem triple_entry (l : List Triple) (c : Fin l.length) (j : Fin 3) :
    (fromTriples l).entry (place c j) = l.get c j := by
  change l.get (finProdFinEquiv.symm (finProdFinEquiv (c,j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (c,j))).2 = _
  rw [Equiv.symm_apply_apply]

theorem triple_iff (l : List Triple) :
    satisfiable (fromTriples l) ↔
      ∃ a : List Bool → Bool, ∀ r ∈ l, ∃ j : Fin 3, a (r j).1 = (r j).2 := by
  refine exists_congr (fun a => ⟨?_,?_⟩)
  · intro h r hr
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
    obtain ⟨j,hj⟩ := h i
    exact ⟨j,by rwa [triple_entry] at hj⟩
  · intro h c
    obtain ⟨j,hj⟩ := h (l.get c) (List.get_mem _ _)
    exact ⟨j,by rwa [triple_entry l c j]⟩

theorem pad_iff (p : List ShortClause) : satisfiable (pad p) ↔ shortSAT p := by
  rw [pad,triple_iff,shortSAT]
  refine exists_congr (fun a => ⟨?_,?_⟩)
  · intro h c hc
    exact (expands_iff c a).mp fun r hr => h r (List.mem_flatMap.mpr ⟨c,hc,hr⟩)
  · intro h r hr
    obtain ⟨c,hc,he⟩ := List.mem_flatMap.mp hr
    exact (expands_iff c a).mpr (h c hc) r he

theorem padded_count (p : List ShortClause) :
    p.length ≤ (pad p).rows ∧ (pad p).rows ≤ 2*p.length := by
  change p.length ≤ (p.flatMap expandClause).length ∧ (p.flatMap expandClause).length ≤ _
  induction p with
  | nil => simp
  | cons c p ih =>
    cases c <;> simp only [List.length_cons,List.flatMap_cons,List.length_append,
      expandClause,List.length_nil] <;> omega

theorem triple_list (l : List Triple) :
    List.ofFn (fromTriples l).entry = l.flatMap List.ofFn := by
  let f : Fin (l.length*3) → Literal := (fromTriples l).entry
  change List.ofFn f = _
  rw [List.ofFn_mul]
  have he (c : Fin l.length) (j : Fin 3) (h : c.val*3+j.val < l.length*3) :
      f ⟨c.val*3+j.val,h⟩ = l.get c j := by
    unfold f
    rw [← triple_entry]
    congr 1
    apply Fin.ext
    change c.val * 3 + j.val = j.val + 3 * c.val
    omega
  have hg : l.flatMap List.ofFn = (List.ofFn (List.ofFn ∘ l.get)).flatten := by
    rw [List.flatMap_def,← List.map_ofFn,List.ofFn_get]
  rw [hg]
  congr 1
  apply congrArg List.ofFn
  funext c
  apply congrArg List.ofFn
  funext j
  apply he

end BoundaryDomains.ThreeCNF
