import Statement.Inverse.EffectiveCubic.MatchingSearch
import Theoretical.Inverse.Matching.MatchPerfect

/-! # Finding the first available index and locating a paired endpoint -/

namespace BoundaryDomains.CodeGraph

open Cubic Finset

variable {n : ℕ} {M : Pairs n} {i : Fin n}

theorem firstFin_spec (hn : 0 < n) (p : Fin n → Prop) [DecidablePred p]
    (hp : ∃ i, p i) : p (firstFin hn p) := by
  unfold firstFin
  generalize h : (List.finRange n).find? (fun i => decide (p i)) = x
  cases x with
  | some i => exact of_decide_eq_true (List.find?_some (p:=fun a => decide (p a)) h)
  | none =>
    obtain ⟨i,hi⟩ := hp
    exact False.elim (List.find?_eq_none.mp h i (by simp) (decide_eq_true hi))

theorem first_unused (hn : 0 < n) (f : Fin n × Fin n → Fin n)
    (hc : M.card < n) : firstFin hn (· ∉ M.image f) ∉ M.image f := by
  exact firstFin_spec hn _ (missing_side hc f)

theorem first_mate (hn : 0 < n) (hi : i ∈ M.image Prod.fst) :
    (i,firstFin hn fun j => (i,j) ∈ M) ∈ M := by
  apply firstFin_spec hn (fun j => (i,j) ∈ M)
  obtain ⟨⟨a,b⟩,he,ha⟩ := mem_image.mp hi
  change a = i at ha
  exact ⟨b,ha ▸ he⟩

end BoundaryDomains.CodeGraph
