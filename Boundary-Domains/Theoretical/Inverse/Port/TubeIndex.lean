import Statement.Inverse.Cubic.ChainGraph

/-! # A path indexed by alternating even and odd sites -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

theorem mark_injective (n : ℕ) : Function.Injective (mark (n:=n)) := by
  rintro (i|i) (j|j) h <;> simp only [mark] at h <;> simp <;> omega

theorem mark_le (i : Site n) : mark i ≤ 2*n := by
  cases i <;> simp only [mark] <;> omega

theorem left_injective (n : ℕ) : Function.Injective (left (n:=n)) := by
  intro i j
  simp [left,evenSite]

theorem right_injective (n : ℕ) : Function.Injective (right (n:=n)) := by
  intro i j
  simp [right,oddSite]

theorem distinct_sides (i j : Fin n) : left i ≠ right j := by
  simp [left,evenSite,right,oddSite]

theorem site_cases (a : Site n) :
    a = port n ∨ (∃ i, a = left i) ∨ ∃ i, a = right i := by
  rcases a with i|i
  · induction i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr (Or.inl ⟨j,rfl⟩)
  · exact Or.inr (Or.inr ⟨i,rfl⟩)

theorem odd_edges (i : Fin n) :
    (chain n).Adj (oddSite i) (evenSite i.castSucc) ∧
    (chain n).Adj (oddSite i) (evenSite i.succ) := by
  refine ⟨Or.inr ?_,Or.inl ?_⟩
  all_goals simp only [oddSite,evenSite,mark,Fin.val_castSucc,Fin.val_succ]
  omega

theorem walk_change {i j : Site n} (p : (chain n).Walk i j) :
    mark j ≤ mark i + p.length ∧ mark i ≤ mark j + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [length_cons]
    change _ ∨ _ at h
    omega

theorem chain_connected (n : ℕ) : (chain n).Connected := by
  have he (i : Fin (n+1)) : (chain n).Reachable (port n) (evenSite i) := by
    induction i using Fin.induction with
    | zero => exact Reachable.rfl
    | succ i ih =>
      exact ih.trans ((odd_edges i).1.symm.reachable.trans (odd_edges i).2.reachable)
  have hh (i : Site n) : (chain n).Reachable (port n) i := by
    cases i with
    | inl a => exact he a
    | inr b => exact (he b.castSucc).trans (odd_edges b).1.symm.reachable
  exact ⟨fun x y => (hh x).symm.trans (hh y)⟩

end BoundaryDomains.Cubic
