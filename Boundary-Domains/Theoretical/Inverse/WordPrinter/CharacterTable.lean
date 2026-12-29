import Theoretical.Inverse.WordPrinter.OneLetter

/-! # Dispatch on the symbol in the selected column -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {W : ℕ → List Action}

theorem table_for (hw : Computable W) (xs : List Action) (hd : xs.Nodup) :
    ∃ p, ∀ (s : File) (y : Action), (W (s 0))[s 2]?=some y →
      ∃ t n, Exec p s t n (if y∈xs then letters y else []) ∧ Keeps 3 s t := by
  induction xs with
  | nil =>
    refine ⟨bump 3,fun s y _ => ?_⟩
    obtain ⟨n,hn⟩ := up s 3
    exact ⟨_,n,by simpa using hn,(Keeps.refl _ _).written le_rfl _⟩
  | cons x xs ih =>
    obtain ⟨hx,hd⟩ := List.nodup_cons.mp hd
    obtain ⟨p,hp⟩ := one_letter hw x
    obtain ⟨q,hq⟩ := ih hd
    refine ⟨.seq p q,fun s y hy => ?_⟩
    obtain ⟨v,m,hv,hk⟩ := hp _ _ hy
    obtain ⟨t,n,ht,hl⟩ := hq v y (by rw [hk 0 (by decide),hk 2 (by decide)]; exact hy)
    refine ⟨t,m+n,?_,hk.trans hl⟩
    by_cases he : y=x
    · subst y
      simpa [hx] using hv.seq ht
    simpa [he] using hv.seq ht

theorem table (hw : Computable W) :
    ∃ p, ∀ (s : File) (y : Action), (W (s 0))[s 2]?=some y →
      ∃ t n, Exec p s t n (letters y) ∧ Keeps 3 s t := by
  simpa using table_for hw univ.toList univ.nodup_toList

end BoundaryDomains.Counter
