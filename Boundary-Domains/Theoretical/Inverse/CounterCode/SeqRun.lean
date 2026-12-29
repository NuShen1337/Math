import Theoretical.Inverse.CounterCode.Folder

/-! # Sequential composition and single-step instructions -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

theorem Does.seq (h : Does p s t) (g : Does q t u) : Does (.seq p q) s u := by
  obtain ⟨_,he⟩ := h
  obtain ⟨_,hf⟩ := g
  exact ⟨_,he.seq hf⟩

theorem Does.more (hs : s i≠0) (h : Does p s t) (g : Does (.loop i p) t u) :
    Does (.loop i p) s u := by
  obtain ⟨_,he⟩ := h
  obtain ⟨_,hf⟩ := g
  exact ⟨_,.more hs he hf⟩

theorem Does.done (hs : s i=0) : Does (.loop i p) s s := ⟨_,.done hs⟩

theorem Exec.steps (h : Exec p s t n w) : 0<n := by
  induction h with
  | atom | done => exact Nat.one_pos
  | seq _ _ ha hb => omega
  | more _ _ _ _ _ => omega

theorem up (s : File) (i : ℕ) : Does (bump i) s (write s i (s i+1)) :=
  ⟨_,Exec.atom _ _ _ _⟩

theorem down (s : File) (i : ℕ) : Does (lower i) s (write s i (s i-1)) :=
  ⟨_,Exec.atom _ _ _ _⟩

end BoundaryDomains.Counter
