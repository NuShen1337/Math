import Theoretical.Inverse.WordPrinter.CharacterTable

/-! # Invariants for a complete scan of a word -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {W : ℕ → List Action}

theorem word_loop
    (hp : ∀ (s : File) (y : Action), (W (s 0))[s 2]?=some y →
      ∃ t n, Exec p s t n (letters y) ∧ Keeps 3 s t)
    (h₀ : s 0=i) (h₁ : s 1=k) (h₂ : s 2=j) (hlen : j+k=(W i).length) :
    ∃ t n, Exec (scroll p) s t n (((W i).drop j).flatMap letters) ∧ t 0=i ∧ t 1=0 := by
  induction k generalizing s j with
  | zero =>
    have he : j=(W i).length := by omega
    refine ⟨s,1,?_,h₀,h₁⟩
    rw [he,List.drop_length]
    exact Exec.done h₁
  | succ k ih =>
    have hj : j < (W i).length := by omega
    obtain ⟨u,m,hu,hk⟩ := hp s (W i)[j] (by rw [h₀,h₂]; exact List.getElem?_eq_getElem hj)
    obtain ⟨l,hl⟩ := up u 2
    have hs := lower_succ (a:=k) (s:=write u 2 (u 2+1)) (i:=1)
      (by rw [away (by decide : 1≠2),hk 1 (by decide),h₁])
    let v := write (write u 2 (u 2+1)) 1 k
    have hv : v 0=i := by simp [v,write,hk 0 (by decide),h₀]
    have hv' : v 2=j+1 := by simp [v,write,hk 2 (by decide),h₂]
    obtain ⟨t,n,ht,ht₀,ht₁⟩ := ih (s:=v) hv (here _ _ _) hv' (by omega)
    refine ⟨t,1+((m+(l+1))+n),?_,ht₀,ht₁⟩
    rw [List.drop_eq_getElem_cons hj,List.flatMap_cons]
    simpa [scroll] using Exec.more (by omega : s 1≠0) (hu.seq (hl.seq hs)) ht

end BoundaryDomains.Counter
