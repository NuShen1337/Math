import Theoretical.Inverse.CounterCode.ResetCounter

/-! # Transfer without a temporary register -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

theorem transfer (s : File) (h : i≠j) :
    ∃ t, Exec (pour i j) s t (3*s i+1) [] ∧ t i=0 ∧ t j=s j+s i ∧
      ∀ x, x≠i → x≠j → t x=s x := by
  induction he : s i generalizing s with
  | zero => exact ⟨s,.done he,he,rfl,fun _ _ _ => rfl⟩
  | succ a ih =>
    let u := write (write s i a) j (s j+1)
    have hi : u i=a := (away h _ _).trans (here _ _ _)
    have hj : u j=s j+1 := here _ _ _
    have hx : Exec (bump j) (write s i a) u 1 [] := by
      have h' : Exec (bump j) (write s i a) (write (write s i a) j (write s i a j+1)) 1 [] :=
        Exec.atom _ _ _ _
      rwa [away h.symm] at h'
    obtain ⟨t,ht,ti,tj,hh⟩ := ih u hi
    refine ⟨t,?_,ti,by omega,?_⟩
    · rw [show 3*(a+1)+1=1+(1+1+(3*a+1)) by omega]
      exact Exec.more (by omega : s i≠0) ((lower_succ he).seq hx) ht
    intro x x₁ x₂
    exact (hh x x₁ x₂).trans ((away x₂ _ _).trans (away x₁ _ _))

theorem returning (s : File) (h : r < i) :
    ∃ t, Does (returnTo i r) s t ∧ Keeps r s t ∧ t r=s i := by
  obtain ⟨t,ht,_,hr,hk⟩ := transfer (write s r 0) h.ne'
  refine ⟨t,(reset s r).seq ⟨_,ht⟩,fun x hx => ?_,?_⟩
  · exact (hk x (by omega) hx.ne).trans (away hx.ne _ _)
  rwa [here,zero_add,away h.ne'] at hr

end BoundaryDomains.Counter
