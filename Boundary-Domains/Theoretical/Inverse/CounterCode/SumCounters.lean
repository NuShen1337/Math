import Theoretical.Inverse.CounterCode.Sweeps

/-! # Duplicate the source into two registers, one of which will restore it -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

theorem distribute (s : File) (h : i≠j) (g : i≠k) (e : j≠k) :
    ∃ t, Does (scatter i j k) s t ∧ t i=0 ∧ t j=s j+s i ∧ t k=s k+s i ∧
      ∀ x, x≠i → x≠j → x≠k → t x=s x := by
  induction he : s i generalizing s with
  | zero => exact ⟨s,.done he,he,rfl,rfl,fun _ _ _ _ => rfl⟩
  | succ a ih =>
    let u := write s i a
    let v := write u j (u j+1)
    let z := write v k (v k+1)
    have hi : z i=a := (away g _ _).trans ((away h _ _).trans (here _ _ _))
    have hj : z j=s j+1 := by unfold z v u; rw [away e,here,away h.symm]
    have hk : z k=s k+1 := by unfold z v u; rw [here,away e.symm,away g.symm]
    obtain ⟨t,ht,ti,tj,tk,hh⟩ := ih z hi
    have hstep : Does (.seq (lower i) (.seq (bump j) (bump k))) s z :=
      Does.seq ⟨_,lower_succ he⟩ ((up u j).seq (up v k))
    refine ⟨t,.more (by omega : s i≠0) hstep ht,ti,by omega,by omega,?_⟩
    intro x x₁ x₂ x₃
    exact (hh x x₁ x₂ x₃).trans ((away x₃ _ _).trans
      ((away x₂ _ _).trans (away x₁ _ _)))

theorem copy_value (s : File) (hi : i<r) :
    ∃ t, Does (duplicate i r (r+1)) s t ∧ Keeps r s t ∧ t r=s i := by
  let u := write (write s r 0) (r+1) 0
  have hr : u r=0 := (away (Nat.ne_of_lt (Nat.lt_succ_self _)) _ _).trans (here _ _ _)
  have hs : u (r+1)=0 := here _ _ _
  have hk : Keeps r s u := ((Keeps.refl _ _).written le_rfl _).written (Nat.le_succ _) _
  obtain ⟨v,hv,vi,vr,vs,hk'⟩ := distribute u hi.ne (by omega : i≠r+1) (by omega)
  obtain ⟨t,ht,_,ti,hh⟩ := transfer v (by omega : r+1≠i)
  refine ⟨t,(reset _ _).seq ((reset _ _).seq (hv.seq ⟨_,ht⟩)),?_,?_⟩
  · intro x hx
    by_cases h : x=i
    · subst x; rw [ti,vi,vs,hs,zero_add,zero_add,hk _ hi]
    rw [hh x (by omega) h,hk' x h (by omega) (by omega),hk x hx]
  rw [hh r (by omega) hi.ne',vr,hr,zero_add,hk i hi]

end BoundaryDomains.Counter
