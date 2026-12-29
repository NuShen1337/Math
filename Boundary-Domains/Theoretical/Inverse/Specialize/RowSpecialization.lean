import Theoretical.Inverse.Specialize.PairProgram
import Theoretical.Inverse.WordPrinter.RowBody

/-! # A single printer with a parameter in its initial instructions -/

namespace BoundaryDomains.Counter

open Controller

variable {D : ℕ → ℕ} {W : ℕ → List Action}

theorem specialized_body (hd : Computable D) (hw : Computable W) :
    ∃ P : Template, ∀ e (s : File), ∃ t n,
      Exec (P.body e) s t n (((sectionAt W e) (s 0)).flatMap letters) ∧
      t 0=s 0+1 ∧ t 1=0 ∧ delay (sectionAt D e) (s 0) (s 1) ≤ n := by
  obtain ⟨a,ha⟩ := preamble
  obtain ⟨p,hp⟩ := row_body hd hw
  obtain ⟨b,hb⟩ := postamble
  refine ⟨⟨a,p,b⟩,fun e s => ?_⟩
  obtain ⟨u,⟨k,hk⟩,u₀,u₁⟩ := ha e s
  obtain ⟨v,m,hm,v₀,v₁,hd'⟩ := hp u
  obtain ⟨t,⟨l,hl⟩,t₀,t₁⟩ := hb v
  rw [u₀] at hm v₀ hd'
  rw [u₁] at hd'
  refine ⟨t,k+(m+l),?_,?_,t₁.trans v₁,?_⟩
  · simpa only [Template.body,sectionAt,List.append_nil,List.nil_append] using hk.seq (hm.seq hl)
  · rw [t₀,v₀,nextIndex,Nat.add_sub_cancel,Nat.unpair_pair]
  · have h : delay (sectionAt D e) (s 0) (s 1) ≤ m := by
      refine le_trans ?_ hd'
      unfold delay sectionAt
      gcongr
      exact Nat.right_le_pair _ _
    omega

end BoundaryDomains.Counter
