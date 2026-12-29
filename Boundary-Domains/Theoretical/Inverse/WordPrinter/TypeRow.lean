import Theoretical.Inverse.WordPrinter.WordLoop

/-! # Advancing to the next word after the scan -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {W : ℕ → List Action}

theorem type_row (hw : Computable W) :
    ∃ p, ∀ (s : File), ∃ t n, Exec p s t n ((W (s 0)).flatMap letters) ∧
      t 0=s 0+1 ∧ t 1=0 := by
  obtain ⟨q,hq⟩ := unary (Computable.list_length.comp hw) (by decide : 0<1)
  obtain ⟨p,hp⟩ := table hw
  refine ⟨typeRow q p,fun s => ?_⟩
  obtain ⟨u,⟨m,hu⟩,hk,hl⟩ := hq s
  have hv := reset_time u 2
  obtain ⟨v,n,hs,h₀,h₁⟩ := word_loop hp (s:=write u 2 0)
    ((away (by decide : 0 ≠ 2) _ _).trans (hk 0 (by decide)))
    ((away (by decide : 1 ≠ 2) _ _).trans hl) (here _ _ _) (zero_add _)
  obtain ⟨k,ht⟩ := up v 0
  refine ⟨_,m+((2*u 2+1)+(n+k)),?_,(here _ _ _).trans (congrArg Nat.succ h₀),
    (away (by decide : 1 ≠ 0) _ _).trans h₁⟩
  simpa [typeRow] using hu.seq (hv.seq (hs.seq ht))

end BoundaryDomains.Counter
