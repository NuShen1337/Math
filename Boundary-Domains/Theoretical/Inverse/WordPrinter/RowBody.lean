import Theoretical.Inverse.WordPrinter.ClockDelay
import Theoretical.Inverse.WordPrinter.TypeRow

/-! # One iteration records its own cost -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {D : ℕ → ℕ} {W : ℕ → List Action}

theorem row_body (hd : Computable D) (hw : Computable W) :
    ∃ p, ∀ (s : File), ∃ t n, Exec p s t n ((W (s 0)).flatMap letters) ∧
      t 0=s 0+1 ∧ t 1=0 ∧ delay D (s 0) (s 1) ≤ n := by
  obtain ⟨q,hq⟩ := binary (delay_computable hd) (by decide : 0<2) (by decide : 1<2)
  obtain ⟨p,hp⟩ := type_row hw
  refine ⟨postpone q p,fun s => ?_⟩
  obtain ⟨u,⟨m,hu⟩,hk,hl⟩ := hq s
  change u 2=delay D (s 0) (s 1) at hl
  have hv := reset_time u 2
  obtain ⟨v,n,hv',h₀,h₁⟩ := hp (write u 2 0)
  have he : write u 2 0 0 = s 0 := (away (by decide : 0≠2) _ _).trans (hk 0 (by decide))
  rw [he] at h₀ hv'
  refine ⟨v,m+((2*u 2+1)+n),?_,h₀,h₁,by omega⟩
  simpa [postpone] using hu.seq (hv.seq hv')

end BoundaryDomains.Counter
