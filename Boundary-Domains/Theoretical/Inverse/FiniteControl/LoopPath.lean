import Theoretical.Inverse.FiniteControl.SequencePath

/-! # Each loop test contributes exactly one silent step -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {b : Block}

theorem through_exit (h : s i=0) (b : Block) :
    Through (repeatBlock i b) s s 1 [] := by
  have hh := branch b s i
  rw [show bit (s i)=true by simp [bit,h],ite_eq_left rfl] at hh
  exact hh

theorem through_next (h : s i≠0) (h₁ : Through b s t n w)
    (h₂ : Through (repeatBlock i b) t u m w') :
    Through (repeatBlock i b) s u (1+(n+m)) (w++w') := by
  have hh := branch b s i
  rw [show bit (s i)=false by simp [bit,h],ite_eq_right (by decide : ¬false=true)] at hh
  have he := h₁.embed (g:=(repeatBlock i b).net) some (fun _ => rfl)
  exact hh.append (he.append h₂)

end BoundaryDomains.Counter
