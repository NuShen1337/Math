import Theoretical.Inverse.WordPrinter.NewMeasuredRun
import Theoretical.Inverse.WordPrinter.RowBody

/-! # Carrying the measured time to the next iteration -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {D : ℕ → ℕ} {W : ℕ → List Action}

theorem measure_body (hp : ∀ s : File, ∃ t n, Exec p s t n ((W (s 0)).flatMap letters) ∧
    t 0=s 0+1 ∧ t 1=0 ∧ delay D (s 0) (s 1) ≤ n) :
    ∀ s : File, s 2=0 → ∃ t n,
      Exec (turn p) s t (3*s 0+1+2*n) ((W (s 1)).flatMap letters) ∧
        t 0=n ∧ t 1=s 1+1 ∧ t 2=0 ∧ delay D (s 1) (s 0) ≤ n := by
  intro s hs
  obtain ⟨u,hu,hu₀,hu₂,hk⟩ := transfer s (by decide : 0≠2)
  let v : File := fun i => u (i+1)
  have hev : push 0 v=u := by
    funext i
    cases i with
    | zero => exact hu₀.symm
    | succ i => rfl
  have hv₀ : v 0=s 1 := hk 1 (by decide) (by decide)
  have hv₁ : v 1=s 0 := by change u 2=s 0; rw [hu₂,hs,zero_add]
  obtain ⟨t,n,ht,ht₀,ht₁,hd'⟩ := hp v
  have hb := measure_steps ht 0
  rw [hev,zero_add,hv₀] at hb
  rw [hv₀] at ht₀ hd'
  rw [hv₁] at hd'
  exact ⟨push n t,n,hu.seq hb,rfl,ht₀,ht₁,hd'⟩

theorem turn_program (hd : Computable D) (hw : Computable W) :
    ∃ p, ∀ (s : File), s 2=0 → ∃ t n,
      Exec p s t (3*s 0+1+2*n) ((W (s 1)).flatMap letters) ∧
        t 0=n ∧ t 1=s 1+1 ∧ t 2=0 ∧ delay D (s 1) (s 0) ≤ n := by
  obtain ⟨p,hp⟩ := row_body hd hw
  exact ⟨turn p,measure_body hp⟩

end BoundaryDomains.Counter
