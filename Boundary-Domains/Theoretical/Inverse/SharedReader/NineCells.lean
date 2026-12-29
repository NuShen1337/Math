import Theoretical.Inverse.SharedReader.SignGap

/-! # Individual links in the square -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

variable {g : Board R} {K : R}

theorem Panel.linkA (h : Panel D δ K g) :
    D.Close (4*δ) (mark (g .r₁) .fst) (mark (g .c₁) .fst) :=
  h.switch ⟨.r₁,.fst,.c₁,.fst⟩ (by simp [contacts])

theorem Panel.linkB (h : Panel D δ K g) :
    D.Close (4*δ) (mark (g .r₁) .snd) (mark (g .c₂) .fst) :=
  h.switch ⟨.r₁,.snd,.c₂,.fst⟩ (by simp [contacts])

theorem Panel.linkC (h : Panel D δ K g) :
    D.Close (4*δ) (mark (g .r₁) .pair) (mark (g .c₃) .fst) :=
  h.switch ⟨.r₁,.pair,.c₃,.fst⟩ (by simp [contacts])

theorem Panel.linkD (h : Panel D δ K g) :
    D.Close (4*δ) (mark (g .r₂) .fst) (mark (g .c₁) .snd) :=
  h.switch ⟨.r₂,.fst,.c₁,.snd⟩ (by simp [contacts])

theorem Panel.linkE (h : Panel D δ K g) :
    D.Close (4*δ) (mark (g .r₂) .snd) (mark (g .c₂) .snd) :=
  h.switch ⟨.r₂,.snd,.c₂,.snd⟩ (by simp [contacts])

theorem Panel.linkF (h : Panel D δ K g) :
    D.Close (4*δ) (mark (g .r₂) .pair) (mark (g .c₃) .snd) :=
  h.switch ⟨.r₂,.pair,.c₃,.snd⟩ (by simp [contacts])

theorem Panel.linkG (h : Panel D δ K g) :
    D.Close (4*δ) (mark (g .r₃) .fst) (mark (g .c₁) .pair) :=
  h.switch ⟨.r₃,.fst,.c₁,.pair⟩ (by simp [contacts])

theorem Panel.linkH (h : Panel D δ K g) :
    D.Close (4*δ) (mark (g .r₃) .snd) (mark (g .c₂) .pair) :=
  h.switch ⟨.r₃,.snd,.c₂,.pair⟩ (by simp [contacts])

theorem Panel.linkI (h : Panel D δ K g) :
    D.Close (4*δ) (mark (g .r₃) .pair) (mark (g .c₃) .odd) :=
  h.switch ⟨.r₃,.pair,.c₃,.odd⟩ (by simp [contacts])

end BoundaryDomains.Free
