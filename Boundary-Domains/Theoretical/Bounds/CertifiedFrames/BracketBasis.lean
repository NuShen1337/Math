import Statement.Bounds.CertifiedFrames.SignedBrackets

/-! # Bisection retains the isolated coordinate and halves the width -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

open Isolator Polynomial Filter Topology

variable {A : Data} {x : ℝ}

theorem box_certified (ha : Oriented A x) (n : ℕ) :
    let b := box A n
    A.lo ≤ b.1 ∧ b.2 ≤ A.hi ∧ (b.1:ℝ) ≤ x ∧ x ≤ (b.2:ℝ) ∧
      (b.2-b.1)*2^n = A.hi-A.lo := by
  induction n with
  | zero => exact ⟨le_rfl,le_rfl,ha.1.inside.1,ha.1.inside.2,by simp [box]⟩
  | succ n ih =>
    obtain ⟨hl,hr,h₁,h₂,he⟩ := ih
    let q := ((box A n).1+(box A n).2)/2
    have hb : (box A n).1 ≤ (box A n).2 := Rat.cast_le (K := ℝ) |>.mp (h₁.trans h₂)
    have hw : (box A n).1 ≤ q := by unfold q; linarith
    have hv : q ≤ (box A n).2 := by unfold q; linarith
    have ht := ha.2 q (hl.trans hw) (hv.trans hr)
    rw [box]
    dsimp only [cut]
    split
    · rename_i hp
      refine ⟨hl.trans hw,hr,(ht.mp hp).le,h₂,?_⟩
      rw [pow_succ,← he]
      ring
    rename_i hp
    refine ⟨hl,hv.trans hr,h₁,le_of_not_gt (ht.not.mp hp),?_⟩
    rw [pow_succ,← he]
    ring

end BoundaryDomains.Bounds.FrameCode
