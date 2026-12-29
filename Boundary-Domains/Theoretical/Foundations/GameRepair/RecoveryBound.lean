import Theoretical.Foundations.GameRepair.RecoveryExtend

/-! # A uniform bound for all the squared subspace distances -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

variable {s : Finset I} {i : I} {M N L : Table I d}

theorem Controlled.recover (hM : Controlled s M z) (hz : 0 ≤ z)
    (hs : (s.card:ℝ)*z ≤ 1/2) :
    ∃ N : Table I d, Recovery s M N (s.card * (z/(1-s.card*z))^2) := by
  induction s using Finset.induction_on generalizing M z with
  | empty =>
    exact ⟨M,⟨by simp,by simp,by simp,by simp,by simp⟩⟩
  | @insert i s hi ih =>
    have hp := (peeled_error hz hs).2.1
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one] at hs hp ⊢
    obtain ⟨hu,hz',hs',hw⟩ := peel_step hz hs
    obtain ⟨N,hn,hx⟩ := hM.reduce hi hz hu
    obtain ⟨L,hl⟩ := ih hn hz' hs'
    rw [hw] at hl
    obtain ⟨R,hr⟩ := hl.prepend hM hx hi (by positivity)
    refine ⟨R,hr.increase ?_⟩
    nlinarith [pow_le_pow_left₀ hz hp 2]

theorem Controlled.repair (hM : Controlled s M z) (hz : 0 ≤ z)
    (hs : (s.card:ℝ)*z ≤ 1/2) :
    ∃ N : Table I d, Recovery s M N (4*s.card*z^2) := by
  obtain ⟨N,hN⟩ := hM.recover hz hs
  obtain ⟨h₀,-,h₁⟩ := peeled_error hz hs
  refine ⟨N,hN.increase ?_⟩
  calc
    _ ≤ (s.card:ℝ)*(2*z)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ 2) (Nat.cast_nonneg _)
    _ = _ := by ring

end BoundaryDomains.Saturation
