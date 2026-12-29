import Theoretical.Inverse.KnownAmount.SingleDirection
import Paper.Inverse.RewardModel.ExactRegister
import Paper.Inverse.SoftRegisters.JointReward

/-! # Both payment bounds for the same separating contest -/

noncomputable section
namespace BoundaryDomains.Controller

open Finset Effective Saturation Payment
open scoped Classical Matrix

variable {m n : ℕ} {G : Arena m n}

theorem machine_rewards (e : ℕ) (hs : separate G)
    (hy : Halt e → G.perfect) (hn : ¬Halt e → G.sound (1/2)) :
    let A := expandedGame G
    let N := m*n
    (∀ (d : ℕ), 0 < d → ∀ P Z V : Square d, Registers .complex P Z V →
      (P.rank:ℝ) ≤ (if Halt e then (d:ℝ)/N else 0) + 2*A.failed P Z V ∧
      (P.rank:ℝ) ≤ (if Halt e then (d:ℝ)/A.len else 0) + 4*A.ranks P Z V) ∧
    (Halt e → ∃ t : ℕ, 0 < t ∧ ∀ d, t ∣ d →
      (∃ P Z V : Square d, Registers .complex P Z V ∧ A.failed P Z V = 0 ∧ P.rank*N=d) ∧
      ∃ P Z V : Square d, Registers .rational P Z V ∧ A.ranks P Z V = 0 ∧ P.rank*A.len=d) ∧
    (∀ d : ℕ, ∃ P Z V : Square d, Registers .rational P Z V ∧
      P.rank=0 ∧ A.failed P Z V=0 ∧ A.ranks P Z V=0) := by
  have h := contest_decides e hs hy hn
  let b := decide (Halt e)
  have hp := Nat.mul_pos G.questions G.answers
  obtain ⟨hh,hh',_⟩ := reward (expandedGame G) hp b h.sound h.perfect
  obtain ⟨hr,hr',_⟩ := rational_reward (expandedGame G) hp b h.sound h.perfect
  refine ⟨fun d hd P Z V hv => ?_,?_,?_⟩
  · simpa only [b,decide_eq_true_eq] using And.intro (hh d hd P Z V hv) (hr d hd P Z V hv)
  · intro he
    have hb : b = true := decide_eq_true he
    obtain ⟨u,hu,hu'⟩ := hh' hb
    obtain ⟨v,hv,hv'⟩ := hr' hb
    exact ⟨u*v,Nat.mul_pos hu hv,fun d hd =>
      ⟨hu' d (dvd_trans (dvd_mul_right _ _) hd),hv' d (dvd_trans (dvd_mul_left _ _) hd)⟩⟩
  · intro d
    exact ⟨_,_,_,zero_registers .rational d,Matrix.rank_zero,
      no_reward (expandedGame G) d,no_soft_reward (expandedGame G) d⟩

end BoundaryDomains.Controller
