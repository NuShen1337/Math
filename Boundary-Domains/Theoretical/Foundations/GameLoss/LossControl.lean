import Theoretical.Foundations.GameLoss.SumCharge
import Theoretical.Foundations.Saturation.PartitionMass

/-! # A loss estimate with no diagonal question tests -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

open Bounds

variable {N K : Strategy m n d}

theorem Filled.partial_bound (hr : ∀ x, Clique (N x)) (hf : Filled N M K)
    (hz : ∀ x, G.weight x x = 0) :
    G.loss M ≤ ((∑ x, vacancy (N x)) +
      ∑ x, ∑ y, ∑ a, ∑ b, if G.rejects x y a b then (N x a*N y b).trace.re else 0) / d := by
  apply G.average_le
  intro x y hxy
  have hne : x ≠ y := by
    rintro rfl
    rw [hz] at hxy
    exact hxy.false
  refine div_le_div_of_nonneg_right ((hf.pair_le hr G x y).trans ?_) (Nat.cast_nonneg _)
  rw [add_assoc,add_comm]
  exact add_le_add (two_vacancies _ hne) (tested_le_total hr hxy)

theorem Arena.partial_deficit (hs : G.sound ε) (hz : ∀ x, G.weight x x = 0) (hd : 0 < d)
    (hm : ∀ x, Clique (M x)) :
    ε*d ≤ (∑ x, ((d:ℝ) - ∑ a, ((M x a).rank:ℝ))) +
      ∑ x, ∑ y, ∑ a, ∑ b, if G.rejects x y a b then (M x a*M y b).trace.re else 0 := by
  obtain ⟨N,K,hf⟩ := fill_partial hm ⟨0,G.answers⟩
  have h := (hs d hd N hf.output).trans (hf.partial_bound hm hz)
  have hh := (le_div_iff₀ (by positivity : 0 < (d:ℝ))).mp h
  simpa only [vacancy_of_clique (hm _),totalRank,Nat.cast_sum] using hh

end BoundaryDomains.Saturation
