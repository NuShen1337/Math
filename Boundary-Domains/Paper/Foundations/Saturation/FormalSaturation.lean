import Theoretical.Foundations.GameLoss.PositiveLimit
import Theoretical.Foundations.Saturation.StrictSaturation

/-! # Strict and limiting saturation of one finite graph -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

theorem Arena.saturation (G : Arena m n) (q : ℕ → Prop) (e : ℕ) (hy : q e → G.approaches)
    (hn : ¬q e → ∃ ε, 0 < ε ∧ G.sound ε) :
    Saturated G.graph (m+1) (q e) := by
  have hsa := strict_le_soft .complex G.graph.Adj
  have hs := G.soft_le (F := .complex)
  refine ⟨G.partition,hsa,hs,fun h => ?_,fun h => ?_⟩
  · have ht := Arena.strict_approach (hy h)
    exact ⟨ht,le_antisymm hs (ht.ge.trans hsa)⟩
  · obtain ⟨ε,he,ht⟩ := hn h
    exact (Arena.limiting ht).trans_lt (sub_lt_self _ he)

theorem Arena.saturated_sentence (G : Arena m n) (R : ℕ → ℕ → Bool)
    (hy : (∀ i, 0 < i → ∃ j, R i j = true) → G.approaches)
    (hn : (∃ i, 0 < i ∧ ∀ j, R i j = false) → ∃ ε, 0 < ε ∧ G.sound ε) :
    Saturated G.graph (m+1) (∀ i, 0 < i → ∃ j, R i j = true) := by
  apply G.saturation (fun k => ∀ i, k < i → ∃ j, R i j = true) 0 hy
  intro h
  apply hn
  push Not at h
  simpa using h

end BoundaryDomains.Saturation
