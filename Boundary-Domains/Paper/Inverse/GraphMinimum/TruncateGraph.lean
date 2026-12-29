import Paper.Inverse.GraphMinimum.MinimumGraph
import Paper.Foundations.Clipping.RationalShift

/-! # Rational truncation by a common shift of both inputs -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

open Clip

theorem truncate_graph [Fintype V] (G : SimpleGraph V) (t : ℚ) (ht : 0 ≤ t) :
    ∃ (I : Type) (_inst : Fintype I) (J : SimpleGraph I) (L : ℕ),
      strict .complex J.Adj - L = min (strict .complex G.Adj) (t:ℝ) ∧
      soft .complex J.Adj - L = min (soft .complex G.Adj) (t:ℝ) := by
  obtain ⟨b,W,_,H,h⟩ := rational_shift t ht
  obtain ⟨I,_,J,K,_,he,hs,_⟩ := minimum_graph (G ⊕g isolated b) H
  obtain ⟨hg,hg'⟩ := extra_endpoints G b
  obtain ⟨hh,hh'⟩ := h .complex
  have step (a : ℝ) : (K:ℝ) + min (a + (b:ℝ)) ((b:ℝ)+t) - ↑(K+b) = min a (t:ℝ) := by
    rw [Nat.cast_add]
    rcases le_total a (t:ℝ) with h|h
    · rw [min_eq_left (by linarith : a + (b:ℝ) ≤ (b:ℝ)+t),min_eq_left h]
      ring
    · rw [min_eq_right (by linarith : (b:ℝ)+t ≤ a + (b:ℝ)),min_eq_right h]
      ring
  rw [hg,hh] at he
  rw [hg',hh'] at hs
  refine ⟨I,inferInstance,J,K+b,?_,?_⟩
  · rw [he,step]
  · rw [hs,step]

end BoundaryDomains.Minimum
