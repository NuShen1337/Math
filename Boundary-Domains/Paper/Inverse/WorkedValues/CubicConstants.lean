import Paper.Inverse.Cubic.CubicConversion
import Theoretical.Inverse.EffectiveCubic.FullMatching

/-! # Parameters of the path and augmented odd-cycle conversion -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {r : ℕ}

theorem recorded_transfer (G : SimpleGraph V) (hr : 3 ≤ r) :
    let m := Fintype.card (V ⊕ Bool)
    let n := r*m
    let k := portSize r
    let H := thread (fan G) (place r)
    let h := Fintype.card (Socket H)
    let X := joinPorts H (withPairs (CodeGraph.fullPairs r)) (port k)
    let J := 1 + m*n + h*k
    let B := 1 + 24*(n:ℝ)
    let ρ := min (min (1/(2*B)) (1/(4+24*(n:ℝ)))) (Cycle.jump k/2)
    X.Connected ∧ X.IsRegularOfDegree 3 ∧ r ≤ X.girth ∧ WindowTransfer G X J B ρ ∧
      ∀ F d, 0 < d → optimum F X.Adj d 0 = J + optimum F G.Adj d 0 := by
  let n := span (V ⊕ Bool) r
  let H := thread (fan G) (place r)
  let k := portSize r
  let M := CodeGraph.fullPairs r
  have h₀ : H.Connected := thread_connected _ (fan_connected G)
  have h₁ := thread_degree (fan G) (show 0 < r by omega)
  have h₂ := thread_wide r (fan G)
  obtain ⟨hx,hg,hd⟩ := CodeGraph.fullPairs_port hr
  have hc := join_connected (port k) h₀ hx
  have he := joined_degree (withPairs M) (port k) h₁ hd
  have hw := cubic_girth hc he (join_wide _ h₂ hg)
  have hf := compose_window (fan_transfer G) (thread_transfer (fan G) (place r))
  have ht := compose_window hf (ports_transfer H M
    (show 0 < portSize r by unfold portSize; omega) (Cycle.jump_positive _))
  have hp : (1:ℝ) ≤ penalty n := by unfold penalty; simp
  have hmin : min (1/2:ℝ) (1/2/penalty n) = 1/(2*penalty n) := by
    rw [min_eq_right (div_le_self (by norm_num) hp)]
    have hpos : 0 < penalty n := lt_of_lt_of_le zero_lt_one hp
    field_simp
  rw [one_mul,mul_one,div_one,min_self] at ht
  change min (1/2:ℝ) (1/2/penalty (span (V ⊕ Bool) r)) = _ at hmin
  rw [hmin] at ht
  exact ⟨hc,he,hw,ht,fun F d hd' => (window_value ht F hd').trans (add_comm _ _)⟩

end BoundaryDomains.Cubic
