import Paper.Bounds.FlowLimits.CostBarrier
import Paper.Bounds.FlowLimits.MinimumOrder

/-! # Observation cost from a strict approximation rate and a full-score obstruction -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

open Filter Topology
variable {q : ℕ} {a c C : ℝ}

theorem observation_cost (hq : 0 < q) (ha : 0 < a) (hc : 0 < c)
    (hu : ∀ᶠ η : ℝ in 𝓝[>] 0, ∃ d, Reaches .complex E 0 (q-η) d ∧ (d:ℝ) ≤ C/η)
    (hl : ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ m, Reaches .complex E z q m →
      c * (1/z)^a ≤ Real.log m) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ T : ℝ, 2 * Real.log (Real.log (1/η)) / (a*η) ≤ T →
      leastOrder E T (q-η) ∈ observing E T (q-η) ∧
      1/(2*η) ≤ (leastOrder E T (q-η):ℝ) ∧ (leastOrder E T (q-η):ℝ) ≤ C/η := by
  have hz : ∀ᶠ η : ℝ in 𝓝[>] 0, probeWindow a η < 1 :=
    (probe_limit ha).eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one))
  have hq' : ∀ᶠ η : ℝ in 𝓝[>] 0, η < q :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (Nat.cast_pos.mpr hq))
  filter_upwards [hu,probe_obstruction ha hc hl,delay_positive ha,hz,hq',self_mem_nhdsWithin]
    with η h₁ h₂ h₃ h₄ h₅ hη
  intro T hT
  have ht : 0 < T := h₃.trans_le hT
  obtain ⟨d,hd,hc'⟩ := h₁
  obtain ⟨hm,hb⟩ := least_observes (sub_pos.mpr h₅) ht.le hd
  exact ⟨hm, order_barrier hη ht (by unfold probeWindow; positivity)
    (probe_remainder ha hη ht h₄.le hT) h₂ hm,(Nat.cast_le.mpr hb).trans hc'⟩

end BoundaryDomains.Bounds.Flow
