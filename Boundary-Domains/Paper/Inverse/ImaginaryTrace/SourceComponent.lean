import Paper.Inverse.ImaginaryTrace.ComplexDiagnostic

/-! # Each component is within four thirds of the tolerance plus its own rank error -/

noncomputable section
namespace BoundaryDomains.Moment

open Matrix Filter Topology Program RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {ι κ L : Type} {D : Tower} {ε : ℚ}

open Tracial

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}

theorem factor_component_test (F : FiniteFactor τ) {X : ι → R} (hX : ∀ i, X i ∈ unitary R)
    (h : κ → Expr ι) (hε : 0 < ε) :
    ∃ (t : κ → Bool → ℚ) (N : κ → Bool → ℕ) (Y : JointVars ι κ → R),
      (∀ k b, 0 < N k b) ∧ (∀ i, Y i ∈ unitary R) ∧ (∀ i, Y (original i) = X i) ∧
      Y imaginaryUnit = algebraMap ℂ R Complex.I ∧
      (∀ i, Commute (Y imaginaryUnit) (Y i)) ∧
      (∀ j, ringValue (algebraMap ℂ R) Y (jointTests N t ε h j) = 0) ∧
      ∀ (d : ℕ), 0 < d → ∀ (T : Table (JointVars ι κ) d), Feasible .complex T →
      ∀ δ : ℝ, (∀ j, ((eval T (jointTests N t ε h j)).rank:ℝ) / d ≤ δ) →
      ∃ (r : ℕ) (U : Table (JointVars ι κ) r), 0 < r ∧ r ≤ d ∧ d ≤ 2*r ∧
        Feasible .complex U ∧ U imaginaryUnit = Complex.I • (1 : Square r) ∧
        (∀ f : Expr (JointVars ι κ), ((eval U f).rank:ℝ) / r ≤
          2 * (((eval T f).rank:ℝ) / d + 6 * (occurrences (fun _ => 1) f:ℝ) * δ)) ∧
        ∀ k b, |part (mean (eval (U ∘ original) (h k))) b -
          part (τ (ringValue (algebraMap ℂ R) X (h k))) b| <
            4 * (ε:ℝ) / 3 + componentWeight N t ε h k b * δ := by
  obtain ⟨t,N,Y,ht,hN,hy,he,hj,hc,hq⟩ := factor_joint_test F hX h hε
  refine ⟨t,N,Y,hN,hy,he,hj,hc,hq,fun d hd T hd' δ hδ => ?_⟩
  obtain ⟨r,U,hr,hu,hb,hU,hJ,hf,ha⟩ := joint_diagnostic hN hε h t hd hd' hδ
  refine ⟨r,U,hr,hu,hb,hU,hJ,hf,fun k b => ?_⟩
  have hh := norm_sub_le_norm_sub_add_norm_sub
    (part (mean (eval (U ∘ original) (h k))) b:ℂ) (t k b:ℂ)
    (part (τ (ringValue (algebraMap ℂ R) X (h k))) b:ℂ)
  rw [norm_sub_rev (t k b:ℂ),← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
  exact (hh.trans_lt (add_lt_add_of_le_of_lt (ha k b) (ht k b))).trans_eq (by ring)

end BoundaryDomains.Moment
