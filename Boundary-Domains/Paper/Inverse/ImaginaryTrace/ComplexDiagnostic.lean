import Paper.Inverse.ImaginaryTrace.BothComponents
import Paper.Inverse.ImaginaryTrace.SharedDiagnostic

/-! # The complex trace bound uses a single oriented assignment for every moment -/

noncomputable section
namespace BoundaryDomains.Moment

open Matrix Filter Topology Program Tracial RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {ι κ : Type} {d : ℕ} {ε t : ℚ}

theorem reassemble_trace (a z : ℂ) (t : Bool → ℚ) (c : Bool → ℝ) {δ : ℝ}
    (ht : ∀ b, ‖(part z b:ℂ) - (t b:ℂ)‖ < (ε:ℝ)/3)
    (ha : ∀ b, ‖(part a b:ℂ) - (t b:ℂ)‖ ≤ (ε:ℝ) + c b * δ) :
    ‖a-z‖ < (8:ℝ)/3 * (ε:ℝ) + (c false + c true) * δ := by
  have hb (b : Bool) : |part a b - part z b| < (ε:ℝ) + c b * δ + (ε:ℝ)/3 := by
    have hh := norm_sub_le_norm_sub_add_norm_sub (part a b:ℂ) (t b:ℂ) (part z b:ℂ)
    rw [norm_sub_rev (t b:ℂ),← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
    exact hh.trans_lt (add_lt_add_of_le_of_lt (ha b) (ht b))
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  have hr := hb false
  have hi := hb true
  simp only [part,Bool.false_eq_true,ite_false,ite_true] at hr hi
  rw [Complex.sub_re,Complex.sub_im]
  linarith

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}

theorem factor_complex_test (F : FiniteFactor τ) {X : ι → R} (hX : ∀ i, X i ∈ unitary R)
    (h : κ → Expr ι) (hε : 0 < ε) :
    ∃ (t : κ → Bool → ℚ) (N : κ → Bool → ℕ) (Y : JointVars ι κ → R),
      (∀ k b, ‖(part (τ (ringValue (algebraMap ℂ R) X (h k))) b:ℂ) - (t k b:ℂ)‖ <
        (ε:ℝ)/3) ∧ (∀ k b, 0 < N k b) ∧
      (∀ i, Y i ∈ unitary R) ∧ (∀ i, Y (original i) = X i) ∧
      Y imaginaryUnit = algebraMap ℂ R Complex.I ∧
      (∀ i, Commute (Y imaginaryUnit) (Y i)) ∧
      (∀ j, ringValue (algebraMap ℂ R) Y (jointTests N t ε h j) = 0) ∧
      ∀ (d : ℕ), 0 < d → ∀ (T : Table (JointVars ι κ) d), Feasible .complex T →
      ∀ δ : ℝ, (∀ j, ((eval T (jointTests N t ε h j)).rank:ℝ) / d ≤ δ) →
      ∃ (r : ℕ) (U : Table (JointVars ι κ) r), 0 < r ∧ r ≤ d ∧ d ≤ 2*r ∧
        Feasible .complex U ∧ U imaginaryUnit = Complex.I • (1 : Square r) ∧
        ∀ k, ‖mean (eval (U ∘ original) (h k)) -
          τ (ringValue (algebraMap ℂ R) X (h k))‖ <
          (8:ℝ)/3 * (ε:ℝ) +
            (componentWeight N t ε h k false + componentWeight N t ε h k true) * δ := by
  obtain ⟨t,N,Y,ht,hN,hy,he,hj,hc,hq⟩ := factor_joint_test F hX h hε
  refine ⟨t,N,Y,ht,hN,hy,he,hj,hc,hq,fun d hd T hd' δ hδ => ?_⟩
  obtain ⟨r,U,hr,hu,hb,hU,hJ,_,h⟩ := joint_diagnostic hN hε h t hd hd' hδ
  exact ⟨r,U,hr,hu,hb,hU,hJ,fun k =>
    reassemble_trace _ _ _ _ (ht k) (h k)⟩

end BoundaryDomains.Moment
