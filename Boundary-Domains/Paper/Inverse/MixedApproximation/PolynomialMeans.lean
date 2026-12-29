import Theoretical.Inverse.MixedApproximation.WordImages
import Paper.Inverse.TraceNormalization.TracePreserved

/-! # Mixed moments converge for arbitrary complex linear combinations of words -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
variable {D : Tower} {φ : R →+* D.Space} {X : I → R} {U : I → D.Rows}

theorem word_mean_limit (F : FiniteFactor τ) (hφ : PreservesStar φ)
    (hi : φ (algebraMap ℂ R Complex.I) = algebraMap ℂ D.Space Complex.I)
    (hu : ∀ v, D.reduce (U v) = φ (X v)) (hU : ∀ v i, U v i ∈ unitary (Square (D.ord i)))
    (w : StarWord I) :
    Tendsto (fun i => mean (wordValue (fun v => U v i) w))
      (D.ω : Filter D.index) (𝓝 (τ (wordValue X w))) := by
  exact oriented_trace F hφ hi _ (word_lift hφ hu w)
    (Tower.controlled.of_unitary fun i => word_unitary _ (fun v => hU v i) _)

theorem polynomial_mean_limit (F : FiniteFactor τ) (hφ : PreservesStar φ)
    (hi : φ (algebraMap ℂ R Complex.I) = algebraMap ℂ D.Space Complex.I)
    (hu : ∀ v, D.reduce (U v) = φ (X v)) (hU : ∀ v i, U v i ∈ unitary (Square (D.ord i)))
    (p : WordSum I) :
    Tendsto (fun i => mean (sumValue (fun v => U v i) p))
      (D.ω : Filter D.index) (𝓝 (τ (sumValue X p))) := by
  induction p with
  | nil =>
    have h := F.normalized 0
    rw [map_zero] at h
    simp [sumValue,mean,h]
  | cons a p ih =>
    rcases a with ⟨z,w⟩
    rw [sumValue,F.additive,F.linear]
    apply (((word_mean_limit F hφ hi hu hU w).const_mul z).add ih).congr
    intro i
    simp only [sumValue,mean,trace_add,trace_smul,smul_eq_mul,add_div,mul_div_assoc]

end BoundaryDomains.RankRing
