import Theoretical.Inverse.ImaginaryTrace.ScalarParts
import Paper.Inverse.TraceNormalization.SourceMeans
import Theoretical.Inverse.Division.DivisionEval

/-! # The matrix readings are exactly the two components of the complex mean -/

noncomputable section
namespace BoundaryDomains.Moment

open Matrix Filter Topology Program Tracial RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {ι κ : Type} {d : ℕ} {ε t : ℚ}

theorem matrix_expression (X : Table ι d) (h : Expr ι) :
    eval X h = ringValue (algebraMap ℂ (Square d)) X h := by
  induction h with
  | var => rfl
  | const q => rw [ringValue,Algebra.algebraMap_eq_smul_one]; rfl
  | add f g hf hg => rw [ringValue,eval,hf,hg]
  | mul f g hf hg => rw [ringValue,eval,hf,hg]
  | adj f hf => rw [ringValue,eval,hf]; rfl

theorem mean_component (Y : Table (Option ι) d) (hy : Y none = Complex.I • (1 : Square d))
    (h : Expr ι) (b : Bool) :
    mean (eval Y (component h b)) = (part (mean (eval (Y ∘ some) h)) b:ℂ) := by
  have he : Y none = algebraMap ℂ (Square d) Complex.I := by
    rw [hy,Algebra.algebraMap_eq_smul_one]
  rw [matrix_expression,ring_component Y he,← matrix_expression,← component_number]
  split
  · rw [mean_scale,mean_sub,star_eq_conjTranspose,mean_adj]
  · rw [mean_scale,star_eq_conjTranspose]
    have ha (A B : Square d) : mean (A+B) = mean A + mean B := by
      rw [mean,mean,mean,trace_add,add_div]
    rw [ha,mean_adj]

theorem joint_square (N : κ → Bool → ℕ) (t : κ → Bool → ℚ)
    (h : κ → Expr ι) (X : Table (JointVars ι κ) d) :
    eval X (jointTests N t ε h (.inr (.inl ()))) = X imaginaryUnit * X imaginaryUnit + 1 := by
  simp [jointTests,eval]

theorem joint_cross (N : κ → Bool → ℕ) (t : κ → Bool → ℚ)
    (h : κ → Expr ι) (X : Table (JointVars ι κ) d) (j : JointVars ι κ) :
    eval X (jointTests N t ε h (.inr (.inr j))) = X imaginaryUnit * X j - X j * X imaginaryUnit := by
  rw [jointTests,eval_difference]
  rfl

end BoundaryDomains.Moment
