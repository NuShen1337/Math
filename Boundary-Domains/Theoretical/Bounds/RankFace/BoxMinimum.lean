import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Theoretical.Bounds.Compression.Energy
import Statement.Bounds.Budget.HermitianCode

/-! # An extreme point of a trace-minimizing face -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Unitary Module Inertia
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}
variable {t L : ℝ} {X Y : Square d}

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem compact_box (d : ℕ) (hL : 0 ≤ L) :
    IsCompact (Set.Icc 0 (L • (1 : Square d))) := by
  apply (isCompact_closedBall (0 : Square d) L).of_isClosed_subset isClosed_Icc
  intro A h
  rw [Metric.mem_closedBall,dist_zero_right,CStarAlgebra.norm_le_iff_le_algebraMap A hL h.1,
    Algebra.algebraMap_eq_smul_one]
  exact h.2

theorem box_minimum (f : Square d →ₗ[ℝ] Z) (hL : 1 ≤ L) :
    ∃ A : Square d, (0 ≤ A ∧ A ≤ L • (1 : Square d) ∧ f A = f 1) ∧
      A.trace.re ≤ d ∧ ∀ Y : Square d, 0 ≤ Y → Y ≤ L • (1 : Square d) → f Y = f 1 →
        A.trace.re ≤ Y.trace.re ∧ (Y.trace.re = A.trace.re → energy Y ≤ energy A) := by
  let K := Set.Icc 0 (L • (1 : Square d)) ∩ {A | f A = f 1}
  have hK : IsCompact K := (compact_box d (zero_le_one.trans hL)).inter_right
    (isClosed_eq f.continuous_of_finiteDimensional continuous_const)
  have hi : (1 : Square d) ∈ K := by
    refine ⟨⟨zero_le_one,?_⟩,rfl⟩
    simpa only [one_smul] using smul_le_smul_of_nonneg_right hL
      (zero_le_one : (0 : Square d) ≤ 1)
  have hc : Continuous (fun A : Square d => A.trace.re) := by fun_prop
  obtain ⟨B,hb,hmin⟩ := hK.exists_isMinOn ⟨_,hi⟩ hc.continuousOn
  obtain ⟨A,⟨ha,hta⟩,hmax⟩ := (hK.inter_right (isClosed_eq hc
    (continuous_const (y:=B.trace.re)))).exists_isMaxOn ⟨B,hb,rfl⟩ energy_continuous.continuousOn
  change A.trace.re = B.trace.re at hta
  refine ⟨A,⟨ha.1.1,ha.1.2,ha.2⟩,?_,fun Y hy hu hf => ?_⟩
  · rw [hta]
    simpa using hmin hi
  have he : Y ∈ K := ⟨⟨hy,hu⟩,hf⟩
  exact ⟨hta.le.trans (hmin he),fun ht => hmax ⟨he,ht.trans hta⟩⟩

end BoundaryDomains.Bounds.Budget
