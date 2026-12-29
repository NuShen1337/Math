import Theoretical.Bounds.Volume.MetricStep
import Theoretical.Bounds.Volume.Reciprocal

/-! # Existence of the moving metric and its inverse on each given trajectory -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d}

theorem paired_solution (hq : IsPath P Q) (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i)) :
    ∃ u : ℝ → Square d × Square d, u 0 = (1,1) ∧
      ∀ t ≥ 0, HasDerivAt u (directions (mass (Q t)) (u t)) t := by
  let A := fun t => directions (mass (Q (max t 0)))
  have hl (t : ℝ) : LipschitzWith (Fintype.card V) (A t) := by
    apply directions_lip
    simpa using mass_norm (hp (max t 0) (le_max_right _ _))
  have h0 (t : ℝ) : A t 0 = 0 := by simp [A,directions]
  have hc (x : Square d × Square d) : Continuous fun t => A t x := by
    have hh := mass_cont hq
    exact ((continuous_const (y := (1/2:ℝ))).smul ((continuous_const (y := x.1)).mul hh)).prodMk
      ((continuous_const (y := (-(1/2):ℝ))).smul (hh.mul (continuous_const (y := x.2))))
  obtain ⟨u,hu,hd⟩ := Continuation.global_linear hl h0 hc (1,1)
  exact ⟨u,hu,fun t ht => by simpa only [A,max_eq_left ht] using hd t ht⟩

theorem moving_solution (hq : IsPath P Q) (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i)) :
    ∃ X Y : ℝ → Square d, Transport Q X Y := by
  obtain ⟨u,hu,hd⟩ := paired_solution hq hp
  let X := fun t => (u t).1
  let Y := fun t => (u t).2
  have hx (t) (ht : 0 ≤ t) : HasDerivAt X ((1/2:ℝ) • (X t * mass (Q t))) t :=
    (ContinuousLinearMap.fst ℝ (Square d) (Square d)).hasFDerivAt.comp_hasDerivAt t (hd t ht)
  have hy (t) (ht : 0 ≤ t) : HasDerivAt Y ((-(1/2):ℝ) • (mass (Q t) * Y t)) t :=
    (ContinuousLinearMap.snd ℝ (Square d) (Square d)).hasFDerivAt.comp_hasDerivAt t (hd t ht)
  have h0 : X 0 = 1 := congrArg Prod.fst hu
  have h1 : Y 0 = 1 := congrArg Prod.snd hu
  exact ⟨X,Y,h0,h1,hx,hy,fun t ht => reciprocal (J := fun t => mass (Q t)) h0 h1 hx hy ht⟩

end BoundaryDomains.Bounds.Flow
