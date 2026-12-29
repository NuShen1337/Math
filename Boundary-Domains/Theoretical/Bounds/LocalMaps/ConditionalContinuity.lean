import Theoretical.Bounds.LinearSample.EndpointMass
import Theoretical.Bounds.LocalMaps.ExponentialLaw

/-! # Positive conditional laws depend continuously on the scores -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {V E : Type} [Fintype E] {l r j : E → V}
  {q : Block ℝ k 1} {W : E → Weight A}

theorem gibbs_continuous {B : Type} [TopologicalSpace B] [Nonempty E]
    (t : ℝ) (a : B → E → ℝ) (ha : ∀ e, Continuous fun b => a b e) (e : E) :
    Continuous fun b => gibbs t (a b) e := by
  have hc (i : E) : Continuous fun b => exp (t * a b i) :=
    (continuous_const.mul (ha i)).rexp
  exact (hc e).div (continuous_finsetSum _ (fun i _ => hc i))
    (fun b => (exp_sum_pos t (a b)).ne')

theorem weights_continuous {B : Type} [TopologicalSpace B] (l r : E → V)
    (W : B → E → Weight A) (h : ∀ e x, Continuous fun b => W b e x) (v : V) (x : Word A) :
    Continuous fun b => weightsAt l r (W b) v x := by
  by_cases hp : (incidence l r v).Nonempty
  · simp only [weightsAt,ite_eq_left hp]
    exact continuous_finsetSum _ (fun e _ => h e x)
  simp only [weightsAt,ite_eq_right hp]
  exact continuous_const

variable [Fintype A]

theorem bias_continuous {B : Type} [TopologicalSpace B]
    (w : B → Weight A) (hw : ∀ b x, 0 < w b x)
    (hc : ∀ x, Continuous fun b => w b x) (a : A) (x : Word A) :
    Continuous fun b => bias (w b) a x := by
  have hs (s : Finset (Word A)) : Continuous fun b => ∑ y ∈ s, w b y :=
    continuous_finsetSum _ (fun y _ => hc y)
  exact (continuous_const.mul ((hs _).div (hs _)
    (fun b => (positive_size (hw b) (past a) x).ne'))).sub continuous_const

end BoundaryDomains.Bounds.Local
