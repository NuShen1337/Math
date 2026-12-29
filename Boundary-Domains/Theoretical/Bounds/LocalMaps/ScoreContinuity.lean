import Theoretical.Bounds.LocalMaps.ConditionalContinuity
import Theoretical.Bounds.FixedPoint.CubeLift
import Theoretical.Bounds.Binary.ParentWeights
import Theoretical.Bounds.Compression.Energy

/-! # A continuous map of the finite cube of predictions -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {V E : Type} [Fintype E] {l r j : E → V}
  {q : Block ℝ k 1} {W : E → Weight A}

theorem forecast_continuous (x : Word (Grid m k K)) (v : V) :
    Continuous fun b : Belief V (Grid m k K) => forecast b x v := by
  apply continuous_matrix
  intro i j
  simp only [forecast,of_apply]
  fun_prop

theorem loss_continuous {B : Type} [TopologicalSpace B] {f g : B → Block ℝ m k}
    (hf : Continuous f) (hg : Continuous g) (q : Block ℝ k 1) :
    Continuous fun b => loss (f b) (g b) q := by
  have hh : Continuous fun X : Block ℝ m 1 => len X := energy_continuous.sqrt
  exact ((energy_continuous.comp (hf.sub hg)).add
    (((hh.comp (hf.matrix_mul continuous_const)).sub continuous_const).pow 2)).add
      (((hh.comp (hg.matrix_mul continuous_const)).sub continuous_const).pow 2)

theorem update_continuous [Nonempty E] (l r : E → V) (q : E → Block ℝ k 1) (m K : ℕ) :
    Continuous (update (m:=m) (K:=K) l r q) := by
  have h (e : E) (x : Word (Grid m k K)) :
      Continuous fun b => select l r q b e x := by
    exact gibbs_continuous _ _ (fun i => loss_continuous (forecast_continuous x (l i))
      (forecast_continuous x (r i)) (q i)) e
  refine continuous_pi fun i => bias_continuous (fun b => weightsAt l r (select l r q b) i.1)
    (fun b => weights_positive (fun e x => gibbs_positive _ _ e) l r i.1)
    (weights_continuous l r _ h i.1) i.2.1 i.2.2

theorem fixed_rule [Nonempty E] [Fintype V]
    (l r : E → V) (q : E → Block ℝ k 1) (m K : ℕ) :
    ∃ b : Belief V (Grid m k K), ∀ x v,
      forecast b x v = sample (weightsAt l r (select l r q b) v) x := by
  obtain ⟨b,hb⟩ := Preference.cube_point _ (update_continuous l r q m K) (fun b i =>
    bias_bound (weights_positive (fun e x => gibbs_positive _ _ e) l r i.1) i.2.1 i.2.2)
  refine ⟨b,fun x v => ?_⟩
  ext i j
  simp only [forecast,sample,of_apply,signal]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [← show bias (weightsAt l r (select l r q b) v) (i,j,z) x = b (v,(i,j,z),x)
    from congrFun hb (v,(i,j,z),x)]

end BoundaryDomains.Bounds.Local
