import Paper.Bounds.FlowLimits.Starts
import Paper.Bounds.MetricCuts.TimeCap
import Paper.Foundations.Resources.Stability

/-! # Limits for individual trajectories and the uniform logarithmic remainder -/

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

theorem Run.converges (v : Run E) : ∃ a : ℝ, Tendsto v.reading atTop (𝓝 a) := by
  let f : ℝ → ℝ := fun t => v.reading (max t 0)
  have hm : Antitone f := fun x y h => value_antitone v.solves v.proj
    (Set.mem_Ici.mpr (le_max_right x 0)) (Set.mem_Ici.mpr (le_max_right y 0))
    (max_le_max h le_rfl)
  have hb : BddBelow (Set.range f) := by
    refine ⟨score v.initial,?_⟩
    rintro _ ⟨t,rfl⟩
    exact (v.bounds (le_max_right t 0)).1
  refine ⟨_,(tendsto_atTop_ciInf hm hb).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp [f,ht]

theorem remainder_tendsto (M z : ℝ) :
    Tendsto (fun t : ℝ => M + Real.log (1+1/z)/t) atTop (𝓝 M) := by
  have hl : Tendsto (fun t : ℝ => Real.log (1+1/z)/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa using (tendsto_const_nhds (x := M)).add hl

theorem Run.upper (v : Run E) (hd : v.order ≤ n) (hz : 0 < z) (ht : 0 < T) :
    v.reading T ≤ capped .complex E n z + Real.log (1+1/z)/T := by
  refine (time_cap v.fits v.solves v.proj v.ranks v.positive hz ht).trans
    (add_le_add ?_ le_rfl)
  exact capped_le v.order_pos fun _ ha hb =>
    optimum_le_capped .complex E hz.le ha (hb.trans hd)

end BoundaryDomains.Bounds.Flow
