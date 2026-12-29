import Theoretical.Bounds.Observation.TrialData
import Theoretical.Bounds.Observation.LiftVelocity
import Paper.Bounds.FlowLimits.Starts

/-! # Reduction of a run to its span and preservation of all readings -/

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
open Flow Spectral
open Filter Topology

variable [Fintype V] {T : ℝ}

theorem span_run (u : Run E) :
    ∃ v : Trial E, v.order ≤ u.order ∧ totalRank v.initial = totalRank u.initial ∧
      score u.initial ≤ score v.initial ∧ ∀ t ≥ 0, v.toRun.reading t = u.reading t := by
  obtain ⟨n,U,B,hi,hb,hf,he,hr,hn⟩ := compress_start u.fits
  have hg : 0 < totalRank B := hr.symm ▸ u.positive
  have hd : 0 < n := hf ▸ initial_rank_pos hb.proj hg
  obtain ⟨Q,hq,ht⟩ := flow_exists hb.proj hd hg
  have hs : IsPath B Q := ⟨hq,fun t h => (ht t h).1⟩
  have hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i) := fun t h i => ((ht t h).2.1 i).1
  let w : Run E := ⟨n,B,Q,hd,hg,hb,hs,hp,fun t h i => ((ht t h).2.1 i).2⟩
  obtain ⟨v,hv⟩ := prepare w hf
  have ho : v.order = n := congrArg Run.order hv
  have ht' (t : ℝ) (ht : 0 ≤ t) : w.reading t = u.reading t := by
    have hl := lift_path hi hs
    rw [he] at hl
    have hy := projection_uniqueness hl u.solves
      (fun a h i => lift_projection hi (hp a h i)) u.proj ht
    exact (lift_value hi hr (Q t)).symm.trans (congrArg (value u.initial) hy)
  refine ⟨v,ho.le.trans hn,?_,?_,?_⟩
  · rw [hv]; exact hr
  · rw [hv]
    change score u.initial ≤ score B
    rw [score,score,hr]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hn)
  · rw [hv]; exact ht'

end BoundaryDomains.Bounds.Budget
