import Theoretical.Inverse.ClockAudit.PowerUpper
import Theoretical.Inverse.RationalPath.PathBounds
import Theoretical.Inverse.ClockAudit.ReadoutScale

/-! # Two-sided power progress for every rational trajectory -/

noncomputable section
namespace BoundaryDomains.Clock

open Filter Asymptotics
open scoped Topology

variable {p q : ℕ} {γ b C x y : ℝ}

theorem Trajectory.increment_bounds (a : Trajectory p q) (hq : 0 < q) (hp : q < p)
    (j : ℕ) :
    let γ := (p:ℝ)/q
    let C := scale p q
    (1-C)*(a.ρ j:ℝ) ≤ a.ρ (j+1) ∧
      (γ-1)*stepSize p ≤ (a.ρ (j+1):ℝ)^(1-γ)-(a.ρ j:ℝ)^(1-γ) ∧
      (a.ρ (j+1):ℝ)^(1-γ)-(a.ρ j:ℝ)^(1-γ) ≤ (γ-1)*C*(1-C)^(-γ) := by
  obtain ⟨hg,hc,hc'⟩ := scale_bounds hq hp
  have hb : 0 < stepSize p := (clock_constants hq hp.le).1
  obtain ⟨hpos,hl,hu⟩ := a.decrease hq hp.le j
  have hx : 0 < (a.ρ j:ℝ) := by exact_mod_cast a.positive j
  have hx' : (a.ρ j:ℝ) ≤ 1 := by exact_mod_cast a.bounded j
  have hy : 0 < (a.ρ (j+1):ℝ) := by exact_mod_cast a.positive (j+1)
  obtain ⟨hr,he⟩ := upper_increment hg hc (by linarith) hx hx' hy (sub_pos.mp hpos) hu
  exact ⟨hr,le_sub_iff_add_le'.mpr (power_step hg hb hy hl hx),he⟩

theorem Trajectory.power_bounds (a : Trajectory p q) (hq : 0 < q) (hp : q < p)
    (n : ℕ) :
    let γ := (p:ℝ)/q
    let C := scale p q
    1+n*((γ-1)*stepSize p) ≤ (a.ρ n:ℝ)^(1-γ) ∧
      (a.ρ n:ℝ)^(1-γ) ≤ 1+n*((γ-1)*C*(1-C)^(-γ)) := by
  induction n with
  | zero => simp [a.start]
  | succ n ih =>
    obtain ⟨_,hl,hu⟩ := a.increment_bounds hq hp n
    dsimp only at ih ⊢
    rw [Nat.cast_succ]
    constructor <;> linarith [ih.1,ih.2]

end BoundaryDomains.Clock
