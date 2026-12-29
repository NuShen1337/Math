import Theoretical.Foundations.RankObstruction.MetricTriangle

/-! # The energy estimate with all three forms fixed -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ} {G : Type} [Group G]
variable {X : Type} [Group X] {i j : X →* G} {c : X → X →* G}
variable {ρ σ τ : G →* Sq d} {A B C : Sq d}

variable [Fintype G] [Fintype X] [NeZero d]

theorem CentralPair.stationary_energy (hc : CentralPair i j c)
    {p m : ℕ} (hp : Nat.Prime p) (hn : Fintype.card X = p^m) (hbnd : 46080^2 ≤ p)
    {δ η : ℝ} (hd : 0 ≤ δ) (he : 0 < η)
    (ht : Adjacent i j ρ σ δ) (hu : Adjacent i j σ τ δ) (hv : Adjacent i j τ ρ δ)
    (ha : Admissible ρ A) (hb : Admissible σ B) (hk : Admissible τ C)
    (h1 : Stationary ρ A B C η) (h2 : Stationary σ B C A η) (h3 : Stationary τ C A B η) :
    energy A B + energy B C + energy C A ≤ 2^42*(δ+η) := by
  have h₁ := hc.cross_bound hp hn hbnd hd ht hv ha hb hk h1
  have h₂ := hc.cross_bound hp hn hbnd hd hu ht hb hk ha h2
  have h₃ := hc.cross_bound hp hn hbnd hd hv hu hk ha hb h3
  rw [energy_comm A C] at h₁
  rw [energy_comm B A] at h₂
  rw [energy_comm C B] at h₃
  have hma := energy_pos ha.1 hb.1
  have hmb := energy_pos hb.1 hk.1
  have hmc := energy_pos hk.1 ha.1
  have hm := mul_le_mul_of_nonneg_left (root_sum hma hmb hmc) (Real.sqrt_nonneg δ)
  let E := energy A B + energy B C + energy C A
  have hE : 0 ≤ E := add_nonneg (add_nonneg hma hmb) hmc
  refine trace_to_metric (err := Real.sqrt δ * Real.sqrt E) ha.1 hb.1 hk.1 hd he.le ?_ ?_
  · unfold E
    linarith
  · rw [mul_pow,Real.sq_sqrt hd,Real.sq_sqrt hE]

theorem CentralPair.near_energy (hc : CentralPair i j c)
    {p m : ℕ} (hp : Nat.Prime p) (hn : Fintype.card X = p^m) (hbnd : 46080^2 ≤ p)
    {δ η : ℝ} (hd : 0 ≤ δ) (he : 0 < η)
    (ht : Adjacent i j ρ σ δ) (hu : Adjacent i j σ τ δ) (hv : Adjacent i j τ ρ δ)
    (ha : Admissible ρ A) (hb : Admissible σ B) (hk : Admissible τ C)
    (h1 : NearAt ρ A B C (η/2)) (h2 : NearAt σ B C A (η/2)) (h3 : NearAt τ C A B (η/2)) :
    energy A B + energy B C + energy C A ≤ 2^42*(δ+η) := by
  exact hc.stationary_energy hp hn hbnd hd he ht hu hv ha hb hk
    (nearAt_stationary ha hb.1 hk.1 h1) (nearAt_stationary hb hk.1 ha.1 h2)
    (nearAt_stationary hk ha.1 hb.1 h3)

end BoundaryDomains.Forms
