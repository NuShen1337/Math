import Theoretical.Inverse.Shared.SharedLower
import Theoretical.Inverse.Matchings.MatchInput

/-! # Order eight times the grid denominator suffices -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

theorem shared_rate (a : IntervalTest) (ha : Isolates a x) (hl : 2 ≤ x) (hr : x < 3) :
    ∀ᶠ n : ℕ in atTop, ∀ F : Coeff, price F (shared a) (8*n) 0 ≤ x + 1/n := by
  have ht : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr ha.inside.2)),
    ht.eventually (gt_mem_nhds (sub_pos.mpr hr)),eventually_gt_atTop 0] with n h₁ h₂ hn
  intro F
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨q,hq,hq',hi⟩ := grid_above hl hn
  have hu : q ≤ a.hi := by exact_mod_cast (show (q:ℝ) ≤ a.hi by linarith)
  have h₀ : 2 ≤ q := by exact_mod_cast hl.trans hq
  have h₃ : q ≤ 3 := by exact_mod_cast (show (q:ℝ) ≤ 3 by linarith)
  obtain ⟨X,hX,he⟩ := rational_sites F a ha hq hu h₀ h₃ hi
  exact (price_le _ _ hX).trans (by rw [he,mul_div_cancel_right₀ _ (by positivity)]; exact hq')

theorem shared_best (F : Coeff) (a : IntervalTest) (ha : Isolates a x)
    (hl : 2 ≤ x) (hr : x < 3) : best F (shared a) 0 = x := by
  exact best_of_rate (by decide : 0 < 8) (fun _ hd => shared_le_price F a ha hd)
    ((shared_rate a ha hl hr).mono fun _ h => h F)

end BoundaryDomains.Program
