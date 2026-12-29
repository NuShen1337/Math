import Statement.Inverse.SeriesDegrees.ReadWeight
import Theoretical.Foundations.EffectiveGraphs.GraphRun
import Theoretical.Foundations.Oracle.RatRules

/-! # Computability and positivity of every rational payment -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Controller Finset

variable {U : Graph} {m : ℕ} {ρ : ℚ} {T : ℕ → ℕ} {L : ℕ → Graph}

theorem coefficient_run (ht : Run Zero T) (hl : Run Zero L) :
    Run Zero (coefficient ρ T L) := by
  exact ((Run.const ρ).qpow ht).qdiv (((Run.const 2).qpow ht.succ).qmul hl.order.toRat)

theorem cast_coefficient (i : ℕ) :
    (coefficient ρ T L i:ℝ) = paymentWeight ρ T L i := by
  unfold coefficient paymentWeight
  push_cast
  rfl

theorem coefficient_pos (hs : OneSeries U.G m ρ T L) (i : ℕ) :
    0 < coefficient ρ T L i := by
  have h := hs.positive
  have hn := hs.size i
  unfold coefficient
  positivity

theorem cast_fixedPart (m : ℕ) (ρ : ℚ) :
    (fixedPart m ρ:ℝ) = (m:ℝ)-2-1/(2-(ρ:ℝ)) := by
  unfold fixedPart
  push_cast
  rfl

theorem payment_bound (hs : OneSeries U.G m ρ T L) (i : ℕ) :
    paymentWeight ρ T L i * graphSize (L i) ≤ (1/2:ℝ)^i := by
  have h₁ : (0:ℝ) < ρ := Rat.cast_pos.mpr hs.positive
  have h₂ : (ρ:ℝ) < 1 := by exact_mod_cast hs.small
  have hn : (0:ℝ) < (L i).n := by exact_mod_cast hs.size i
  have ho : i ≤ T i + 1 := (hs.dates.id_le i).trans (Nat.le_succ _)
  calc
    _ = (ρ:ℝ)^(T i) * (1/2:ℝ)^(T i+1) := by
      unfold paymentWeight graphSize
      rw [div_pow,one_pow]
      field_simp
    _ ≤ 1 * (1/2:ℝ)^(T i+1) :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ h₁.le h₂.le) (by positivity)
    _ ≤ _ := by
      rw [one_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ho

end BoundaryDomains.Effective
