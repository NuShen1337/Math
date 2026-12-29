import Theoretical.Foundations.DiagonalGame.ActiveOutcomes
import Theoretical.Foundations.DiagonalGame.OutcomeWeights
import Paper.Foundations.Dedicated.PentagonGain

/-! # From the measured correlations to a lower bound on the entangled value -/

noncomputable section
namespace BoundaryDomains.Diagonal

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Bounds
open scoped Matrix

variable {V : Type} [Fintype V] {a b k : ℕ} {P : Table V a}
variable {E : V → V → Prop}

theorem selector_mem (E : V → V → Prop) (k : ℕ) (ha : 0 < a)
    (hp : ∀ v, IsProjection (P v)) :
    Dedicated.success E P k ∈ entangledScores E k := by
  let : NeZero a := ⟨ha.ne'⟩
  exact ⟨a,a,1,one_ne_zero,select P,fun x i => (select P x i)ᵀ,
    fun x => (selector_complete hp x).1,fun x => (selector_complete hp x).2,
    selector_average E P k⟩

theorem entangled_lower (he : ∀ x y, E x y → ¬ E y x)
    (hn : 0 < Fintype.card V + k) :
    let N : ℝ := Fintype.card V + k
    1 - 1/N + beta E 2/N^2 ≤ sSup (entangledScores E k) := by
  let n : ℝ := Fintype.card V + k
  have hpos : 0 < n := by unfold n; exact_mod_cast hn
  change 1 - 1/n + beta E 2/n^2 ≤ _
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  apply csSup_le (rewardedScores_nonempty E 2)
  rintro s ⟨d,hd,P,hp,rfl⟩
  have ht := le_csSup (bounded_game E k) (selector_mem E k hd hp)
  rw [Dedicated.uniform_success k hn he hp] at ht
  exact (div_le_iff₀ (by positivity : 0 < n^2)).mp (le_sub_iff_add_le.mpr
    (by rw [add_comm]; exact ht))

theorem packing_lower (he : ∀ x y, E x y → ¬ E y x)
    (hn : 0 < Fintype.card V + k) :
    let N : ℝ := Fintype.card V + k
    1 - 1/N + strict .complex E/N^2 ≤ sSup (entangledScores E k) := by
  refine le_trans ?_ (entangled_lower he hn)
  exact add_le_add_right (div_le_div_of_nonneg_right
    ((strict_le_soft _ _).trans (soft_le_beta _ (by norm_num))) (sq_nonneg _)) _

open BoundaryDomains.Cycle

theorem pentagon_margin {N : ℕ} (hn : 5 ≤ N) :
    let w := sSup (entangledScores (edges 2) (N-5))
    (1-1/(N:ℝ) + (5*(1+Real.sqrt 5)/8)/(N:ℝ)^2) ≤ w ∧
      (5*Real.sqrt 5-11)/(8*(N:ℝ)^2) ≤ w - (1-1/(N:ℝ) + 2/(N:ℝ)^2) ∧
      1-1/(N:ℝ) + 2/(N:ℝ)^2 < w := by
  have ht := le_csSup (bounded_game (edges 2) (N-5))
    (selector_mem (edges 2) (N-5) (by decide : 0 < 2) (fun v => plane_proj (k:=2) v))
  have hex := (Dedicated.winning_pentagon hn).2.1
  have hh := (Dedicated.winning_pentagon hn).2.2.1
  rw [(pentagon .complex).1] at hh
  refine ⟨hex.symm.le.trans ht,?_,hh.trans_le ht⟩
  rw [le_sub_iff_add_le]
  apply le_trans _ (hex.symm.le.trans ht)
  apply le_of_eq
  ring

end BoundaryDomains.Diagonal
