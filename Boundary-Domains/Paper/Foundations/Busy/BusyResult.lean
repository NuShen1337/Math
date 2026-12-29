import Paper.Foundations.Busy.BusyConnected
import Paper.Foundations.Busy.BusyComparison
import Paper.Foundations.Busy.BusyDegrees

/-! # Worst dimensions by the number of vertices -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

theorem worst_dimensions {F : Samples} (h : Separated F) (q : Computes Zero query) :
    Computes Zero (fun p : ℕ × Graph => F.member p.1 p.2) ∧
    (∀ n T, F.member n T → T.n = n ∧ T.G.Connected ∧
      (∃ d, 0 < d ∧ T.S d 0 = T.A) ∧
      ∀ z, 0 ≤ z → z ≤ (radius n : ℝ) → T.B z = T.A) ∧
    (∀ b n, IsLeast {d : ℕ | 1 ≤ d ∧ ∀ T, F.member n T → firstOrder b T ≤ d}
      (F.D b n)) ∧
    (∀ b, SameDegree (F.D b) jump ∧ Dominates (F.D b)) ∧
    ∃ ρ σ : ℕ → ℕ, GrowthScale ρ ∧ GrowthScale σ ∧
      ∃ n₀, ∀ n ≥ n₀, BB (ρ n) < F.D .near n ∧
        F.D .near n ≤ F.D .hit n ∧ F.D .hit n ≤ BB (σ n) := by
  exact ⟨h.toUniform.members,fun _ _ => h.member_graph,family_maximum F,
    fun b => ⟨busy_degree h q b,busy_growth h q b⟩,busy_comparison h q⟩

end BoundaryDomains.Effective
