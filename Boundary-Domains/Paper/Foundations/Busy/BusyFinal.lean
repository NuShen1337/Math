import Paper.Foundations.RealInput.RealOrder
import Paper.Foundations.Busy.BusyResult
import Paper.Foundations.GameCoding.HaltingGraphs
import Theoretical.Foundations.FiniteTest.EncodeOrder

/-! # Existence of the decidable resource family and both Busy Beaver bounds -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

theorem Separated.equal_endpoints {F : Samples} (h : Separated F) {n : ℕ} {T : Graph}
    (ht : F.member n T) : T.A = T.a := by
  obtain ⟨e,_,_,⟨i⟩⟩ := ht
  have eq : T.a = (F.pad e n).a := by
    simp only [Graph.a,soft,envelope,spectrum,same_scores i]
  rw [eq,same_strict i,h.soft_score]

theorem busy_family (g : MIPHalting) (r : RealInput.Ordinary) :
    ∃ F : Samples, Uniform F ∧
      Computes Zero (fun p : ℕ × Graph => F.member p.1 p.2) ∧
      (∀ n T, F.member n T → T.n = n ∧ T.G.Connected ∧ T.A = T.a ∧
        (∃ d, 0 < d ∧ T.S d 0 = T.A) ∧
        (∀ z, 0 ≤ z → z ≤ (radius n : ℝ) → T.B z = T.A) ∧
        ∀ b, IsLeast {d : ℕ | succeeds b T d} (firstOrder b T)) ∧
      (∀ b n, IsLeast {d : ℕ | 1 ≤ d ∧ ∀ T, F.member n T → firstOrder b T ≤ d}
        (F.D b n)) ∧
      (∀ b, SameDegree (F.D b) jump ∧ Dominates (F.D b)) ∧
      ∃ ρ σ : ℕ → ℕ, GrowthScale ρ ∧ GrowthScale σ ∧
        ∃ n₀, ∀ n ≥ n₀, BB (ρ n) < F.D .near n ∧
          F.D .near n ≤ F.D .hit n ∧ F.D .hit n ≤ BB (σ n) := by
  obtain ⟨F,h⟩ := g.separated
  obtain ⟨hd,hu,hm,hb,hc⟩ := worst_dimensions h (RealInput.finite_order r)
  refine ⟨F,h.toUniform,hd,fun n T ht => ?_,hm,hb,hc⟩
  obtain ⟨hn,hg,he,hv⟩ := hu n T ht
  exact ⟨hn,hg,h.equal_endpoints ht,he,hv,h.member_minimum ht⟩

end BoundaryDomains.Effective
