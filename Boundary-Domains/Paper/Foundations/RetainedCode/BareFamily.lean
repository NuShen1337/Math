import Paper.Foundations.RealInput.RealOrder
import Paper.Foundations.RetainedCode.BareConstant
import Paper.Foundations.Busy.BusyFinal
import Theoretical.Foundations.RefineClock.ClockChange

/-! # One printed game family realizes the intervals and both resource laws -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation Finset
open scoped Classical

variable {A : Type} [Alphabet A] {X : Oracle} {m n d k : ℕ} {G : Arena m n}
variable {H : Games} {e i j : ℕ}

open FiniteTest

/-- One printer supplies the unpadded gap, every padded interval, and
both worst-case dimension functions. -/
theorem MIPHalting.retained_with_gap (g : MIPHalting) (r : RealInput.Ordinary) :
    ∃ H : Games, PrintedGames H ∧ (∀ e, separate (H.arena e)) ∧ Separated H.listed ∧
      (∀ e, let X := H.listed.table e
        H.listed.m e = H.questions e ∧ 0 < H.questions e ∧
        X.n = H.questions e * H.answers e ∧ 0 < X.n ∧
        (Halt e → X.A = (H.questions e:ℝ) ∧ X.a = (H.questions e:ℝ) ∧
          ∃ d, 0 < d ∧ X.S d 0 = (H.questions e:ℝ)) ∧
        (¬Halt e → X.A ≤ X.a ∧ X.a ≤ (H.questions e:ℝ)-1/2)) ∧
      Run Zero H.listedLabel ∧ Numbering H.listed H.listedLabel ∧
      Run Zero (fun u : ℕ × ℕ => H.listed.pad u.1 u.2) ∧
      Computes Zero (fun p : ℕ × Graph => H.listed.member p.1 p.2) ∧
      (∀ e n, H.listed.N e ≤ n →
        let T := H.listed.pad e n
        T.n = n ∧ T.G.Connected ∧ T.a = T.A ∧
        T.A = (if Halt e then 8*(H.questions e:ℝ) else 8*(H.questions e:ℝ)-3) ∧
        (∀ z, 0 ≤ z → z ≤ 1/(4*(n:ℝ)) → T.B z = T.A) ∧
        ∃ d, 0 < d ∧ T.S d 0 = T.A) ∧
      (∀ n T, H.listed.member n T → T.n = n ∧ T.G.Connected ∧ T.A = T.a ∧
        (∃ d, 0 < d ∧ T.S d 0 = T.A) ∧
        (∀ z, 0 ≤ z → z ≤ (radius n : ℝ) → T.B z = T.A) ∧
        ∀ b, IsLeast {d : ℕ | succeeds b T d} (firstOrder b T)) ∧
      (∀ b n, IsLeast {d : ℕ | 1 ≤ d ∧ ∀ T, H.listed.member n T → firstOrder b T ≤ d}
        (H.listed.D b n)) ∧
      (∀ b, SameDegree (H.listed.D b) jump ∧ Dominates (H.listed.D b)) ∧
      (∃ ρ σ : ℕ → ℕ, GrowthScale ρ ∧ GrowthScale σ ∧
        ∃ n₀, ∀ n ≥ n₀, BB (ρ n) < H.listed.D .near n ∧
          H.listed.D .near n ≤ H.listed.D .hit n ∧ H.listed.D .hit n ≤ BB (σ n)) ∧
      ∀ M : Interpreter, Universal M →
        ∃ ρ σ : ℕ → ℕ, GrowthScale ρ ∧ GrowthScale σ ∧
          ∃ n₀, ∀ n ≥ n₀, clockBound M (ρ n) < H.listed.D .near n ∧
            H.listed.D .near n ≤ H.listed.D .hit n ∧
              H.listed.D .hit n ≤ clockBound M (σ n) := by
  obtain ⟨H,hH,hs,h,gap,hl,hc,hp⟩ := g.listed_gap_inputs
  obtain ⟨hd,hu,hm,hb,he⟩ := worst_dimensions h (RealInput.finite_order r)
  refine ⟨H,hH,hs,h,gap,hl,hc,hp,hd,fun e _ => Games.retained_interval (hs e) h,
    fun n T ht => ?_,hm,hb,he,fun M hM => ?_⟩
  · obtain ⟨hn,hg,hA,hv⟩ := hu n T ht
    exact ⟨hn,hg,h.equal_endpoints ht,hA,hv,h.member_minimum ht⟩
  · obtain ⟨ρ,σ,hr,ht,n₀,hdim⟩ := he
    obtain ⟨u,v,h₁,h₂,k,hk⟩ := hM.scales hr ht
    refine ⟨u,v,h₁,h₂,max n₀ k,fun n hn => ?_⟩
    obtain ⟨hL,hQ,hR⟩ := hdim n (le_of_max_le_left hn)
    obtain ⟨hf,hg⟩ := hk n (le_of_max_le_right hn)
    exact ⟨hf.trans_lt hL,hQ,hR.trans hg⟩

theorem MIPHalting.retained_family (g : MIPHalting) (r : RealInput.Ordinary) :
    ∃ H : Games, PrintedGames H ∧ (∀ e, separate (H.arena e)) ∧ Separated H.listed ∧
      Run Zero H.listedLabel ∧ Numbering H.listed H.listedLabel ∧
      Run Zero (fun u : ℕ × ℕ => H.listed.pad u.1 u.2) ∧
      Computes Zero (fun p : ℕ × Graph => H.listed.member p.1 p.2) ∧
      (∀ e n, H.listed.N e ≤ n →
        let T := H.listed.pad e n
        T.n = n ∧ T.G.Connected ∧ T.a = T.A ∧
        T.A = (if Halt e then 8*(H.questions e:ℝ) else 8*(H.questions e:ℝ)-3) ∧
        (∀ z, 0 ≤ z → z ≤ 1/(4*(n:ℝ)) → T.B z = T.A) ∧
        ∃ d, 0 < d ∧ T.S d 0 = T.A) ∧
      (∀ n T, H.listed.member n T → T.n = n ∧ T.G.Connected ∧ T.A = T.a ∧
        (∃ d, 0 < d ∧ T.S d 0 = T.A) ∧
        (∀ z, 0 ≤ z → z ≤ (radius n : ℝ) → T.B z = T.A) ∧
        ∀ b, IsLeast {d : ℕ | succeeds b T d} (firstOrder b T)) ∧
      (∀ b n, IsLeast {d : ℕ | 1 ≤ d ∧ ∀ T, H.listed.member n T → firstOrder b T ≤ d}
        (H.listed.D b n)) ∧
      (∀ b, SameDegree (H.listed.D b) jump ∧ Dominates (H.listed.D b)) ∧
      (∃ ρ σ : ℕ → ℕ, GrowthScale ρ ∧ GrowthScale σ ∧
        ∃ n₀, ∀ n ≥ n₀, BB (ρ n) < H.listed.D .near n ∧
          H.listed.D .near n ≤ H.listed.D .hit n ∧ H.listed.D .hit n ≤ BB (σ n)) ∧
      ∀ M : Interpreter, Universal M →
        ∃ ρ σ : ℕ → ℕ, GrowthScale ρ ∧ GrowthScale σ ∧
          ∃ n₀, ∀ n ≥ n₀, clockBound M (ρ n) < H.listed.D .near n ∧
            H.listed.D .near n ≤ H.listed.D .hit n ∧
              H.listed.D .hit n ≤ clockBound M (σ n) := by
  obtain ⟨H,hH,hs,h,_,hrest⟩ := g.retained_with_gap r
  exact ⟨H,hH,hs,h,hrest⟩

end BoundaryDomains.Effective
