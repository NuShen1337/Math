import Theoretical.Games.GameComplexityG2Model
import Theoretical.Games.GameComplexityG3Model

/-! Definitions for G4: `coNEXP₂`, polynomial-factor gap promise problems for
optimal certified rank `μ(F, g)` (general and last-bit), approximators, and
constant padding instances (§16, G.5). -/

namespace NPOracle.GameComplexity

open ThresholdEncoding SATQueryCertificate NondeterministicTime

/-- Complementary nondeterministic exponential time. -/
def coNEXP₂ (L : List Bool → Prop) : Prop :=
  NEXP₂ fun w => ¬ L w

def coNEXP₂Hard (L : List Bool → Prop) : Prop :=
  ∀ source, coNEXP₂ source → PolyReduces source L

def coNEXP₂Complete (L : List Bool → Prop) : Prop :=
  coNEXP₂ L ∧ coNEXP₂Hard L

/-- Polynomial-factor gap promise problem for optimal certified rank `μ(F, g)`. -/
def minRankGap (p : Polynomial Nat) : PromiseProblem where
  yes bits := ∃ I, readMinRank bits = some I ∧ MinRankAtLeast I I.threshold
  no bits := ∃ I, readMinRank bits = some I ∧
    ∀ a, MinRankAtLeast I a → (max 1 (p.eval bits.length)) ^ 2 * a < I.threshold
  disjoint bits := by
    rintro ⟨⟨I, hI, hy⟩, ⟨J, hJ, hn⟩⟩
    obtain rfl : I = J := Option.some.inj (hI.symm.trans hJ)
    have hlt := hn I.threshold hy
    have hge : 1 ≤ (max 1 (p.eval bits.length)) ^ 2 := one_le_pow₀ (le_max_left 1 _)
    have hmul : I.threshold ≤ (max 1 (p.eval bits.length)) ^ 2 * I.threshold :=
      Nat.le_mul_of_pos_left _ hge
    omega

/-- Last-bit restricted polynomial-factor gap promise problem for `μ(F, v_t)`. -/
def minRankLastBitGap (p : Polynomial Nat) : PromiseProblem where
  yes bits := ∃ I, readMinRank bits = some I ∧ I.IsLastBit ∧ MinRankAtLeast I I.threshold
  no bits := ∃ I, readMinRank bits = some I ∧ I.IsLastBit ∧
    ∀ a, MinRankAtLeast I a → (max 1 (p.eval bits.length)) ^ 2 * a < I.threshold
  disjoint bits := by
    rintro ⟨⟨I, hI, _, hy⟩, ⟨J, hJ, _, hn⟩⟩
    obtain rfl : I = J := Option.some.inj (hI.symm.trans hJ)
    have hlt := hn I.threshold hy
    have hge : 1 ≤ (max 1 (p.eval bits.length)) ^ 2 := one_le_pow₀ (le_max_left 1 _)
    have hmul : I.threshold ≤ (max 1 (p.eval bits.length)) ^ 2 * I.threshold :=
      Nat.le_mul_of_pos_left _ hge
    omega

/-- Deterministic polynomial-time `p`-factor approximator for `μ(F, g)` on valid instances. -/
def ApproximatesMinRank (p : Polynomial Nat) (F : Generator) : Prop :=
  ∀ (bits : List Bool) (I : MinRankInstance) (μ : Nat),
    readMinRank bits = some I →
    IsOptimalCertifiedRank I.system I.outputCircuit.eval μ →
    let est := readNat (F.generate bits)
    let f := p.eval bits.length
    μ ≤ f * est ∧ est ≤ f * μ

/-- Deterministic polynomial-time `p`-factor approximator restricted to last-bit instances. -/
def ApproximatesMinRankLastBit (p : Polynomial Nat) (F : Generator) : Prop :=
  ∀ (bits : List Bool) (I : MinRankInstance) (μ : Nat),
    readMinRank bits = some I →
    I.IsLastBit →
    IsOptimalCertifiedRank I.system I.outputCircuit.eval μ →
    let est := readNat (F.generate bits)
    let f := p.eval bits.length
    μ ≤ f * est ∧ est ≤ f * μ

/-- Constant last-bit YES instance (`q = 1`, `f_0 = false`, `g = v_0`, `K = 0`, `μ = 0`). -/
def trivialMinRankYes : MinRankInstance where
  queries := 1
  localCircuit i := BooleanCircuit.constant i.val false
  outputCircuit := BooleanCircuit.projection ⟨0, Nat.zero_lt_one⟩
  threshold := 0

/-- Constant last-bit NO instance (`q = 1`, `f_0 = false`, `g = v_0`, `K = 1`, `μ = 0`). -/
def trivialMinRankNo : MinRankInstance where
  queries := 1
  localCircuit i := BooleanCircuit.constant i.val false
  outputCircuit := BooleanCircuit.projection ⟨0, Nat.zero_lt_one⟩
  threshold := 1

end NPOracle.GameComplexity
