import Theoretical.Compiler.CompilerLogic

/-!
# All-answer norm saturation for the original compiler

The ambient coefficients are integers. Constants occupy `zero`; all remaining
coefficients and all filler columns are included in the norm. Pins spend exactly
the remaining squared budget. Modulus assumptions are the original no-wrap
inequalities, not Booleanity or extraction conclusions.
-/
namespace NuSeal.Compiler
open scoped BigOperators

/-- Squared coefficient norm, with no reduction of integer representatives. -/
def energy {I : Type*} [Fintype I] (a : I → Int) : Int := ∑ i, a i ^ 2

theorem energy_nonneg {I : Type*} [Fintype I] (a : I → Int) : 0 ≤ energy a :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem energy_coordinate_le {I : Type*} [Fintype I] (a : I → Int) (i : I) :
    a i ^ 2 ≤ energy a :=
  Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem energy_zero_iff {I : Type*} [Fintype I] (a : I → Int) :
    energy a = 0 ↔ ∀ i, a i = 0 := by
  constructor
  · intro h i
    have := energy_coordinate_le a i
    nlinarith [sq_nonneg (a i)]
  · intro h
    simp [energy, h]

theorem integer_le_square (a : Int) : a ≤ a ^ 2 := by
  by_cases h : a ≤ 0
  · nlinarith [sq_nonneg a]
  · have ha : 1 ≤ a := by omega
    nlinarith

theorem pair_min_energy (a b : Int) (h : a + b = 1) : 1 ≤ a ^ 2 + b ^ 2 := by
  have := integer_le_square a
  have := integer_le_square b
  omega

theorem pair_energy_one_boolean (a b : Int) (hsum : a + b = 1)
    (hnorm : a ^ 2 + b ^ 2 ≤ 1) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  have ha : 0 ≤ a ∧ a ≤ 1 := by
    constructor
    · by_contra h
      have : a ≤ -1 := by omega
      nlinarith [sq_nonneg b]
    · by_contra h
      have : 2 ≤ a := by omega
      nlinarith [sq_nonneg b]
  omega

structure Answer (V P F K : Type*) where
  positive : V → K → Int
  negative : V → K → Int
  pins : P → K → Int
  filler : F → K → Int

def Answer.pairEnergy {V P F K : Type*} [Fintype K]
    (a : Answer V P F K) (i : V) : Int :=
  ∑ k, (a.positive i k ^ 2 + a.negative i k ^ 2)

def Answer.pinEnergy {V P F K : Type*} [Fintype P] [Fintype K]
    (a : Answer V P F K) : Int := ∑ p, energy (a.pins p)

def Answer.fillerEnergy {V P F K : Type*} [Fintype F] [Fintype K]
    (a : Answer V P F K) : Int := ∑ f, energy (a.filler f)

def Answer.normSq {V P F K : Type*}
    [Fintype V] [Fintype P] [Fintype F] [Fintype K]
    (a : Answer V P F K) : Int :=
  (∑ i, a.pairEnergy i) + a.pinEnergy + a.fillerEnergy

theorem Answer.pairEnergy_nonneg {V P F K : Type*} [Fintype K]
    (a : Answer V P F K) (i : V) : 0 ≤ a.pairEnergy i :=
  Finset.sum_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem Answer.pinEnergy_nonneg {V P F K : Type*} [Fintype P] [Fintype K]
    (a : Answer V P F K) : 0 ≤ a.pinEnergy :=
  Finset.sum_nonneg (fun _ _ => energy_nonneg _)

theorem Answer.fillerEnergy_nonneg {V P F K : Type*} [Fintype F] [Fintype K]
    (a : Answer V P F K) : 0 ≤ a.fillerEnergy :=
  Finset.sum_nonneg (fun _ _ => energy_nonneg _)

theorem Answer.pair_coordinate_le {V P F K : Type*} [Fintype K]
    (a : Answer V P F K) (i : V) (k : K) :
    a.positive i k ^ 2 + a.negative i k ^ 2 ≤ a.pairEnergy i :=
  Finset.single_le_sum (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (Finset.mem_univ k)

theorem Answer.pairEnergy_le_norm {V P F K : Type*}
    [Fintype V] [Fintype P] [Fintype F] [Fintype K]
    (a : Answer V P F K) (i : V) : a.pairEnergy i ≤ a.normSq := by
  have h : a.pairEnergy i ≤ ∑ j, a.pairEnergy j :=
    Finset.single_le_sum (fun j _ => a.pairEnergy_nonneg j) (Finset.mem_univ i)
  have := a.pinEnergy_nonneg
  have := a.fillerEnergy_nonneg
  unfold Answer.normSq
  omega

theorem Answer.pin_coordinate_le_norm {V P F K : Type*}
    [Fintype V] [Fintype P] [Fintype F] [Fintype K]
    (a : Answer V P F K) (p : P) (k : K) : a.pins p k ^ 2 ≤ a.normSq := by
  have h := energy_coordinate_le (a.pins p) k
  have h' : energy (a.pins p) ≤ a.pinEnergy :=
    Finset.single_le_sum (fun j _ => energy_nonneg (a.pins j)) (Finset.mem_univ p)
  have hp : 0 ≤ ∑ i, a.pairEnergy i :=
    Finset.sum_nonneg (fun i _ => a.pairEnergy_nonneg i)
  have := a.fillerEnergy_nonneg
  unfold Answer.normSq
  omega

theorem Answer.pair_abs_le {V P F K : Type*}
    [Fintype V] [Fintype P] [Fintype F] [Fintype K]
    (a : Answer V P F K) (B : Int) (hB : 0 ≤ B) (hn : a.normSq ≤ B ^ 2)
    (i : V) (k : K) : |a.positive i k| ≤ B ∧ |a.negative i k| ≤ B := by
  have h := le_trans (a.pair_coordinate_le i k) (a.pairEnergy_le_norm i)
  constructor <;>
    nlinarith [sq_abs (a.positive i k), sq_abs (a.negative i k),
      abs_nonneg (a.positive i k), abs_nonneg (a.negative i k),
      sq_nonneg (a.positive i k), sq_nonneg (a.negative i k)]

theorem Answer.pin_abs_le {V P F K : Type*}
    [Fintype V] [Fintype P] [Fintype F] [Fintype K]
    (a : Answer V P F K) (B : Int) (hB : 0 ≤ B) (hn : a.normSq ≤ B ^ 2)
    (p : P) (k : K) : |a.pins p k| ≤ B := by
  have h := a.pin_coordinate_le_norm p k
  nlinarith [sq_abs (a.pins p k), abs_nonneg (a.pins p k)]

/-- Constant-coordinate embedding used for both complementary-pair and pin rows. -/
def constantCoeff {K : Type*} [DecidableEq K] (zero : K) (a : Int) (k : K) : Int :=
  if k = zero then a else 0

theorem constantCoeff_energy {K : Type*} [Fintype K] [DecidableEq K]
    (zero : K) (a : Int) : energy (constantCoeff zero a) = a ^ 2 := by
  simp [energy, constantCoeff]

/-- Every modular pair row lifts coefficient by coefficient before Booleanity. -/
theorem Answer.lift_pair_rows {V P F K : Type*}
    [Fintype V] [Fintype P] [Fintype F] [Fintype K] [DecidableEq K]
    (a : Answer V P F K) (zero : K) (q B : Int)
    (hB : 0 ≤ B) (hq : 2 * B + 1 < q) (hn : a.normSq ≤ B ^ 2)
    (hrows : ∀ i k, Int.ModEq q (a.positive i k + a.negative i k)
      (constantCoeff zero 1 k)) :
    ∀ i k, a.positive i k + a.negative i k = constantCoeff zero 1 k := by
  intro i k
  have h := a.pair_abs_le B hB hn i k
  have ha := (abs_le.mp h.1)
  have hb := (abs_le.mp h.2)
  apply congruence_lift q _ _ (by omega) (hrows i k)
  rw [abs_lt]
  by_cases hk : k = zero
  · simp only [constantCoeff, ite_eq_left hk]
    omega
  · simp only [constantCoeff, ite_eq_right hk]
    omega

/-- Every modular pin row lifts before the norm is saturated. -/
theorem Answer.lift_pin_rows {V P F K : Type*}
    [Fintype V] [Fintype P] [Fintype F] [Fintype K] [DecidableEq K]
    (a : Answer V P F K) (zero : K) (pin : P → Int) (q B : Int)
    (hB : 0 ≤ B) (hq : 2 * B + 1 < q) (hn : a.normSq ≤ B ^ 2)
    (hpin : ∀ p, |pin p| ≤ B)
    (hrows : ∀ p k, Int.ModEq q (a.pins p k) (constantCoeff zero (pin p) k)) :
    ∀ p k, a.pins p k = constantCoeff zero (pin p) k := by
  intro p k
  have ha := abs_le.mp (a.pin_abs_le B hB hn p k)
  have hp := abs_le.mp (hpin p)
  apply congruence_lift q _ _ (by omega) (hrows p k)
  rw [abs_lt]
  by_cases hk : k = zero
  · simp only [constantCoeff, ite_eq_left hk]
    omega
  · simp only [constantCoeff, ite_eq_right hk]
    omega

/-- Pins leave exactly one unit per pair. This forces every constant pair to
be Boolean, all nonconstant pair coefficients to vanish, and all filler to vanish. -/
theorem Answer.norm_saturation {V P F K : Type*}
    [Fintype V] [Fintype P] [Fintype F] [Fintype K] [DecidableEq K]
    (a : Answer V P F K) (zero : K) (pin : P → Int) (B : Int)
    (hpairs : ∀ i k, a.positive i k + a.negative i k = constantCoeff zero 1 k)
    (hpins : ∀ p k, a.pins p k = constantCoeff zero (pin p) k)
    (hbudget : energy pin + Fintype.card V = B ^ 2)
    (hn : a.normSq ≤ B ^ 2) :
    (∀ i, (a.positive i zero = 0 ∧ a.negative i zero = 1) ∨
      (a.positive i zero = 1 ∧ a.negative i zero = 0)) ∧
    (∀ i k, k ≠ zero → a.positive i k = 0 ∧ a.negative i k = 0) ∧
    (∀ f k, a.filler f k = 0) := by
  classical
  have hpinenergy : a.pinEnergy = energy pin := by
    simp [Answer.pinEnergy, energy, hpins, constantCoeff]
  have hpairmin : ∀ i, 1 ≤ a.pairEnergy i := by
    intro i
    have hs := hpairs i zero
    simp [constantCoeff] at hs
    exact le_trans (pair_min_energy _ _ hs) (a.pair_coordinate_le i zero)
  have hexcess : ∀ i, 0 ≤ a.pairEnergy i - 1 := by intro i; have := hpairmin i; omega
  have hsumexcess : ∑ i, (a.pairEnergy i - 1) =
      (∑ i, a.pairEnergy i) - Fintype.card V := by simp [Finset.sum_sub_distrib]
  have hexcessNonneg : 0 ≤ ∑ i, (a.pairEnergy i - 1) :=
    Finset.sum_nonneg (fun i _ => hexcess i)
  have hfill := a.fillerEnergy_nonneg
  have hnorm : (∑ i, (a.pairEnergy i - 1)) + a.fillerEnergy ≤ 0 := by
    unfold Answer.normSq at hn
    rw [hpinenergy] at hn
    omega
  have hexcessZero : ∑ i, (a.pairEnergy i - 1) = 0 := by omega
  have hpairone : ∀ i, a.pairEnergy i = 1 := by
    intro i
    have h : a.pairEnergy i - 1 ≤ ∑ j, (a.pairEnergy j - 1) :=
      Finset.single_le_sum (fun j _ => hexcess j) (Finset.mem_univ i)
    have := hexcess i
    omega
  have hfillzero : a.fillerEnergy = 0 := by omega
  constructor
  · intro i
    apply pair_energy_one_boolean
    · simpa [constantCoeff] using hpairs i zero
    · exact le_trans (a.pair_coordinate_le i zero) (le_of_eq (hpairone i))
  constructor
  · intro i k hk
    have hsum : a.positive i zero ^ 2 + a.negative i zero ^ 2 +
        (a.positive i k ^ 2 + a.negative i k ^ 2) ≤ a.pairEnergy i := by
      have hsub : {zero, k} ⊆ (Finset.univ : Finset K) := by simp
      have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ => add_nonneg (sq_nonneg (a.positive i j)) (sq_nonneg (a.negative i j)))
      simpa [Answer.pairEnergy, hk, Ne.symm hk] using h
    have hmin := pair_min_energy _ _ (by simpa [constantCoeff] using hpairs i zero)
    rw [hpairone i] at hsum
    constructor <;> nlinarith [sq_nonneg (a.positive i k), sq_nonneg (a.negative i k)]
  · intro f k
    have hf : energy (a.filler f) ≤ a.fillerEnergy :=
      Finset.single_le_sum (fun j _ => energy_nonneg (a.filler j)) (Finset.mem_univ f)
    have he : energy (a.filler f) = 0 := by have := energy_nonneg (a.filler f); omega
    exact (energy_zero_iff _).mp he k

end NuSeal.Compiler
