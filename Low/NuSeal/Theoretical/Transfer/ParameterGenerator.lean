import Theoretical.Transfer.FamilyBudget
import MathlibImports

/-!
The exact source-family generator: the least prime strictly above 16 n²,
and its multiplicative order in the units modulo 512. Bertrand's postulate
and Lagrange's theorem discharge the prime-interval and order-range inputs
of `FamilyBudget`. These are mathematical definitions and proofs; no
executable search implementation or polynomial bit-complexity bound is claimed.
-/
namespace NuSeal

theorem primeAbove_exists (a : Nat) : ∃ q : Nat, q.Prime ∧ a < q := by
  obtain ⟨q, hq, hqa, _⟩ := Nat.exists_prime_lt_and_le_two_mul (a + 1) (by omega)
  exact ⟨q, hq, by omega⟩

/-- The genuine least-prime rule, with a strict lower endpoint. -/
noncomputable def leastPrimeAbove (a : Nat) : Nat := Nat.find (primeAbove_exists a)

theorem leastPrimeAbove_prime (a : Nat) : (leastPrimeAbove a).Prime :=
  (Nat.find_spec (primeAbove_exists a)).1

theorem lt_leastPrimeAbove (a : Nat) : a < leastPrimeAbove a :=
  (Nat.find_spec (primeAbove_exists a)).2

theorem leastPrimeAbove_le (a q : Nat) (hq : q.Prime) (ha : a < q) :
    leastPrimeAbove a ≤ q := Nat.find_min' (primeAbove_exists a) ⟨hq, ha⟩

/-- Excluding the composite upper endpoint makes Bertrand's bound strict. -/
theorem leastPrimeAbove_lt_twice (a : Nat) (ha : 2 ≤ a) :
    leastPrimeAbove a < 2 * a := by
  obtain ⟨q, hq, hqa, hqhi⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
  have hne : q ≠ 2 * a := by
    intro heq
    exact (Nat.not_prime_mul (by decide : 2 ≠ 1) (by omega : a ≠ 1)) (heq ▸ hq)
  exact lt_of_le_of_lt (leastPrimeAbove_le a q hq hqa) (by omega)

/-- The source modulus exactly as specified in the original growth family. -/
noncomputable def sourcePrime (N : Nat) : Nat :=
  leastPrimeAbove (16 * (512 * N ^ 2) ^ 2)

theorem source_prime_threshold_identity (N : Nat) :
    16 * (512 * N ^ 2) ^ 2 = 2 ^ 22 * N ^ 4 := by ring

theorem sourcePrime_is_minimum (N : Nat) :
    (sourcePrime N).Prime ∧ 16 * (512 * N ^ 2) ^ 2 < sourcePrime N ∧
      ∀ q : Nat, q.Prime → 16 * (512 * N ^ 2) ^ 2 < q → sourcePrime N ≤ q := by
  exact ⟨leastPrimeAbove_prime _, lt_leastPrimeAbove _, leastPrimeAbove_le _⟩

theorem sourcePrime_interval (N : Nat) (hN : 16 ≤ N) :
    16 * (512 * N ^ 2) ^ 2 < sourcePrime N ∧
      sourcePrime N < 32 * (512 * N ^ 2) ^ 2 := by
  refine ⟨lt_leastPrimeAbove _, ?_⟩
  have ht : 2 ≤ 16 * (512 * N ^ 2) ^ 2 := by
    have hs : 0 < (512 * N ^ 2) ^ 2 :=
      Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
    omega
  have h := leastPrimeAbove_lt_twice (16 * (512 * N ^ 2) ^ 2) ht
  simpa only [sourcePrime, ← Nat.mul_assoc] using h

theorem sourcePrime_odd (N : Nat) (hN : 16 ≤ N) : Odd (sourcePrime N) := by
  have hlo := (sourcePrime_interval N hN).1
  have ht : 2 ≤ 16 * (512 * N ^ 2) ^ 2 := by
    have hs : 0 < (512 * N ^ 2) ^ 2 :=
      Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
    omega
  exact ((sourcePrime_is_minimum N).1.eq_two_or_odd').resolve_left (by omega)

theorem sourcePrime_coprime (N : Nat) (hN : 16 ≤ N) :
    (sourcePrime N).Coprime 512 := by
  have hc := (sourcePrime_odd N hN).coprime_two_right
  have hp := hc.pow_right 9
  norm_num at hp
  exact hp

/-- The residue of the source prime, as an actual unit modulo 512. -/
noncomputable def sourcePrimeUnit (N : Nat) (hN : 16 ≤ N) : (ZMod 512)ˣ :=
  ZMod.unitOfCoprime (sourcePrime N) (sourcePrime_coprime N hN)

/-- Exact multiplicative order, not an independently chosen surrogate. -/
noncomputable def sourceOrder (N : Nat) (hN : 16 ≤ N) : Nat :=
  orderOf (sourcePrimeUnit N hN)

theorem units_mod_512_card : Fintype.card (ZMod 512)ˣ = 256 := by
  rw [ZMod.card_units_eq_totient]
  have h := Nat.totient_prime_pow_succ Nat.prime_two 8
  norm_num at h
  exact h

theorem sourceOrder_eq_orderOf_residue (N : Nat) (hN : 16 ≤ N) :
    sourceOrder N hN = orderOf (sourcePrime N : ZMod 512) := by
  simpa only [sourceOrder, sourcePrimeUnit, ZMod.coe_unitOfCoprime] using
    (orderOf_units (y := sourcePrimeUnit N hN)).symm

theorem sourceOrder_pos (N : Nat) (hN : 16 ≤ N) : 0 < sourceOrder N hN :=
  orderOf_pos _

theorem sourceOrder_dvd_256 (N : Nat) (hN : 16 ≤ N) : sourceOrder N hN ∣ 256 := by
  rw [← units_mod_512_card]
  exact orderOf_dvd_card

theorem sourceOrder_le_256 (N : Nat) (hN : 16 ≤ N) : sourceOrder N hN ≤ 256 :=
  Nat.le_of_dvd (by decide) (sourceOrder_dvd_256 N hN)

/-- This characterizes the order using powers of q's residue, hence gives the
usual modular multiplicative order and its exact minimality. -/
theorem sourceOrder_dvd_iff (N : Nat) (hN : 16 ≤ N) (e : Nat) :
    sourceOrder N hN ∣ e ↔ (sourcePrime N : ZMod 512) ^ e = 1 := by
  change orderOf (sourcePrimeUnit N hN) ∣ e ↔ _
  rw [orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h
    have hv := congrArg (fun u : (ZMod 512)ˣ => (u : ZMod 512)) h
    simpa [sourcePrimeUnit] using hv
  · intro h
    apply Units.ext
    simpa [sourcePrimeUnit] using h

theorem sourceOrder_is_minimum (N : Nat) (hN : 16 ≤ N) :
    0 < sourceOrder N hN ∧
      (sourcePrime N : ZMod 512) ^ sourceOrder N hN = 1 ∧
      ∀ e : Nat, 0 < e → (sourcePrime N : ZMod 512) ^ e = 1 → sourceOrder N hN ≤ e := by
  refine ⟨sourceOrder_pos N hN, (sourceOrder_dvd_iff N hN _).mp (dvd_refl _), ?_⟩
  intro e he hpow
  exact Nat.le_of_dvd he ((sourceOrder_dvd_iff N hN e).mpr hpow)

/-- All subsequent widths, radii, and scales use the unchanged exact formulas
from `SourceParameters`, with q and f now fixed by the original generator. -/
noncomputable def generatedSourceParameters (N : Nat) (hN : 16 ≤ N) : SourceParameters :=
  ⟨N, sourcePrime N, sourceOrder N hN⟩

/-- None of the prime-interval or order-range assumptions is left to a caller. -/
theorem generatedSourceParameters_conditions (N : Nat) (hN : 16 ≤ N) :
    let p := generatedSourceParameters N hN
    0 < p.f ∧ p.f ≤ 256 ∧ 16 * p.n ^ 2 < p.q ∧ p.q < 32 * p.n ^ 2 := by
  exact ⟨sourceOrder_pos N hN, sourceOrder_le_256 N hN, sourcePrime_interval N hN⟩

/-- The CRT-count division is exact for the generated multiplicative order. -/
theorem generated_source_crt_exact (N : Nat) (hN : 16 ≤ N) :
    let p := generatedSourceParameters N hN
    p.crtCount * p.f = 256 := by
  exact Nat.div_mul_cancel (sourceOrder_dvd_256 N hN)

theorem generated_source_radius_budget (N : Nat) (hN : 16 ≤ N) :
    let p := generatedSourceParameters N hN
    4 * p.radius < 11 * p.n := by
  dsimp only
  have h := generatedSourceParameters_conditions N hN
  exact source_radius_budget _ hN h.1 h.2.1 (by omega) h.2.2.2

/-- Both nonwrap inequalities for the genuine generated family, with no
remaining prime-search or multiplicative-order assumptions. -/
theorem generated_source_nonwrap (N : Nat) (hN : 16 ≤ N) (r : Nat)
    (hr : r ≤ 512 * N ^ 2) :
    let p := generatedSourceParameters N hN
    0 < (p.q : Int) ∧
      ((p.scale : Int) + 1) * p.radius < p.q ∧
      (r : Int) * p.radius + 1 < p.q := by
  dsimp only
  have h := generatedSourceParameters_conditions N hN
  exact source_family_nonwrap _ hN h.1 h.2.1 h.2.2.1 h.2.2.2 r hr

end NuSeal
