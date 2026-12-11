import Theoretical.Witness.UniformQuantumCircuitModel
import Theoretical.Witness.QuantumOracleCircuit

namespace NPOracle.OracleDiagonal.UniformQuantumCircuit

open QuantumQuery.GateCircuit QuantumOracleCircuit
open Nat.Partrec (Code)
open Filter

variable {G V C : Type} [Encodable G] [Encodable V]

theorem circuitAt_of_generated (library : Library G) (generator : Code) (q : Nat)
    (number : Nat) (raw : CircuitCode) (description : (wires : Nat) × Program library V wires)
    (generated : number ∈ generator.eval q) (decoded : Encodable.decode number = some raw)
    (parsed : readCircuit library raw = some description) :
    circuitAt library generator q = description := by
  classical
  unfold circuitAt
  rw [(Part.toOption_eq_some_iff).mpr generated]
  simp only [Option.bind_some, decoded, parsed, Option.getD_some]

/-- A single Boolean oracle forces an error above one third at arbitrarily
large lengths for every finite program generating polynomial-size circuits
with paid batch count `r(q)` satisfying `r(q) * log (q+1) = o(q)`. -/
theorem uniform_circuit_separation (library : Library G) (verifiers : VerifierLibrary V C) :
    ∃ O : Oracle, ∀ generator : Code, TotalCircuitCode (V := V) library generator →
      PolynomialResources library verifiers generator → SublogRounds (V := V) library generator →
      ∀ floor, ∃ q ≥ floor, score library verifiers generator q O < 2 / 3 := by
  classical
  let Valid := {code : Code // TotalCircuitCode (V := V) library code ∧
    PolynomialResources library verifiers code ∧ SublogRounds (V := V) library code}
  by_cases inhabited : Nonempty Valid
  · let _ : Nonempty Valid := inhabited
    obtain ⟨index, hinj⟩ := exists_injective_nat Valid
    let enumerate := Function.invFun index
    have enumerates : Function.Surjective enumerate := (Function.leftInverse_invFun hinj).surjective
    let circuit (m q : Nat) : (n : Nat) × Program library V n := circuitAt library (enumerate m).val q
    let basis (m q : Nat) := Bits (circuit m q).1
    let trial (m q : Nat) : LayerTrial (basis m q) := (circuit m q).2.toTrial verifiers
    have budgets (m : Nat) : ∃ d cutoff : Nat, ∀ q ≥ cutoff,
        (trial m q).stages ≤ (q + 1) ^ d ∧
        ∀ t < (trial m q).stages,
          ((trial m q).batch t).width ≤ (q + 1) ^ d ∧ ((trial m q).batch t).budget ≤ (q + 1) ^ d := by
      obtain ⟨d, cutoff, bound⟩ := (enumerate m).property.2.1
      refine ⟨d, cutoff, fun q hq => ?_⟩
      have ht := bound q hq
      change (circuit m q).1 ≤ (q + 1) ^ d ∧ (circuit m q).2.gateCount ≤ (q + 1) ^ d ∧
        (circuit m q).2.stages.length ≤ (q + 1) ^ d ∧
          ∀ t < (circuit m q).2.stages.length,
            ((circuit m q).2.stage t).budget verifiers ≤ (q + 1) ^ d ∧
              ((circuit m q).2.stage t).clock verifiers ≤ (q + 1) ^ d at ht
      refine ⟨ht.2.2.1, fun t hstage => ?_⟩
      exact ⟨((circuit m q).2.stage t).layout.width_le.trans ht.1, (ht.2.2.2 t hstage).1⟩
    have rounds (m : Nat) (δ : ℝ) (hδ : 0 < δ) : ∃ cutoff : Nat, ∀ q ≥ cutoff,
        ((trial m q).paidRounds : ℝ) * Real.log ((q : ℝ) + 1) ≤ δ * (q : ℝ) := by
      obtain ⟨cutoff, bound⟩ := (enumerate m).property.2.2 δ hδ
      refine ⟨cutoff, fun q hq => ?_⟩
      change (((circuit m q).2.toTrial verifiers).paidRounds : ℝ) * Real.log ((q : ℝ) + 1) ≤
        δ * (q : ℝ)
      rw [Program.toTrial_paidRounds]
      exact bound q hq
    obtain ⟨O, fail⟩ := growing_round_layer_separation basis trial budgets rounds
    refine ⟨O, fun generator total resources small floor => ?_⟩
    obtain ⟨m, hm⟩ := enumerates ⟨generator, total, resources, small⟩
    have same : (enumerate m).val = generator := congrArg Subtype.val hm
    obtain ⟨q, hq, bad⟩ := fail m floor
    refine ⟨q, hq, ?_⟩
    change ((circuit m q).2.toTrial verifiers).score q O < 2 / 3 at bad
    rw [Program.toTrial_score] at bad
    change score library verifiers (enumerate m).val q O < 2 / 3 at bad
    rw [same] at bad
    exact bad
  · refine ⟨fun _ => false, fun generator total resources small _ => ?_⟩
    exact (inhabited ⟨⟨generator, total, resources, small⟩⟩).elim

theorem one_paid_batch_sublog (library : Library G) (generator : Code)
    (oneBatch : ∀ q, ((circuitAt (V := V) library generator q).2).paidRounds ≤ 1) :
    SublogRounds (V := V) library generator := by
  intro δ hδ
  obtain ⟨start, hstart⟩ := eventually_atTop.mp
    (Real.isLittleO_log_id_atTop.bound (show 0 < δ / 2 by positivity))
  obtain ⟨cutoff, hcutoff⟩ := exists_nat_ge start
  refine ⟨max 1 cutoff, fun q hq => ?_⟩
  have q₁ : 1 ≤ q := (le_max_left _ _).trans hq
  have qcutoff : cutoff ≤ q := (le_max_right _ _).trans hq
  have real_q₁ : (1 : ℝ) ≤ q := by exact_mod_cast q₁
  have qstart : start ≤ (q : ℝ) + 1 := by
    exact hcutoff.trans (by exact_mod_cast (show cutoff ≤ q + 1 by omega))
  have hlog := hstart ((q : ℝ) + 1) qstart
  have hnonneg : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hnonneg, abs_of_nonneg (show 0 ≤ (q : ℝ) + 1 by positivity)] at hlog
  have hround : (((circuitAt (V := V) library generator q).2).paidRounds : ℝ) ≤ 1 := by
    exact_mod_cast oneBatch q
  have hs := mul_le_mul_of_nonneg_right hround hnonneg
  change (((circuitAt (V := V) library generator q).2).paidRounds : ℝ) *
    Real.log ((q : ℝ) + 1) ≤ δ * (q : ℝ)
  rw [one_mul] at hs
  exact hs.trans (hlog.trans (by nlinarith))

end NPOracle.OracleDiagonal.UniformQuantumCircuit
