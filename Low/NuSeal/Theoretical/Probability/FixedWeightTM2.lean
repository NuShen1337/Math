import Theoretical.Probability.FixedWeightCircuitSampler

/-! Actual raw-input TM2 runs of the original fixed-weight sampler, with
polynomial framing, clock, and complete-control costs. Public binomial tables
are compiled constants. Uniform table generation and global QPT admission
remain separate obligations, and are not claimed by these theorems. -/
set_option maxHeartbeats 4000000
namespace NuSeal.FixedWeightTM2
open NandArithmetic InnerMatrixScheme ModuloSampler FixedWeightCircuit
open Turing Computability FiniteRealLaw

/-- All literal gates and wire addresses, with the original input/output widths. -/
def literalBudget (n M : Nat) : Nat :=
  n + gateBudget n M * (2 * (n + gateBudget n M) + 3) +
    M * (n + gateBudget n M + 2) + 3

theorem sampler_literalSize_le (c : Config) (hn : 0 < c.n) :
    NandTM2Framing.literalSize (samplerCircuit c hn) ≤ literalBudget c.rankWidth c.m := by
  simpa only [samplerCircuit_gates, literalBudget] using
    NandTM2Framing.literalSize_le (samplerCircuit c hn)

theorem sampler_encodedLength_le (c : Config) (hn : 0 < c.n) (bits : Fin c.rankWidth → Bool) :
    (NandTM2.encodeInput (samplerCircuit c hn) bits).length ≤
      c.rankWidth + literalBudget c.rankWidth c.m := by
  rw [NandTM2.encodeInput_length]
  exact Nat.add_le_add_left (sampler_literalSize_le c hn) c.rankWidth

/-- Complete finite-control table, including finite callback truth tables. -/
theorem sampler_controlSize_le (c : Config) (hn : 0 < c.n) :
    (NandTM2Framing.controlDescription (NandTM2Framing.header c.rankWidth)
      (NandTM2Framing.suffix (samplerCircuit c hn))).length ≤
        433 * (literalBudget c.rankWidth c.m + 30) ^ 2 := by
  exact (NandTM2Framing.circuit_controlDescription_length_le (samplerCircuit c hn)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (sampler_literalSize_le c hn) 30) 2))

/-- Includes moving the actual tape and writing every public circuit literal. -/
theorem sampler_clock_le (c : Config) (hn : 0 < c.n) :
    NandTM2Framing.totalClock (samplerCircuit c hn) ≤
      24 * (c.rankWidth + literalBudget c.rankWidth c.m) ^ 2 := by
  have h := NandTM2Framing.totalClock_le (samplerCircuit c hn) (fun _ => false)
  simp only [List.length_ofFn] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_left (sampler_literalSize_le c hn) c.rankWidth) 2))

/-- The actual machine halts with the original unranking output on each raw tape. -/
def samplerOutputsInTime (c : Config) (hn : 0 < c.n) (bits : Fin c.rankWidth → Bool) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine (samplerCircuit c hn))
      (List.ofFn bits) (some (List.ofFn (sampler c bits)))
        (24 * (c.rankWidth + literalBudget c.rankWidth c.m) ^ 2) where
  steps := NandTM2Framing.totalClock (samplerCircuit c hn)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, samplerCircuit_eval c hn] using
      (NandTM2Framing.outputsInExactTime (samplerCircuit c hn) bits).evals_in_steps
  steps_le_m := sampler_clock_le c hn

/-- Standard mathlib certificate for the exact original fixed-width function. -/
noncomputable def samplerComputableInPolyTime (c : Config) (hn : 0 < c.n) :
    TM2ComputableInPolyTime (NandTM2.vectorEncoding c.rankWidth).encode (NandTM2.vectorEncoding c.m).encode
      (sampler c) where
  tm := NandTM2Framing.circuitMachine (samplerCircuit c hn)
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 24 * (Polynomial.X + Polynomial.C (literalBudget c.rankWidth c.m)) ^ 2
  outputsFun bits := by
    change TM2OutputsInTime (NandTM2Framing.circuitMachine (samplerCircuit c hn))
      (List.map id (List.ofFn bits)) (some (List.map id (List.ofFn (sampler c bits)))) _
    simpa [NandTM2.vectorEncoding] using samplerOutputsInTime c hn bits

/-- No positive-dimension hypothesis is exported to the original compiler caller. -/
noncomputable def compilerSamplerComputableInPolyTime (p : Compiler.Parameters) :
    TM2ComputableInPolyTime (NandTM2.vectorEncoding (Config.ofCompiler p).rankWidth).encode
      (NandTM2.vectorEncoding (Config.ofCompiler p).m).encode (sampler (Config.ofCompiler p)) :=
  samplerComputableInPolyTime _ (Compiler.parameter_n_pos p)

/-- Observe the real machine's output stack after its certified finite run. -/
def runOutput (c : Config) (hn : 0 < c.n) (bits : Fin c.rankWidth → Bool) : Option (List Bool) :=
  (NandTM2Framing.run (NandTM2Framing.header c.rankWidth)
    (NandTM2Framing.suffix (samplerCircuit c hn))
    (NandTM2Framing.totalClock (samplerCircuit c hn))
    (initList (NandTM2Framing.circuitMachine (samplerCircuit c hn)) (List.ofFn bits))).map
      (fun st => st.stk .output)

theorem runOutput_eq (c : Config) (hn : 0 < c.n) (bits : Fin c.rankWidth → Bool) :
    runOutput c hn bits = some (List.ofFn ((samplerCircuit c hn).eval bits)) := by
  unfold runOutput
  rw [NandTM2Framing.circuit_run]
  rfl

/-- The fallback is unreachable for all width-correct inputs. -/
def machineSampler (c : Config) (hn : 0 < c.n) (bits : Fin c.rankWidth → Bool) : Fin c.m → Bool :=
  ((runOutput c hn bits).bind (NandTM2.vectorDecode c.m)).getD (fun _ => false)

theorem machineSampler_eq (c : Config) (hn : 0 < c.n) (bits : Fin c.rankWidth → Bool) :
    machineSampler c hn bits = sampler c bits := by
  unfold machineSampler
  rw [runOutput_eq]
  change (NandTM2.vectorDecode c.m (List.ofFn ((samplerCircuit c hn).eval bits))).getD
    (fun _ => false) = _
  rw [NandTM2.vectorDecode_ofFn]
  exact samplerCircuit_eval c hn bits

/-- Uniform original tapes pushed through the actual machine trace. -/
noncomputable def machineFixedWeightLaw (c : Config) (hn : 0 < c.n) :
    FiniteRealLaw (Fin c.m → Bool) :=
  (uniform (Fin c.rankWidth → Bool)).map (machineSampler c hn)

/-- Exactly the previous actual law; no extra random bits or new approximation. -/
theorem machineFixedWeightLaw_eq (c : Config) (hn : 0 < c.n) :
    machineFixedWeightLaw c hn = actualFixedWeightLaw c := by
  unfold machineFixedWeightLaw actualFixedWeightLaw
  congr 1
  funext bits
  exact machineSampler_eq c hn bits

/-- The existing TV guarantee transfers to the real machine with zero added error. -/
theorem machineFixedWeightLaw_bound (c : Config) (hn : 0 < c.n) :
    totalVariation (machineFixedWeightLaw c hn)
      (fixedWeightLaw c.m c.h (Nat.div_le_self _ _)) ≤
      ((2 : ℝ) ^ (2 * c.n + 2))⁻¹ := by
  rw [machineFixedWeightLaw_eq]
  exact actualFixedWeightLaw_bound c

theorem compiler_machineFixedWeightLaw_bound (p : Compiler.Parameters) :
    totalVariation
      (machineFixedWeightLaw (Config.ofCompiler p) (Compiler.parameter_n_pos p))
      (fixedWeightLaw (Config.ofCompiler p).m (Config.ofCompiler p).h (Nat.div_le_self _ _)) ≤
      ((2 : ℝ) ^ (2 * p.n + 2))⁻¹ := machineFixedWeightLaw_bound _ _

end NuSeal.FixedWeightTM2
