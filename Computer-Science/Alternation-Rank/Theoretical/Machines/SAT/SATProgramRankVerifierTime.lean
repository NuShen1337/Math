import Theoretical.Machines.SAT.SATProgramRankVerifierTM
import Theoretical.Machines.SAT.SATProgramRawSignsTime
import Theoretical.Machines.SAT.SATProgramCertifyRowsTime

namespace NPOracle.SATProgramRankVerifierTM

open Turing StateTransition SATQueryCertificate Polynomial

noncomputable section

/-- A bound on the number of bits physically emitted by the shape compiler. -/
def shapeSize : Polynomial Nat :=
  X + C 64 * (X + C 1) ^ 2 * C (StackRunSize.machineBound ProgramRawShapeTM.machine)

theorem compiled_shape_size {raw shape : List Bool}
    (run : Nonempty (TM2OutputsInTime ProgramRawShapeTM.machine raw (some shape)
      (ProgramRawShapeTM.timeBound raw.length))) : shape.length ≤ shapeSize.eval raw.length := by
  change Nonempty (EvalsToInTime ProgramRawShapeTM.machine.step (initList ProgramRawShapeTM.machine raw)
    (some (haltList ProgramRawShapeTM.machine shape)) (ProgramRawShapeTM.timeBound raw.length)) at run
  have cells := StackRunSize.length_after_run ProgramRawShapeTM.machine run ProgramRawShapeTM.machine.k₁
  change shape.length ≤ 0 + ProgramRawShapeTM.timeBound raw.length *
    StackRunSize.machineBound ProgramRawShapeTM.machine at cells
  simpa [shapeSize, ProgramRawShapeTM.timeBound] using cells.trans (Nat.le_add_left _ raw.length)

def verifierExponent (G : Generator) : Polynomial Nat :=
  C 10 * (X + shapeSize) + SATProgramRawSignsTM.signsExponent G +
    SATProgramCertifyRowsTM.certificateExponent G + C 32

private theorem rank_clock_mono {s t witness : Nat} (h : s ≤ t) :
    RankVerifierTM.timeBound s witness ≤ RankVerifierTM.timeBound t witness := by
  unfold RankVerifierTM.timeBound RankVerifierTM.verificationTime RankWitnessLengthTM.timeBound
  gcongr

private theorem shape_prep_bound {raw shape cap : Nat} (hr : raw ≤ cap) (hs : shape ≤ cap) :
    ProgramRawShapeTM.timeBound raw + RankWitnessPackTM.timeBound shape + 3 ≤ 2 ^ (10 * cap + 29) := by
  have squared : (cap + 1) ^ 2 ≤ (2 : Nat) ^ (2 * cap) := by
    rw [Nat.mul_comm 2 cap, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self _
  have monotone : (raw + 1) ^ 2 ≤ (cap + 1) ^ 2 := by gcongr
  calc
    _ ≤ 80 * (cap + 1) ^ 2 := by
      unfold ProgramRawShapeTM.timeBound RankWitnessPackTM.timeBound
      nlinarith only [monotone, hs, Nat.zero_le cap, Nat.zero_le (cap ^ 2)]
    _ ≤ 2 ^ 7 * 2 ^ (2 * cap) := Nat.mul_le_mul (by decide) squared
    _ = 2 ^ (7 + 2 * cap) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem copy_bound {raw witness : Nat} (hw : witness ≤ raw * 2 ^ raw) :
    2 * copyClock (raw + witness) + 2 ≤ 2 ^ (2 * raw + 5) := by
  let p := (2 : Nat) ^ raw
  have rawBound : raw ≤ p := Nat.lt_two_pow_self.le
  have pos : 1 ≤ p := Nat.two_pow_pos raw
  have grow : p ≤ p * p := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left p pos
  have witnessBound : witness ≤ p * p := hw.trans (Nat.mul_le_mul_right p rawBound)
  have power : (2 : Nat) ^ (2 * raw + 5) = 32 * (p * p) := by
    rw [pow_add, Nat.mul_comm 2 raw, pow_mul]
    change p ^ 2 * 2 ^ 5 = 32 * (p * p)
    ring
  unfold copyClock
  rw [power]
  omega

/-- Every component of the joined verifier shares one polynomial exponent
in the length of the original program-rank instance. -/
theorem time_bound_exponential (G : Generator) {raw shape witness : Nat}
    (hs : shape ≤ shapeSize.eval raw) (hw : witness ≤ raw * 2 ^ raw) :
    timeBound G raw shape witness ≤ 2 ^ (verifierExponent G).eval raw := by
  let cap := raw + shapeSize.eval raw
  let a := (SATProgramRawSignsTM.signsExponent G).eval raw
  let b := (SATProgramCertifyRowsTM.certificateExponent G).eval raw
  let e := 10 * cap + a + b + 29
  have rcap : raw ≤ cap := Nat.le_add_right _ _
  have scap : shape ≤ cap := hs.trans (Nat.le_add_left _ _)
  have wcap : witness ≤ cap * 2 ^ cap := hw.trans
    (Nat.mul_le_mul rcap (Nat.pow_le_pow_right (by decide) rcap))
  have rank : RankVerifierTM.timeBound shape witness ≤ 2 ^ e :=
    (rank_clock_mono scap).trans ((RankVerifierTM.timeBound_exp wcap).trans
      (Nat.pow_le_pow_right (by decide) (by dsimp [e]; omega)))
  have prep := (shape_prep_bound rcap scap).trans
    (Nat.pow_le_pow_right (by decide) (show 10 * cap + 29 ≤ e by dsimp [e]; omega))
  have copies := (copy_bound hw).trans
    (Nat.pow_le_pow_right (by decide) (show 2 * raw + 5 ≤ e by dsimp [e]; omega))
  have signs := (SATProgramRawSignsTM.timeBound_exponential G raw).trans
    (Nat.pow_le_pow_right (by decide) (show a ≤ e by dsimp [e]; omega))
  have rows := (SATProgramCertifyRowsTM.chainClock_exponential G raw).trans
    (Nat.pow_le_pow_right (by decide) (show b ≤ e by dsimp [e]; omega))
  have exponent : (verifierExponent G).eval raw = e + 3 := by
    simp [verifierExponent, e, cap, a, b]
  rw [exponent, pow_add]
  change _ ≤ 2 ^ e * 8
  unfold timeBound SATProgramShapeVerifierTM.timeBound
  omega

theorem run_verifier_exponential (G : Generator) {raw : List Bool} {I : ProgramRank.Instance}
    (parsed : ProgramRank.readInstance raw = some I) (witness : List Bool)
    (width : witness.length ≤ raw.length * 2 ^ raw.length) :
    ∃ c, Nonempty (EvalsToInTime (machine G).step (start G raw witness) (some c)
      (2 ^ (verifierExponent G).eval raw.length)) ∧
      c.l = none ∧ verdict c.var = ProgramRank.checkInstance G I witness := by
  obtain ⟨_, c, _, compiled, ⟨run⟩, halt, correct⟩ := run_verifier_with_shape G parsed witness
  exact ⟨c, ⟨⟨run.toEvalsTo, run.steps_le_m.trans
    (time_bound_exponential G (compiled_shape_size compiled) width)⟩⟩, halt, correct⟩

end

end NPOracle.SATProgramRankVerifierTM
