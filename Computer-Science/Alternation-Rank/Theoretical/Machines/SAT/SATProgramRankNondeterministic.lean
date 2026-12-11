import Theoretical.Machines.SAT.SATProgramRankNondeterministicBridge
import Theoretical.Machines.SAT.SATProgramRankMalformed
import Theoretical.Machines.SAT.SATProgramRankVerifierTime

namespace NPOracle.SATProgramRankNondeterministic

open Turing StateTransition SATQueryCertificate NondeterministicTime Polynomial

noncomputable section

def exponent (G : Generator) : Polynomial Nat := SATProgramRankVerifierTM.verifierExponent G + C 2 * X + C 3

private theorem witness_bound (G : Generator) {raw witness : List Bool} {I : ProgramRank.Instance}
    (parsed : ProgramRank.readInstance raw = some I) (passed : ProgramRank.checkInstance G I witness = true) :
    witness.length ≤ raw.length*2^raw.length := by
  have shape := ((ProgramRank.checkInstance_split G I witness).mp passed).2.1
  have size : witness.length ≤ I.queries*2^I.queries := by
    unfold ActualRankEncoding.checkInstance at shape
    split at shape
    · exact ThresholdEncoding.checkWitness_length _ _ _ _ _ shape
    · cases shape
  cases headed : RankHeaderTM.readHeader raw with
  | none => simp [ProgramRank.readInstance,headed] at parsed
  | some header =>
    have le := (SATProgramAllFieldsTM.header_info parsed headed).2.2.1
    exact size.trans (Nat.mul_le_mul le (Nat.pow_le_pow_right (by decide) le))

private theorem guess_budget (G : Generator) (L w : Nat) (fits : w ≤ L*2^L) :
    w+1+2^(SATProgramRankVerifierTM.verifierExponent G).eval L ≤ 2^(exponent G).eval L := by
  let e := (SATProgramRankVerifierTM.verifierExponent G).eval L
  let B := 2^(e+2*L+2)
  have w0 : w ≤ 2^(2*L) := by
    have len := Nat.mul_le_mul_right (2^L) (Nat.lt_two_pow_self (n := L)).le
    have e : 2^L*2^L = (2:Nat)^(2*L) := by rw [← Nat.pow_add,Nat.two_mul]
    exact fits.trans (len.trans_eq e)
  have w1 : w+1 ≤ 2^(2*L+1) := by
    rw [Nat.pow_succ]
    have positive : 0 < (2:Nat)^(2*L) := Nat.pow_pos (by decide)
    omega
  have g : w+1 ≤ B := w1.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have verify : 2^e ≤ B := Nat.pow_le_pow_right (by decide) (by omega)
  have eval : (exponent G).eval L = e+2*L+3 := by simp [exponent,e]
  rw [eval]
  have final : 2^(e+2*L+3) = B+B := by
    have eq : e+2*L+3 = (e+2*L+2)+1 := by omega
    rw [eq,Nat.pow_succ]
    change B*2 = B+B
    omega
  rw [final]
  exact Nat.add_le_add g verify

/-- The generalized SAT-program rank language is accepted by a single
finite nondeterministic multitape machine. Only the witness is guessed;
all wire validation, signed monotonicity, chain shape, and certified SAT
claims run on finite tapes with the displayed polynomial exponent. -/
theorem rank_in_nexp (G : Generator) (work : ∀ k : G.machine.K, Fintype (G.machine.Γ k)) :
    NEXP₂ (ProgramRank.Language G) := by
  refine ⟨exponent G,machine G work,?_⟩
  intro raw
  constructor
  · rintro ⟨I,read,accepted⟩
    obtain ⟨witness,good⟩ := (ProgramRank.checkInstance_correct G I).mpr accepted
    have size := witness_bound G read good
    obtain ⟨c,run,halt,result⟩ := SATProgramRankVerifierTM.run_verifier_exponential G read witness size
    exact accepts_of_verifier G work raw witness _ _ (guess_budget G raw.length witness.length size) c halt (result.trans good) run
  · intro yes
    obtain ⟨wit,c,_,accepted,reached⟩ := verifier_of_accepts G work raw yes
    obtain ⟨d,_,⟨actual⟩,halt,result⟩ := SATProgramRankVerifierTM.run_check_encoding G raw wit
    have stopped : (SATProgramRankVerifierTM.machine G).step d = none := by
      obtain ⟨l,r,t⟩ := d
      cases l with | none => rfl | some _ => cases halt
    have evaluated : d ∈ StateTransition.eval (SATProgramRankVerifierTM.machine G).step (SATProgramRankVerifierTM.start G raw wit) :=
      mem_eval.mpr ⟨reaches_of_evalsTo _ actual.toEvalsTo,stopped⟩
    have eq := Part.mem_unique reached evaluated
    rw [eq,result] at accepted
    exact (ProgramRank.checkEncoding_correct G raw).mp ⟨wit,accepted⟩

end

end NPOracle.SATProgramRankNondeterministic
