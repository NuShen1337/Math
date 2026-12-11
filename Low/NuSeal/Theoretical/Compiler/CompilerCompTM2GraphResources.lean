import Theoretical.Compiler.CompilerCompTM2Statement

/-!
# Polynomial envelopes using only original graph and payload sizes

All envelopes below use additions, multiplications and fixed natural powers of
N, graph wire/gate counts, descriptor length and repeated-payload length. They
contain no prime search, order, logarithm, generated matrix size or random code.
The public-constant/circuit generator remains the separate nonuniform choice.
-/
namespace NuSeal.CompilerCompAssembly
open CompilerCompCircuit NandArithmetic Compiler

/-- Conservative quadratic envelope for the original next-power-of-two dimension. -/
def graphScale (N wires clauses : Nat) : Nat := 2*(N+2^20*(wires+3*clauses+1)^2+1)

def columnEnvelope (B : Nat) : Nat := B*(B+90)
def modulusEnvelope (B : Nat) : Nat := 32*B^2
def wordEnvelope (B : Nat) : Nat := modulusEnvelope B+2*B
def tagEnvelope (B : Nat) : Nat := columnEnvelope B+1+2*B

def tapeEnvelope (B : Nat) : Nat :=
  256*B*columnEnvelope B*wordEnvelope B+B*wordEnvelope B+
    columnEnvelope B*(tagEnvelope B+1)

def statementRawEnvelope (B : Nat) : Nat :=
  (5+B*(256*columnEnvelope B)+B)*
    (B+256*columnEnvelope B+modulusEnvelope B+2*B+2)

def witnessEnvelope (B : Nat) : Nat := (256*columnEnvelope B)*(1+(2*B+1))+1

def kappaEnvelope (B repeatedPayload : Nat) : Nat :=
  2*(B+statementRawEnvelope B+witnessEnvelope B+repeatedPayload+33)

theorem clog_two_le_self (a : Nat) : Nat.clog 2 a ≤ a :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_two_pow_self.le)

theorem nextPowerOfTwo_le_envelope (a : Nat) : nextPowerOfTwo a ≤ 2*(a+1) := by
  by_cases h : a = 0
  · simp [h, nextPowerOfTwo]
  · have hp := pow_clog_lt_twice a (by omega)
    unfold nextPowerOfTwo
    omega

theorem parameter_n_le_graphScale (p : Parameters) : p.n ≤ graphScale p.N p.v p.c := by
  have ht : p.T = p.v+3*p.c+1 := by unfold Parameters.T Parameters.t; omega
  have hm : p.inputBound ≤ p.N+2^20*(p.v+3*p.c+1)^2 := by
    rw [Parameters.inputBound, ht]
    exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  exact (nextPowerOfTwo_le_envelope p.inputBound).trans
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hm 1))

theorem parameter_envelopes (p : Parameters) (B : Nat) (hn : p.n ≤ B) :
    p.k ≤ B ∧ p.width ≤ columnEnvelope B ∧ p.q ≤ modulusEnvelope B ∧ p.radius ≤ 2*B ∧
    Nat.clog 2 p.q+2*p.n ≤ wordEnvelope B ∧
    Nat.clog 2 (p.width+1)+2*p.n ≤ tagEnvelope B ∧
    p.identityRows ≤ B ∧ p.fillerColumns ≤ columnEnvelope B := by
  have hk : p.k ≤ B := (Nat.div_le_self _ _).trans hn
  have hb : p.b ≤ B := by have h := (parameter_log_budgets p).2; omega
  have hw : p.width ≤ columnEnvelope B := by
    apply (parameter_width_bound p).trans
    unfold columnEnvelope
    exact Nat.mul_le_mul hk (Nat.add_le_add_right hb 90)
  have hq : p.q ≤ modulusEnvelope B := by
    exact (parameter_prime_interval p).2.le.trans
      (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hn 2))
  have hr : p.radius ≤ 2*B := by
    have hr := parameter_radius_square_lt p
    have hsmall : p.radius ≤ 2*p.n := by nlinarith
    omega
  refine ⟨hk,hw,hq,hr,?_,?_,?_,?_⟩
  · exact Nat.add_le_add ((clog_two_le_self _).trans hq) (Nat.mul_le_mul_left 2 hn)
  · exact Nat.add_le_add ((clog_two_le_self _).trans (Nat.add_le_add_right hw 1))
      (Nat.mul_le_mul_left 2 hn)
  · exact (Nat.sub_le _ _).trans hk
  · exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hw)

theorem rawTapeLength_le_envelope {n m : Nat} (p : PinnedProgram n m) (N B : Nat)
    (hn : (p.compilerParameters N).n ≤ B) : p.rawTapeLength N ≤ tapeEnvelope B := by
  rcases parameter_envelopes (p.compilerParameters N) B hn with ⟨hk,hw,hq,hr,hww,htw,hi,hf⟩
  unfold PinnedProgram.rawTapeLength publicTapeLength PinnedProgram.wordWidth PinnedProgram.tagWidth tapeEnvelope
  gcongr

theorem layoutRawLength_le_envelope (p : Parameters) (B : Nat) (hn : p.n ≤ B) :
    KEStatementEncoding.rawLength (parameterStatementLayout p) ≤ statementRawEnvelope B := by
  rcases parameter_envelopes p B hn with ⟨hk,hw,hq,hr,hww,htw,hi,hf⟩
  have hc : p.coefficientCount ≤ 256*columnEnvelope B := Nat.mul_le_mul_left 256 hw
  have hfwidth : KEStatementEncoding.fieldWidth (parameterStatementLayout p) ≤
      B+256*columnEnvelope B+modulusEnvelope B+2*B+2 := by
    apply (clog_two_le_self _).trans
    change p.n+p.coefficientCount+p.q+p.radius+2 ≤ _
    omega
  unfold KEStatementEncoding.rawLength KEStatementEncoding.fieldCount KEStatementEncoding.entryCount
    parameterStatementLayout statementRawEnvelope
  dsimp
  exact Nat.mul_le_mul (by nlinarith) hfwidth

theorem layoutWitnessLength_le_envelope (p : Parameters) (B : Nat) (hn : p.n ≤ B) :
    KEWitnessEncoding.witnessLength p.coefficientCount p.radius ≤ witnessEnvelope B := by
  rcases parameter_envelopes p B hn with ⟨hk,hw,hq,hr,hww,htw,hi,hf⟩
  have hc : p.coefficientCount ≤ 256*columnEnvelope B := Nat.mul_le_mul_left 256 hw
  rw [KEWitnessEncoding.witnessLength_eq]
  unfold witnessEnvelope
  have hlog := clog_two_le_self (p.radius+1)
  exact Nat.add_le_add_right (Nat.mul_le_mul hc (by omega)) 1

theorem layoutKappa_le_envelope (p : Parameters) (B repeatedPayload : Nat) (hn : p.n ≤ B) :
    KEStatementEncoding.kappa (parameterStatementLayout p) p.N repeatedPayload ≤ kappaEnvelope B repeatedPayload := by
  have hN : p.N ≤ B := (parameter_input_bound p).1.trans hn
  have hr := layoutRawLength_le_envelope p B hn
  have hw := layoutWitnessLength_le_envelope p B hn
  apply (nextPowerOfTwo_le_envelope _).trans
  unfold kappaEnvelope
  change 2*(p.N+KEStatementEncoding.rawLength (parameterStatementLayout p)+
    KEWitnessEncoding.witnessLength p.coefficientCount p.radius+repeatedPayload+32+1) ≤ _
  omega

/-- Only the original graph's supplied counts and N enter this bound. -/
def commonGraphScale {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) : Nat :=
  graphScale N m (3*g.program.gates+s+3)

theorem common_n_le_graphScale {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    ((commonProgram g).compilerParameters N).n ≤ commonGraphScale g N := by
  have h := parameter_n_le_graphScale ((commonProgram g).compilerParameters N)
  simpa only [commonGraphScale, commonProgram, PinnedProgram.compilerParameters, EvaluatorGraph.common_clause_count] using h

theorem common_input_le_envelope {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    commonInputLength g N ≤ s+tapeEnvelope (commonGraphScale g N) :=
  Nat.add_le_add_left (rawTapeLength_le_envelope (commonProgram g) N _ (common_n_le_graphScale g N)) s

theorem common_kappa_le_envelope {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat) :
    CompiledPublicStatement.fixedKappa g N repeatedPayload ≤ kappaEnvelope (commonGraphScale g N) repeatedPayload :=
  layoutKappa_le_envelope ((commonProgram g).compilerParameters N) _ repeatedPayload (common_n_le_graphScale g N)

end NuSeal.CompilerCompAssembly
