import Theoretical.Encryption.WrapperResourcesSchedule

/-!
# Generated compiler dimensions and actual public statement sizes

These bounds concern emitted mathematical objects and their bit encodings.
They do NOT bound the runtime of the current dependent NAND constructors,
least-prime search, `Classical.choose`, or semantic sampling kernels.
-/
namespace NuSeal.WrapperResources
open Compiler KEWitnessEncoding KEStatementEncoding

/-- Coarse linear bound on the exact integer ceiling logarithm. -/
theorem clog_two_le_self (a : Nat) : Nat.clog 2 a ≤ a := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  exact Nat.le_of_lt Nat.lt_two_pow_self

theorem parameter_b_le_n (p : Compiler.Parameters) : p.b ≤ p.n := by
  exact (clog_two_le_self p.inputBound).trans (le_nextPowerOfTwo p.inputBound)

theorem parameter_coefficient_le_quadratic (p : Compiler.Parameters) :
    p.coefficientCount ≤ p.n * (p.n + 90) :=
  (parameter_coefficient_bound p).trans (by gcongr; exact parameter_b_le_n p)

theorem parameter_radius_le_twice_n (p : Compiler.Parameters) : p.radius ≤ 2 * p.n := by
  have h := parameter_radius_square_lt p
  nlinarith

/-- Remove dyadic rounding while retaining the original generated parameters. -/
theorem parameter_n_le_input_polynomial (p : Compiler.Parameters) :
    p.n ≤ 2 * (p.N + 2 ^ 20 * (p.v + 3 * p.c + 1) ^ 2 + 1) := by
  have h := nextPowerOfTwo_le_twice_add_one p.inputBound
  have hm : p.inputBound ≤ p.N + 2 ^ 20 * (p.v + 3 * p.c + 1) ^ 2 := by
    unfold Compiler.Parameters.inputBound Compiler.Parameters.T Compiler.Parameters.t
    rw [show p.v + 2 * p.c + p.c + 1 = p.v + 3 * p.c + 1 by omega]
    exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  exact h.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hm 1))

def compilerWitnessBound (n : Nat) : Nat := n * (n + 90) * (2 * n + 2) + 1

def compilerStatementBound (n : Nat) : Nat :=
  (5 + n * (n * (n + 90)) + n) * (n + n * (n + 90) + 32 * n ^ 2 + 2 * n + 2)

noncomputable def parameterLayout (p : Compiler.Parameters) : Layout :=
  ⟨p.n, p.coefficientCount, p.q, p.radius⟩

theorem parameter_witnessLength_le (p : Compiler.Parameters) :
    witnessLength p.coefficientCount p.radius ≤ compilerWitnessBound p.n := by
  have hc := parameter_coefficient_le_quadratic p
  have hr := parameter_radius_le_twice_n p
  have hl := clog_two_le_self (p.radius + 1)
  rw [witnessLength_eq]
  unfold compilerWitnessBound
  exact Nat.add_le_add_right (Nat.mul_le_mul hc (by omega)) 1

/-- Size of the actual ξ serialization, including all five headers, every
matrix entry, every target entry, and their fixed public-width slots. -/
theorem parameter_rawLength_le (p : Compiler.Parameters) :
    rawLength (parameterLayout p) ≤ compilerStatementBound p.n := by
  have hc := parameter_coefficient_le_quadratic p
  have hr := parameter_radius_le_twice_n p
  have hq := (parameter_prime_interval p).2.le
  have hf : fieldWidth (parameterLayout p) ≤
      p.n + p.n * (p.n + 90) + 32 * p.n ^ 2 + 2 * p.n + 2 := by
    exact (clog_two_le_self _).trans (by dsimp [parameterLayout]; omega)
  have hfc : 5 + (p.n * p.coefficientCount + p.n) ≤
      5 + p.n * (p.n * (p.n + 90)) + p.n := by
    have hmul := Nat.mul_le_mul_left p.n hc
    omega
  exact Nat.mul_le_mul hfc hf

theorem parameter_kappa_le (p : Compiler.Parameters) (N payload : Nat) :
    kappa (parameterLayout p) N payload ≤
      2 * (N + compilerStatementBound p.n + compilerWitnessBound p.n + payload + 33) := by
  have h := nextPowerOfTwo_le_twice_add_one
    (N + rawLength (parameterLayout p) + witnessLength p.coefficientCount p.radius + payload + 32)
  have hr := parameter_rawLength_le p
  have hw := parameter_witnessLength_le p
  change nextPowerOfTwo _ ≤ _
  exact h.trans (by omega)

theorem parameter_rawLength_fixedLayout {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    rawLength (CompiledPublicStatement.fixedLayout g N) ≤
      compilerStatementBound (CompiledPublicData.parameters g N).n :=
  parameter_rawLength_le (CompiledPublicData.parameters g N)

theorem generated_witnessLength_bound {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    CompiledPublicData.length g N ≤ compilerWitnessBound (CompiledPublicData.parameters g N).n :=
  parameter_witnessLength_le (CompiledPublicData.parameters g N)

theorem generated_kappa_bound {s a m : Nat} (g : EvaluatorGraph s a m) (N payload : Nat) :
    CompiledPublicStatement.fixedKappa g N payload ≤
      2 * (N + compilerStatementBound (CompiledPublicData.parameters g N).n +
        compilerWitnessBound (CompiledPublicData.parameters g N).n + payload + 33) :=
  parameter_kappa_le (CompiledPublicData.parameters g N) N payload

/-- One common NAND graph has at most `m` gates and `m` descriptor bits. -/
theorem evaluator_input_gate_bounds {s a m : Nat} (g : EvaluatorGraph s a m) :
    s ≤ m ∧ g.program.gates ≤ m := by
  have h := g.program.wire_count
  omega

theorem evaluator_parameter_T_bound {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) :
    ((g.pinned code).compilerParameters N).T ≤ 23 * (m + 1) := by
  have h := evaluator_input_gate_bounds g
  unfold Compiler.Parameters.T Compiler.Parameters.t PinnedProgram.compilerParameters
  dsimp only
  rw [g.common_clause_count]
  omega

/-- Thus actual scalar dimensions are polynomial in public graph wires and N,
without assuming the generated modulus or width is polynomial. -/
theorem evaluator_parameter_n_bound {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) :
    ((g.pinned code).compilerParameters N).n ≤
      2 * (N + 554696704 * (m + 1) ^ 2 + 1) := by
  let p := (g.pinned code).compilerParameters N
  have hT := evaluator_parameter_T_bound g code N
  have h := nextPowerOfTwo_le_twice_add_one p.inputBound
  have hm : p.inputBound ≤ N + 554696704 * (m + 1) ^ 2 := by
    unfold Compiler.Parameters.inputBound
    change max N (2 ^ 20 * p.T ^ 2) ≤ _
    refine max_le (Nat.le_add_right _ _) ?_
    calc
      2 ^ 20 * p.T ^ 2 ≤ 2 ^ 20 * (23 * (m + 1)) ^ 2 := by gcongr
      _ = 554696704 * (m + 1) ^ 2 := by ring
      _ ≤ _ := Nat.le_add_left _ _
  exact h.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hm 1))

/-- These concrete polynomials can be composed with any proved graph-size
bound. No assertion about construction TIME follows from this theorem. -/
theorem compilerWitnessBound_polynomiallyBounded : PolynomiallyBounded compilerWitnessBound := by
  have hn : PolynomiallyBounded (fun n : Nat => n) := ⟨⟨1, 1⟩, fun N => by simp [Monomial.eval]⟩
  exact polynomiallyBounded_add
    (polynomiallyBounded_mul
      (polynomiallyBounded_mul hn (polynomiallyBounded_add hn (polynomiallyBounded_const 90)))
      (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) hn)
        (polynomiallyBounded_const 2))) (polynomiallyBounded_const 1)

theorem compilerStatementBound_polynomiallyBounded : PolynomiallyBounded compilerStatementBound := by
  have hn : PolynomiallyBounded (fun n : Nat => n) := ⟨⟨1, 1⟩, fun N => by simp [Monomial.eval]⟩
  have hn2 : PolynomiallyBounded (fun n : Nat => n ^ 2) := by
    simpa only [pow_two] using polynomiallyBounded_mul hn hn
  have hc := polynomiallyBounded_mul hn (polynomiallyBounded_add hn (polynomiallyBounded_const 90))
  exact polynomiallyBounded_mul
    (polynomiallyBounded_add
      (polynomiallyBounded_add (polynomiallyBounded_const 5) (polynomiallyBounded_mul hn hc)) hn)
    (polynomiallyBounded_add
      (polynomiallyBounded_add
        (polynomiallyBounded_add (polynomiallyBounded_add hn hc)
          (polynomiallyBounded_mul (polynomiallyBounded_const 32) hn2))
        (polynomiallyBounded_mul (polynomiallyBounded_const 2) hn))
      (polynomiallyBounded_const 2))

/-- Arbitrary generated graph families with polynomial wire size have
polynomial true compiler dimensions, not just polynomial requested capacity. -/
theorem generated_n_polynomiallyBounded
    (s a m : Nat → Nat) (g : ∀ N, EvaluatorGraph (s N) (a N) (m N))
    (hm : PolynomiallyBounded m) :
    PolynomiallyBounded (fun N => (CompiledPublicData.parameters (g N) N).n) := by
  have hn : PolynomiallyBounded (fun n : Nat => n) := ⟨⟨1, 1⟩, fun N => by simp [Monomial.eval]⟩
  have hm1 := polynomiallyBounded_add hm (polynomiallyBounded_const 1)
  have hm2 : PolynomiallyBounded (fun N => (m N + 1) ^ 2) := by
    simpa only [pow_two] using polynomiallyBounded_mul hm1 hm1
  apply polynomiallyBounded_of_le
    (polynomiallyBounded_mul (polynomiallyBounded_const 2)
      (polynomiallyBounded_add
        (polynomiallyBounded_add hn
          (polynomiallyBounded_mul (polynomiallyBounded_const 554696704) hm2))
        (polynomiallyBounded_const 1)))
  intro N
  exact evaluator_parameter_n_bound (g N) (fun _ => false) N

theorem generated_witness_polynomiallyBounded
    (s a m : Nat → Nat) (g : ∀ N, EvaluatorGraph (s N) (a N) (m N))
    (hm : PolynomiallyBounded m) :
    PolynomiallyBounded (fun N => CompiledPublicData.length (g N) N) :=
  polynomiallyBounded_of_le
    (polynomiallyBounded_comp compilerWitnessBound_polynomiallyBounded
      (generated_n_polynomiallyBounded s a m g hm))
    (fun N => generated_witnessLength_bound (g N) N)

theorem generated_statement_polynomiallyBounded
    (s a m : Nat → Nat) (g : ∀ N, EvaluatorGraph (s N) (a N) (m N))
    (hm : PolynomiallyBounded m) :
    PolynomiallyBounded (fun N => rawLength (CompiledPublicStatement.fixedLayout (g N) N)) :=
  polynomiallyBounded_of_le
    (polynomiallyBounded_comp compilerStatementBound_polynomiallyBounded
      (generated_n_polynomiallyBounded s a m g hm))
    (fun N => parameter_rawLength_fixedLayout (g N) N)

theorem generated_kappa_polynomiallyBounded
    (s a m payload : Nat → Nat) (g : ∀ N, EvaluatorGraph (s N) (a N) (m N))
    (hm : PolynomiallyBounded m) (hp : PolynomiallyBounded payload) :
    PolynomiallyBounded (fun N => CompiledPublicStatement.fixedKappa (g N) N (payload N)) := by
  have hn : PolynomiallyBounded (fun n : Nat => n) := ⟨⟨1, 1⟩, fun N => by simp [Monomial.eval]⟩
  have hdim := generated_n_polynomiallyBounded s a m g hm
  have hraw := polynomiallyBounded_comp compilerStatementBound_polynomiallyBounded hdim
  have hw := polynomiallyBounded_comp compilerWitnessBound_polynomiallyBounded hdim
  apply polynomiallyBounded_of_le
    (polynomiallyBounded_mul (polynomiallyBounded_const 2)
      (polynomiallyBounded_add
        (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add hn hraw) hw) hp)
        (polynomiallyBounded_const 33)))
  intro N
  exact generated_kappa_bound (g N) N (payload N)

def compilerTapeBound (n : Nat) : Nat :=
  256 * n * (n * (n + 90)) * (32 * n ^ 2 + 2 * n) +
    n * (32 * n ^ 2 + 2 * n) +
    (n * (n + 90)) * (n * (n + 90) + 2 * n + 2)

/-- The actual Comp tape includes Z words, all row-shear words, sort tags,
and signs. Its bit size, too, follows from the generated parameters. -/
theorem generated_publicTape_bound {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    p.rawTapeLength N ≤ compilerTapeBound (p.compilerParameters N).n := by
  let q := p.compilerParameters N
  have hk : q.k ≤ q.n := Nat.div_le_self _ _
  have hi : q.identityRows ≤ q.n := (Nat.sub_le _ _).trans hk
  have hw : q.width ≤ q.coefficientCount := by
    unfold Compiler.Parameters.coefficientCount
    omega
  have hw' := hw.trans (parameter_coefficient_le_quadratic q)
  have hf : q.fillerColumns ≤ q.n * (q.n + 90) := by
    exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hw')
  have hwc : p.wordWidth N ≤ 32 * q.n ^ 2 + 2 * q.n := by
    exact Nat.add_le_add_right ((clog_two_le_self q.q).trans (parameter_prime_interval q).2.le) _
  have hwt : p.tagWidth N + 1 ≤ q.n * (q.n + 90) + 2 * q.n + 2 := by
    have hc := clog_two_le_self (q.width + 1)
    change Nat.clog 2 (q.width + 1) + 2 * q.n + 1 ≤ _
    omega
  unfold PinnedProgram.rawTapeLength publicTapeLength compilerTapeBound
  change 256 * q.identityRows * q.fillerColumns * p.wordWidth N + q.k * p.wordWidth N +
    q.width * (p.tagWidth N + 1) ≤ _
  exact Nat.add_le_add
    (Nat.add_le_add
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 256 hi) hf) hwc)
      (Nat.mul_le_mul hk hwc))
    (Nat.mul_le_mul hw' hwt)

theorem compilerTapeBound_polynomiallyBounded : PolynomiallyBounded compilerTapeBound := by
  have hn : PolynomiallyBounded (fun n : Nat => n) := ⟨⟨1, 1⟩, fun N => by simp [Monomial.eval]⟩
  have hn2 : PolynomiallyBounded (fun n : Nat => n ^ 2) := by
    simpa only [pow_two] using polynomiallyBounded_mul hn hn
  have hc := polynomiallyBounded_mul hn (polynomiallyBounded_add hn (polynomiallyBounded_const 90))
  have h2n := polynomiallyBounded_mul (polynomiallyBounded_const 2) hn
  have hword := polynomiallyBounded_add
    (polynomiallyBounded_mul (polynomiallyBounded_const 32) hn2) h2n
  exact polynomiallyBounded_add
    (polynomiallyBounded_add
      (polynomiallyBounded_mul
        (polynomiallyBounded_mul (polynomiallyBounded_mul (polynomiallyBounded_const 256) hn) hc) hword)
      (polynomiallyBounded_mul hn hword))
    (polynomiallyBounded_mul hc
      (polynomiallyBounded_add (polynomiallyBounded_add hc h2n) (polynomiallyBounded_const 2)))

theorem generated_publicTape_polynomiallyBounded
    (s a m : Nat → Nat) (g : ∀ N, EvaluatorGraph (s N) (a N) (m N))
    (hm : PolynomiallyBounded m) :
    PolynomiallyBounded (fun N => CompiledPublicData.tapeLength (g N) N) :=
  polynomiallyBounded_of_le
    (polynomiallyBounded_comp compilerTapeBound_polynomiallyBounded
      (generated_n_polynomiallyBounded s a m g hm))
    (fun N => generated_publicTape_bound ((g N).pinned (fun _ => false)) N)

/-- Substitute the generated witness length in the full schedule theorem.
Only actual graph-wire, payload and subroutine execution clocks remain inputs. -/
theorem generated_wrapper_clock_polynomiallyBounded
    (s a m payload innerRepetitions ell : Nat → Nat)
    (g : ∀ N, EvaluatorGraph (s N) (a N) (m N))
    (clock : Nat → Operation → Nat) (Ca da Ce de : Nat) (hCa : 0 < Ca) (hCe : 0 < Ce)
    (hc : ∀ op, PolynomiallyBounded (fun N => clock N op))
    (hgraph : PolynomiallyBounded m) (hp : PolynomiallyBounded payload)
    (hm : PolynomiallyBounded innerRepetitions) (hl : PolynomiallyBounded ell) :
    PolynomiallyBounded (fun N =>
      (wrapperSchedule (payload N) (CompiledPublicData.length (g N) N) (innerRepetitions N)
        (queryCount N (payload N) (CompiledPublicData.length (g N) N) (inverseThreshold Ca da N))
        (FiniteMain.Algorithms.repetitionCount (ell N) (inverseThreshold Ce de N))).cost
        (clock N)) :=
  original_wrapper_clock_polynomiallyBounded clock payload _ innerRepetitions ell
    Ca da Ce de hCa hCe hc hp (generated_witness_polynomiallyBounded s a m g hgraph) hm hl

end NuSeal.WrapperResources
