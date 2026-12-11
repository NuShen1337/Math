import Theoretical.Witness.WitnessPreprocessingTM
import Theoretical.Witness.WitnessTruncateTM
import Theoretical.Rank.RankComplexity

namespace NPOracle.NondeterministicTime

open Turing Polynomial

private theorem polynomial_mono (p : Polynomial Nat) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro a b order
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add (hp order) (hq order)
  | monomial n c =>
    intro a b order
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _)

theorem packWitness_length (input witness : List Bool) :
    (packWitness input witness).length = 2*input.length+witness.length+1 := by
  simp only [packWitness,RankVerifierTM.pack,List.length_append,ThresholdEncoding.unary_length]
  omega

/-- Preprocess an instance using a standard polynomial-time transducer,
then pass exactly an allowed prefix of the witness to the verifier. -/
theorem PolynomialVerifier.precompose_bounded {reduce : List Bool → List Bool}
    (A : TM2ComputableInPolyTime id id reduce) (bound : Polynomial Nat)
    {verify : List Bool → List Bool → Bool} (V : PolynomialVerifier verify) :
    PolynomialVerifier (fun x w => verify (reduce x) (w.take (bound.eval (reduce x).length))) := by
  obtain ⟨B⟩ := V
  let P := WitnessPreprocessingTM.machine A.tm A.inputAlphabet A.outputAlphabet
  let cs := UnaryHornerTM.coefficientsOf bound
  let Ctr := WitnessTruncateTM.machine cs
  let W := BitMachineCompose.machine P Ctr (Equiv.refl Bool) (Equiv.refl Bool)
  let ySize := BitMachineCompose.sizeBound A
  let packet := C 2*ySize+X+C 1
  let prep := A.time + C 3*X + C 5*ySize + C 10
  let truncate := (UnaryHornerTM.clockPolynomial cs 0).comp ySize + C 7*ySize +
    bound.comp ySize + X + C 12
  let move := C 2*packet+C 4
  refine ⟨{
    tm := BitMachineCompose.machine W B.tm (Equiv.refl Bool) B.inputAlphabet
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := B.outputAlphabet
    time := prep + truncate + move + B.time.comp packet + move
    outputsFun := fun ⟨x,w⟩ => ?_ }⟩
  let y := reduce x
  let short := w.take (bound.eval y.length)
  let original := packWitness x w
  let middle := packWitness y w
  let selected := packWitness y short
  let horner := UnaryHornerTM.clockPolynomial cs 0
  let p := A.time.eval x.length + 3*x.length + 5*y.length + 10
  let q := horner.eval y.length + 7*y.length + bound.eval y.length + w.length + 12
  have first : TM2OutputsInTime P original (some (middle.map (Equiv.refl Bool).symm)) p := by
    have run := WitnessPreprocessingTM.run_map_certificate x w y (A.outputsFun x)
    change TM2OutputsInTime P original (some (middle.map id)) p
    rw [List.map_id]
    exact run
  have cut : TM2OutputsInTime Ctr (middle.map (Equiv.refl Bool).symm) (some (selected.map (Equiv.refl Bool).symm)) q := by
    have run := WitnessTruncateTM.run_truncate bound y w
    change TM2OutputsInTime Ctr (middle.map id) (some (selected.map id)) q
    rw [List.map_id,List.map_id]
    exact run
  have prepRun := BitMachineCompose.run_compose (A := P) (B := Ctr) (out := Equiv.refl Bool) (inp := Equiv.refl Bool)
    original middle (selected.map (Equiv.refl Bool).symm) p q first cut
  have vRun := B.outputsFun (y,short)
  have whole := BitMachineCompose.run_compose (A := W) (B := B.tm) (out := Equiv.refl Bool) (inp := B.inputAlphabet)
    original selected ([verify y short].map B.outputAlphabet.symm)
    (p+q+2*middle.length+4) (B.time.eval selected.length) prepRun vRun
  have xLen : x.length ≤ original.length := by rw [show original.length = _ from packWitness_length x w]; omega
  have wLen : w.length ≤ original.length := by rw [show original.length = _ from packWitness_length x w]; omega
  have yLen : y.length ≤ ySize.eval original.length :=
    (BitMachineCompose.output_length A x).trans (polynomial_mono ySize xLen)
  have midLen : middle.length ≤ packet.eval original.length := by
    rw [show middle.length = _ from packWitness_length y w]
    simp only [packet,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    omega
  have selectedLen : selected.length ≤ packet.eval original.length := by
    have shortLe : short.length ≤ w.length := (List.take_sublist _ _).length_le
    rw [show selected.length = _ from packWitness_length y short]
    simp only [packet,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    omega
  have prepLe : p ≤ prep.eval original.length := by
    have a : A.time.eval x.length ≤ A.time.eval original.length := polynomial_mono A.time xLen
    dsimp only [prep,p]
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    omega
  have truncateLe : q ≤ truncate.eval original.length := by
    have a := polynomial_mono horner yLen
    have b := polynomial_mono bound yLen
    dsimp only [truncate,q,horner] at *
    simp only [Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    omega
  have shift (l : Nat) (le : l ≤ packet.eval original.length) : 2*l+4 ≤ move.eval original.length := by
    simp only [move,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
    omega
  have vLe : B.time.eval selected.length ≤ B.time.eval (packet.eval original.length) :=
    polynomial_mono B.time selectedLen
  have total : p+q+2*middle.length+4+B.time.eval selected.length+2*selected.length+4 ≤
      (prep+truncate+move+B.time.comp packet+move).eval original.length := by
    simp only [Polynomial.eval_add,Polynomial.eval_comp]
    have m := shift _ midLen
    have s := shift _ selectedLen
    omega
  have start : (packCertificate (x,w)).map (Equiv.refl Bool).invFun = original := List.map_id _
  rw [start]
  exact ⟨whole.toEvalsTo,whole.steps_le_m.trans total⟩

/-- Ordinary polynomial-length certificates and their finite verification
are preserved by polynomial-time many-to-one reductions. -/
theorem HasPolynomialWitnesses.of_reduction {source target : List Bool → Prop} (red : PolyReduces source target)
    (certified : HasPolynomialWitnesses target) : HasPolynomialWitnesses source := by
  obtain ⟨reduce,⟨A⟩,equiv⟩ := red
  obtain ⟨p,V,machine,verified⟩ := certified
  let size := BitMachineCompose.sizeBound A
  refine ⟨p.comp size,fun x w => V (reduce x) (w.take (p.eval (reduce x).length)),
    machine.precompose_bounded A p,fun x => ?_⟩
  constructor
  · intro yes
    obtain ⟨w,hw,test⟩ := (verified (reduce x)).mp ((equiv x).mp yes)
    refine ⟨w,hw.trans ?_,?_⟩
    · rw [Polynomial.eval_comp]
      exact polynomial_mono p (BitMachineCompose.output_length A x)
    · simpa only [List.take_of_length_le hw] using test
  · rintro ⟨w,_,test⟩
    apply (equiv x).mpr
    apply (verified (reduce x)).mpr
    exact ⟨w.take (p.eval (reduce x).length),List.length_take_le _ _,test⟩

theorem NEXP₂Hard.witness_collapse {target : List Bool → Prop} (hard : NEXP₂Hard target)
    (certificates : HasPolynomialWitnesses target) :
    ∀ language, NEXP₂ language → HasPolynomialWitnesses language :=
  fun language member => certificates.of_reduction (hard language member)

end NPOracle.NondeterministicTime
