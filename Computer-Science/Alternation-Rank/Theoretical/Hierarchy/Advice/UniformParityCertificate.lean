import Theoretical.Hierarchy.Advice.UniformParityCertificateModel
import Theoretical.Hierarchy.Advice.AdviceTable
import Theoretical.Hierarchy.Advice.UniformParityTimedCheck
import Theoretical.Hierarchy.Advice.FixedCheckerTapes
import Theoretical.Hierarchy.Advice.RawParityAdvice

namespace NPOracle.RawParityWitnessVerifierTM.UniformCheck

open BinaryResidue BitEmit SATQueryCertificate TodaExistential.Timed OracleDecision
  LocalArithmetization BitOracleTime BitOracleCount

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

open Polynomial RawSATBatch

attribute [local irreducible] coins slots degreeBound

theorem covers : ∃ p : Polynomial Nat, Covers p.eval := by
  obtain ⟨r,hr⟩ := timed.1.bound
  obtain ⟨k,hk⟩ := timed.2.1.bound
  obtain ⟨q,hq⟩ := timed.2.2.1.length.bound
  let d := k + 1 + (2 * X + 1 + r)
  refine ⟨X + q.comp d, fun w => ?_⟩
  simp only [eval_add,eval_X,eval_comp]
  refine ⟨Nat.le_add_right _ _,fun t i => ?_⟩
  let z : Rows count := ⟨⟨w,t⟩,i⟩
  have bound : (rowInput seed count z).length ≤ d.eval w.length := by
    have h1 := hr w
    have h2 := i.isLt.trans_le (hk w)
    simp only [id_eq] at h1 h2
    simp only [rowInput,seed,z,List.length_append,frame,ThresholdEncoding.unary_length,
      List.length_ofFn,d,eval_add,eval_one,eval_mul,eval_ofNat,eval_X]
    omega
  exact (hq z).trans ((nat_polynomial_eval_monotone q bound).trans (Nat.le_add_left _ _))

theorem wrong_count (w : List Bool) (candidate : List Bool → Bool)
    (wrong : candidate w ≠ wordCircuitParity w) :
    4 * eventCount (Transcript (coins w.length)) (fun t => run w candidate t = true) ≤
      Fintype.card (Transcript (coins w.length)) := by
  let T := Transcript (coins w.length)
  let ok := fun t : T => run w candidate t = true
  have h : (eventCount T ok : ℝ) / (Fintype.card T : ℝ) ≤ 1 / 4 := by
    rw [← uniformPrior_event]
    refine (le_of_eq ?_).trans (sound w candidate wrong)
    apply Finset.sum_congr rfl
    intro t _
    change uniformPrior T t * (@ite ℝ (ok t) (Classical.propDecidable _) 1 0) =
      uniformPrior T t * ((indicator (ok t) 1 : Nat) : ℝ)
    by_cases e : ok t <;> simp [indicator,e]
  have pos : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  have le := (div_le_iff₀ pos).mp h
  have count : (4 : ℝ) * eventCount T ok ≤ Fintype.card T := by linarith
  exact_mod_cast count

variable {P : AdviceTable} {m : Nat} {a : P.RowsAt m} {w : List Bool} {b : Bool}

open AdaptiveSATBlocks

private theorem honest {v : List Bool} (ok : P.Exact parityLanguage m a) (h : v.length ≤ m) :
    ∃ y, P.check m a v (wordCircuitParity v) y = true := by
  apply (ok v h _).mpr
  exact (Bool.eq_iff_iff.mpr (@decide_eq_true_iff (parityLanguage v)
    (Classical.propDecidable _))).symm

private def localCheck {n k : Nat} (test : List Bool → Bool → Transcript k → Bool)
    (q : Fin n → List Bool) (f : Transcript n → Bool) (z : Transcript (n + n*k)) : Bool :=
  let data := readPair (m := n) (n := n*k) z
  f data.1 && (List.ofFn (fun i => test (q i) (data.1 i) (readTable data.2 i))).all id

private theorem supply {n k : Nat} (test : List Bool → Bool → Transcript k → Bool)
    (q : Fin n → List Bool) (f : Transcript n → Bool) (answers : Transcript n)
    (ok : ∀ i, ∃ y, test (q i) (answers i) y = true) (done : f answers = true) :
    ∃ z, localCheck test q f z = true := by
  choose ys hyv using ok
  let proof : Transcript (n*k) := fun i =>
    ys (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  have decoded (i : Fin n) : readTable proof i = ys i := by
    funext j
    unfold readTable proof
    rw [Equiv.symm_apply_apply]
  refine ⟨Fin.addCases answers proof,?_⟩
  have split : readPair (m := n) (n := n*k) (Fin.addCases answers proof) = (answers,proof) :=
    by simp [readPair]
  simp only [localCheck,split,done,Bool.true_and,List.all_eq_true,List.mem_ofFn]
  rintro _ ⟨i,rfl⟩
  rw [id_eq,decoded]
  exact hyv i

private theorem extract {n k : Nat} (test : List Bool → Bool → Transcript k → Bool)
    (q : Fin n → List Bool) (f : Transcript n → Bool) (strong : NoConflictingAnswers test)
    (h : ∃ z, localCheck test q f z = true) :
    f (fun i => completedAnswer test (q i)) = true := by
  obtain ⟨z,hz⟩ := h
  let data := readPair (m := n) (n := n*k) z
  simp only [localCheck,Bool.and_eq_true,List.all_eq_true,List.mem_ofFn] at hz
  have ans : (fun i => completedAnswer test (q i)) = data.1 := by
    funext j
    exact completed_answer_agrees _ strong (w := readTable data.2 j) (hz.2 _ ⟨j,rfl⟩)
  rw [ans]
  exact hz.1

theorem accepts (ok : P.Exact parityLanguage m a) (t : Transcript (coins w.length))
    (fit : ∀ i, (query w t i).length ≤ m) : Pass P m a w (wordCircuitParity w) t :=
  supply (P.check m a) (query w t) (post w t (wordCircuitParity w))
    (fun i => wordCircuitParity (query w t i)) (fun i => honest ok (fit i))
    (complete w wordCircuitParity (fun _ => rfl) t)

theorem sound_path (strong : NoConflictingAnswers (P.check m a))
    (start : ∃ y, P.check m a w b y = true) (t : Transcript (coins w.length))
    (h : Pass P m a w b t) :
    run w (completedAnswer (P.check m a)) t = true := by
  rw [run,completed_answer_agrees _ strong start.choose_spec]
  exact extract (P.check m a) (query w t) (post w t b) strong h

theorem false_accepts (strong : NoConflictingAnswers (P.check m a))
    (start : ∃ y, P.check m a w b y = true) (wrong : b ≠ wordCircuitParity w) :
    4 * eventCount (Transcript (coins w.length)) (Pass P m a w b) ≤
      Fintype.card (Transcript (coins w.length)) := by
  have err := (completed_answer_agrees _ strong start.choose_spec).trans_ne wrong
  exact (Nat.mul_le_mul_left _ (eventCount_mono (sound_path strong start))).trans (wrong_count _ _ err)

end NPOracle.RawParityWitnessVerifierTM.UniformCheck
