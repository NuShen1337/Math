import Theoretical.Machines.SAT.SATBlockDecisionModel
import Theoretical.Machines.SAT.SATBlockMatrixTM
import Theoretical.Hierarchy.Advice.AdaptiveSATDualBlocks
import Theoretical.Machines.BitOracle.BitGeneratorSerial

namespace NPOracle.SATBlockMatrixTM

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks BatchAdvice

noncomputable section

private def flipHead : FinTM2 where
  K := Unit
  Γ := fun _ => Bool
  Λ := Unit
  σ := Bool
  k₀ := ()
  k₁ := ()
  main := ()
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ := .pop () (fun _ b => !(b.getD false))
    (.push () id (.load (fun _ => false) .halt))

private def invert : Generator where
  machine := flipHead
  inputBool := rfl
  outputBool := rfl
  generate bits := (!(bits.head?.getD false)) :: bits.tail
  clock := Polynomial.C 1
  runs bits := by
    rw [Polynomial.eval_C]
    refine ⟨⟨⟨1,?_⟩,le_rfl⟩⟩
    change flipHead.step (initList flipHead bits) =
      some (haltList flipHead ((!(bits.head?.getD false)) :: bits.tail))
    simp [flipHead, FinTM2.step, TM2.step, TM2.stepAux, initList, haltList, Function.update]
    congr 2

private theorem stopped (G R : Generator) (c : Cfg G R) (halt : c.l = none) :
    (machine G R).step c = none := by
  change TM2.step (instructions G R) c = none
  cases c
  cases halt
  rfl

private theorem unique (G R : Generator) (coins calls : Polynomial Nat) (word first second third : List Bool)
    {a b : Bool} (h : returns G R coins calls word first second third a)
    (k : returns G R coins calls word first second third b) : a = b := by
  obtain ⟨c,⟨h⟩,halt,bit⟩ := h
  obtain ⟨d,⟨k⟩,stop,out⟩ := k
  let entry := start G R (uniformLayout G coins calls word.length) word first second third
  have hc : c ∈ StateTransition.eval (machine G R).step entry :=
    mem_eval.mpr ⟨reaches_of_evalsTo _ h.toEvalsTo,stopped G R c halt⟩
  have hd : d ∈ StateTransition.eval (machine G R).step entry :=
    mem_eval.mpr ⟨reaches_of_evalsTo _ k.toEvalsTo,stopped G R d stop⟩
  rw [Part.mem_unique hc hd, out] at bit
  exact (List.cons.inj bit).1.symm

theorem returns_iff (G R : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (out : Output s),
    (∀ tape a, R.generate (frame (frame word (tapeWord tape)) (List.ofFn a)) = [out tape a]) →
    ∀ (first : Transcript s.firstSize) (second : Transcript s.secondSize) (third : Transcript s.thirdSize) (bit : Bool),
    returns G R coins calls word (List.ofFn first) (List.ofFn second) (List.ofFn third) bit ↔
      check s (uniformQuery G coins calls word) out first second third = bit := by
  dsimp only
  intro out output first second third bit
  have run := run_matrix G R coins calls word out output first second third
  constructor
  · exact fun h => unique G R coins calls word _ _ _ run h
  · rintro rfl; exact run

/-- One complementing transducer works for all input lengths. In both
quantifier orders the predicate observes a timed run on the raw blocks. -/
theorem dual_machines (R : Generator) :
    ∃ N : Generator, (∀ input b, R.generate input = [b] → N.generate input = [!b]) ∧
    ∀ (G : Generator) (coins calls : Polynomial Nat) (word : List Bool),
    let s := uniformLayout G coins calls word.length
    let query := uniformQuery G coins calls word
    ∀ (out : Output s) (answer : Bool),
      (∀ tape a, R.generate (frame (frame word (tapeWord tape)) (List.ofFn a)) = [out tape a]) →
      3 * eventCount (Tape s.coins) (fun tape =>
        out tape (run (fun i past => CircuitSATGeneratorTM.SAT (query tape i past))) ≠ answer) ≤
        Fintype.card (Tape s.coins) →
      ((∃ first : Transcript s.firstSize, ∀ second : Transcript s.secondSize, ∃ third : Transcript s.thirdSize,
        returns G R coins calls word (List.ofFn first) (List.ofFn second) (List.ofFn third) true) ↔ answer = true) ∧
      ((∀ first : Transcript s.firstSize, ∃ second : Transcript s.secondSize, ∀ third : Transcript s.thirdSize,
        returns G N coins calls word (List.ofFn first) (List.ofFn second) (List.ofFn third) false) ↔ answer = true) := by
  let N := BitGeneratorSerial.compose R invert
  have neg : ∀ input b, R.generate input = [b] → N.generate input = [!b] := by
    intro input b h
    change invert.generate (R.generate input) = [!b]
    rw [h]
    rfl
  refine ⟨N,neg,?_⟩
  intro G coins calls word
  dsimp only
  intro out answer output error
  have both := generated_dual_binary_blocks G coins calls word out answer error
  have positive := returns_iff G R coins calls word out output
  have negative := returns_iff G N coins calls word (fun tape a => !(out tape a))
    (fun tape a => neg _ _ (output tape a))
  simpa only [positive,negative] using both

end

end NPOracle.SATBlockMatrixTM
