import Theoretical.Hierarchy.Toda.TodaVoteCheck
import Theoretical.Hierarchy.Toda.TodaWitness

namespace NPOracle.TodaVote

open Turing Polynomial BitEmit RawSATBatch SATQueryCertificate TodaExistential.Timed
  ThresholdEncoding

abbrev Inputs (n : List Bool → Nat) := Σ w : List Bool, Transcript (n w)

def source {n : List Bool → Nat} (a : Inputs n) := beforeInput a.1 a.2

private def resize {m n : Nat} (h : m = n) : Transcript m ≃ Transcript n :=
  Equiv.cast (congrArg Transcript h)

private theorem unchanged {m n : Nat} (h : m = n) (x : Transcript m) :
    List.ofFn (resize h x) = List.ofFn x := by subst n; rfl

/-- Turn a uniform bit test on a framed word and a fixed length witness
into a #P witness machine without changing the witness multiplicity. -/
theorem sharp_of_tests (p : Polynomial Nat) (n : List Bool → Nat)
    (hn : ∀ w, p.eval w.length = n w) (test : (w : List Bool) → Transcript (n w) → Bool)
    (ht : Tests (source (n := n)) (fun a => test a.1 a.2)) :
    InSharpP (fun w => eventCount _ (fun x => test w x = true)) := by
  obtain ⟨G,hG⟩ := ht
  let A := timedGenerator G
  let W := FiniteControl.restrict A.tm A.inputAlphabet A.outputAlphabet
  let time := G.clock.comp (X + 1 + X + p)
  let P : WitnessProblem := ⟨W,time,p⟩
  have run (w : List Bool) (x : Transcript (p.eval w.length)) :
      W.Runs (time.eval w.length) (fixedInput w) x (test w (resize (hn w) x)) := by
    let s := fixedInput w ++ List.ofFn x
    have val : G.generate s = [test w (resize (hn w) x)] := by
      have he := hG ⟨w,resize (hn w) x⟩
      change G.generate (fixedInput w ++ List.ofFn (resize (hn w) x)) = _ at he
      rw [unchanged] at he
      exact he
    have bound : time.eval w.length = G.clock.eval s.length := by
      simp only [time,eval_comp,eval_add,eval_X,eval_one,s,fixedInput,List.length_append,
        unary_length,List.length_ofFn]
    rw [bound]
    refine FiniteControl.simulate A.tm A.inputAlphabet A.outputAlphabet _ _ _
      (haltList A.tm ((G.generate s).map A.outputAlphabet.symm)) (A.outputsFun s) rfl ?_
    rw [BitMachineCompose.halt_at,val]
    rfl
  refine ⟨P,fun w x => ⟨_,run w x⟩,funext fun w => reindex (resize (hn w)) ?_⟩
  intro x

  constructor
  · intro hx
    exact (W.circuit_eval _ _ _ _ (run w x)).symm.trans
      (W.circuit_eval (fixedInput w) x (time.eval w.length) true hx)
  · intro h
    have r := run w x
    rw [h] at r
    exact r

theorem votes_sharp (G : Generator) (m b : Polynomial Nat) :
    InSharpP (fun w => votes (m := m.eval w.length) (b := b.eval w.length)
      (fun r => padded (G.generate (beforeInput w r)))) := by
  let n := fun w : List Bool => width (m.eval w.length) (b.eval w.length)
  let p := b + (2*b+1)*(m+(b+1)+1)
  let test := fun w : List Bool => evaluate G w (m.eval w.length) (b.eval w.length)
  have eq (w : List Bool) : p.eval w.length = n w := by
    simp only [p,n,width,eval_add,eval_mul,eval_ofNat,eval_one]
  have ht : Tests (source (n := n)) (fun a => test a.1 a.2) := by
    obtain ⟨hw,hx⟩ := read_frame (w := fun a : Inputs n => a.1) (r := fun a => List.ofFn a.2)
      (Writes.input (source (n := n)))
    exact evaluate_writer G (s := source (n := n)) (w := fun a => a.1)
      (m := fun a => m.eval a.1.length) (b := fun a => b.eval a.1.length)
      (x := fun a => a.2) hw (hw.length.eval m) (hw.length.eval b) hx
  have h := sharp_of_tests p n eq test ht
  exact Eq.mp (congrArg InSharpP (funext fun w : List Bool =>
    evaluate_count G w (m.eval w.length) (b.eval w.length))) h

end NPOracle.TodaVote
