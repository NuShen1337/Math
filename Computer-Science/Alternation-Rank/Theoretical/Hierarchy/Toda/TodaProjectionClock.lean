import Theoretical.Hierarchy.Toda.TodaThreeBlocks
import Theoretical.Hierarchy.Toda.TodaUniform

namespace NPOracle.TodaExistential.Timed.Projection

open Polynomial Turing StateTransition RawSATBatch SATQueryCertificate BitEmit ThresholdEncoding

noncomputable def size (p : Polynomial Nat) : Polynomial Nat := X + 1 + X + p

theorem size_eq (p : Polynomial Nat) (w : List Bool) (x : Transcript (p.eval w.length)) :
    (frame w (List.ofFn x)).length = (size p).eval w.length := by
  simp only [frame,List.length_append,unary_length,List.length_ofFn,size,eval_add,eval_one,eval_X]

/-- The new matrix receives the extra witness as the first block. It
only needs to prepend a length field to the old input and all blocks. -/
private theorem generator (p : Polynomial Nat) :
    ∃ G : Generator, ∀ w tail : List Bool, G.generate (fixedInput w ++ tail) =
      unary ((size p).eval w.length) ++ (fixedInput w ++ tail) := by
  let src := fun a : List Bool × List Bool => frame a.1 a.2
  have hw := (read_frame (s := src) (w := Prod.fst) (r := Prod.snd) (Writes.input src)).1
  obtain ⟨G,hG⟩ := (hw.length.eval (size p)).unary.append (Writes.input src)
  exact ⟨G,fun w t => hG (w,t)⟩

noncomputable def time (D : Description) (p g : Polynomial Nat) :=
  let m := size p
  let t := D.blocks.inputSize.comp m
  g.comp (m + t) + D.clock.comp m + 2 * (m + 1 + m + t) + 4

theorem compile (D : Description) (p : Polynomial Nat) :
    ∃ (V : Verifier) (clock : Polynomial Nat), ∀ (w : List Bool) (x : Transcript (p.eval w.length))
      (y : Transcript (D.width (frame w (List.ofFn x)))) {n : Nat} (z : Transcript n) (bit : Bool),
      List.ofFn z = List.ofFn x ++ List.ofFn y →
      D.verifier.Runs (D.clock.eval (frame w (List.ofFn x)).length)
        (fixedInput (frame w (List.ofFn x))) y bit →
      V.Runs (clock.eval w.length) (fixedInput w) z bit := by
  obtain ⟨G,hG⟩ := generator p
  let A := timedGenerator G
  let B := D.verifier
  let M := BitMachineCompose.machine A.tm B.tm A.outputAlphabet B.input
  refine ⟨FiniteControl.restrict M A.inputAlphabet B.output,time D p G.clock,?_⟩
  intro w x y n z bit hz hb
  let u := frame w (List.ofFn x)
  let src := fixedInput w ++ List.ofFn z
  let mid := fixedInput u ++ List.ofFn y
  have hu : u.length = (size p).eval w.length := size_eq p w x
  have eq : src = u ++ List.ofFn y := by
    unfold src u
    rw [hz,← List.append_assoc]
    rfl
  have image : G.generate src = mid := by
    rw [hG,← hu]
    change unary u.length ++ src = mid
    rw [eq]
    exact (List.append_assoc ..).symm
  have first : TM2OutputsInTime A.tm (src.map A.inputAlphabet.symm)
      (some (mid.map A.outputAlphabet.symm)) (G.clock.eval src.length) := by
    rw [← image]
    exact A.outputsFun _
  obtain ⟨d,hd,halt,res⟩ := hb
  obtain ⟨e,⟨steps⟩,done,answer⟩ := Ports.sequence_run (out := A.outputAlphabet) (inp := B.input)
    _ mid _ _ first hd halt
  refine FiniteControl.simulate M A.inputAlphabet B.output _ _ _ e ?_ done (answer.trans res)
  have hy : (List.ofFn y).length = D.blocks.inputSize.eval u.length := by
    rw [List.length_ofFn]
    exact D.blocks.input_eq u.length
  have bound : (time D p G.clock).eval w.length =
      G.clock.eval src.length + D.clock.eval u.length + 2 * mid.length + 4 := by
    simp only [time,eval_add,eval_comp,eval_one,eval_mul,eval_ofNat,eq,mid,fixedInput,
      List.length_append,unary_length,hy,hu]
  rw [bound]
  exact steps

end NPOracle.TodaExistential.Timed.Projection
