import Theoretical.Machines.Core.WordBatchModel
import Theoretical.Rank.RankBatchCompile

namespace NPOracle.RawSATBatch

open BitEmit BitOracleTime SATQueryCertificate Polynomial TodaExistential.Timed RankTruncation

theorem compile_words (c : Polynomial Nat) {k : Nat → Nat}
    (hk : Counts (id : List Bool → List Bool) (fun w => k w.length))
    (ask : (w : List Bool) → Transcript (c.eval w.length) → Fin (k w.length) → List Bool)
    (finish : (w : List Bool) → Transcript (c.eval w.length) → Transcript (k w.length) → List Bool)
    (before : ∀ {X : Type} {s : X → List Bool} (w : X → List Bool)
      (t : ∀ x, Transcript (c.eval (w x).length)) (i : ∀ x, Fin (k (w x).length)),
      Writes s w → Writes s (fun x => List.ofFn (t x)) → Counts s (fun x => (i x).val) →
      Writes s (fun x => ask (w x) (t x) (i x)))
    (after : ∀ {X : Type} {s : X → List Bool} (w : X → List Bool)
      (t : ∀ x, Transcript (c.eval (w x).length)) (ans : ∀ x, Transcript (k (w x).length)),
      Writes s w → Writes s (fun x => List.ofFn (t x)) → Writes s (fun x => List.ofFn (ans x)) →
      Writes s (fun x => finish (w x) (t x) (ans x))) :
    WordBatch c k ask finish := by
  let d := fun a : Sample c.eval => k a.1.length
  let src := seed c.eval
  obtain ⟨hw,ht⟩ := read_frame (s := src) (w := Sigma.fst) (r := fun a => List.ofFn a.2)
    (Writes.input src)
  have count : Counts src d := hk.pull Sigma.fst hw
  have each := before (fun z : Rows d => z.1.1) (fun z => z.1.2) (fun z => z.2)
    (hw.row d) (ht.row d) (Counts.column src d)
  have many := Writes.rows count (fun a i => ThresholdEncoding.unary (ask a.1 a.2 i).length ++
    ask a.1 a.2 i) (each.length.unary.append each)
  have generate : Writes src (fun a => frameWords (List.ofFn (ask a.1 a.2))) := by
    refine (count.unary.append many).eq fun a => ?_
    rw [frameWords,List.length_ofFn,List.ofFn_eq_map,List.flatMap_map]
  obtain ⟨G,hG⟩ := generate
  let Y := Σ w : List Bool, Transcript (c.eval w.length) × Transcript (k w.length)
  let reply := fun z : Y => afterInput z.1 z.2.1 z.2.2
  obtain ⟨word,both⟩ := read_frame (s := reply) (w := Sigma.fst)
    (r := fun z => List.ofFn z.2.1 ++ List.ofFn z.2.2) (Writes.input reply)
  have ahead : Writes reply (fun z => List.ofFn z.2.1) :=
    (both.take (word.length.eval c)).eq fun z => List.take_left' List.length_ofFn
  have back : Writes reply (fun z => List.ofFn z.2.2) :=
    (both.drop (word.length.eval c)).eq fun z => List.drop_left' List.length_ofFn
  obtain ⟨H,hH⟩ := after Sigma.fst (fun z => z.2.1) (fun z => z.2.2) word ahead back
  let M := BitOracleAppendInput.machine (replyMachine G) H.machine G.inputBool rfl
    H.inputBool (Equiv.cast H.outputBool)
  let clock := replyTime G + H.clock.comp (X + generatorSize G) + C 4 * X + C 2 * generatorSize G + C 11
  refine ⟨M,clock.comp (C 2 * X + C 1 + c),fun O w t => ?_⟩
  obtain ⟨batch,valid,listed⟩ := trace_replies G O
  have size : ∀ bits, (repliesWith O G bits).length ≤ (generatorSize G).eval bits.length := by
    intro bits
    exact (frame_output_length O (G.generate bits)).trans
      (BitMachineCompose.output_length (timedGenerator G) bits)
  have complete := BitOracleAppendInput.polynomial_append_input_trace (replyMachine G) O
    (replyTime G) (generatorSize G) valid size G.inputBool (show Bool = Bool from rfl)
    rfl rfl (timedGenerator H) H.inputBool rfl
  obtain ⟨terminal,run,halt,reads⟩ := complete (beforeInput w t)
  have gen : G.generate (beforeInput w t) = frameWords (List.ofFn (ask w t)) := hG ⟨w,t⟩
  have log := listed (beforeInput w t) (List.ofFn (ask w t)) (by rw [gen,read_frame_words])
  have timeEq : (clock.comp (C 2 * X + C 1 + c)).eval w.length =
      clock.eval (beforeInput w t).length := by
    simp only [eval_comp,eval_add,eval_mul,eval_C,eval_X,before_input_length]
  refine ⟨terminal,?_,halt,reads.trans ?_⟩
  · rw [timeEq,← log]
    exact run
  · change H.generate (beforeInput w t ++ repliesWith O G (beforeInput w t)) = _
    unfold repliesWith
    rw [gen,RawSATBatchOracleTM.frameOutput,read_frame_words]
    change H.generate (beforeInput w t ++ (List.ofFn (ask w t)).map O) = _
    rw [List.map_ofFn]
    have framed : beforeInput w t ++ List.ofFn (O ∘ ask w t) = afterInput w t (O ∘ ask w t) := by
      simp [beforeInput,afterInput,frame,List.append_assoc]
    rw [framed]
    exact hH ⟨w,t,O ∘ ask w t⟩

end NPOracle.RawSATBatch
