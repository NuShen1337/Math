import Theoretical.Rank.RankBatchCompile
import Theoretical.Rank.RankProgramChain

namespace NPOracle.RankTruncation

open BitEmit AdaptiveSATBlocks

open RawSATBatch BitOracleTime SATQueryCertificate Polynomial

variable {X : Type} {s : X → List Bool} {n : X → Nat}

theorem parity_writer {b : X → Bool} (hb : Tests s b) (hn : Counts s n)
    (r : ∀ x, Transcript (n x)) (hr : Writes s (fun x => List.ofFn (r x))) :
    Tests s (fun x => Bool.xor (b x) (BatchAdvice.countBits (r x) % 2 == 1)) := by
  have bit := Tests.digit (f := fun z : Rows n => r z.1) (hr.row n)
    (fun z => z.2) (Counts.column s n)
  have size := hn.bits r bit
  exact (hb.xor ((size.mod (Counts.constant _ 2)).equal (Counts.constant _ 1))).same fun _ => rfl

theorem result_writer {b f : X → Bool} (hb : Tests s b) (hf : Tests s f)
    (hn : Counts s n) (r : ∀ x, Transcript (n x+1)) (hr : Writes s (fun x => List.ofFn (r x))) :
    Tests s (fun x => result (b x) (r x) (f x)) := by
  have sent := Tests.digit (f := r) hr (fun x => Fin.last (n x)) hn
  exact sent.cond hf (parity_writer hb (hn.add (Counts.constant _ 1)) r hr)

theorem sample_writer (hn : Counts s n) (t : ∀ x, Transcript (n x+1))
    (ht : Writes s (fun x => List.ofFn (t x))) :
    Writes s (fun x => List.ofFn (sampleTape (t x))) :=
  (Writes.blocks (n := fun _ => 1) (bits := t) hn ht).1

theorem add_coin (p : Polynomial Nat) : ∃ q : Polynomial Nat, toss p.eval = q.eval := by
  refine ⟨p+1,?_⟩
  funext i
  simp [toss]

variable (c p : Polynomial Nat) (D : Family c.eval)

theorem install (clock : Clocked D) :
    ∃ A, Implements A (toss c.eval) (toss p.eval)
      (fun w t i => query (c := c.eval) w (sampleTape t) i.val) (trial D p.eval) := by
  refine assemble (add_coin c) (add_coin p) _ _ ?_ ?_
  · intro Y src w t i hw ht hi
    exact hi.unary.append (hw.pair (sample_writer (hw.length.eval c) t ht))
  · intro Y src w t ans hw ht ha
    have tape := sample_writer (hw.length.eval c) t ht
    have fair := Tests.digit (f := t) ht (fun x => Fin.last (c.eval (w x).length)) (hw.length.eval c)
    have base := Uniform.bottom clock (fun x => ⟨w x,sampleTape (t x)⟩) (hw.pair tape)
    exact result_writer base fair (hw.length.eval p) ans ha

end NPOracle.RankTruncation
