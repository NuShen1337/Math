import Theoretical.Hierarchy.Toda.TodaEmitBuilder

namespace NPOracle.TodaExistential.Emit

open BitEmit Network ParityIsolation

variable {A : Type} {X Y S : A → Type} {w n base off : A → Nat} {s bits : A → List Bool}
  {addr : (a : A) → X a → Nat} {b : (a : A) → Numbering (Y a)}

theorem isolate {C : (a : A) → Wires (X a) (n a) → Builder (X a) (Y a) (w a)}
    (hn : Counts s n) (hw : Counts s w) (hy : Sized s b)
    (hbits : Writes s bits) (hoff : Counts s off)
    (h : ∀ {B : Type} {t : B → List Bool} (u : B → A), Writes t (fun v => s (u v)) →
      ∀ (x : (v : B) → Wires (X (u v)) (n (u v))), Linear t (fun v => addr (u v)) x →
        Built t (fun v => addr (u v)) (fun v => b (u v)) (fun v => C (u v) (x v)))
    {wire : (a : A) → Wires (X a) (StaticParity.arity (Slots (n a)) (n a + w a))}
    (hb : Counts s base) (lin : Linear s addr wire) :
    Ready s addr base (fun a => iso (n a) (b a))
      (fun a => Network.isolate (C a) (readTape (n a) (bits a) (off a)) (wire a)) := by
  let q := fun a => Slots (n a)
  let table := fun a => cells (n a) (n a+2)
  let aux := fun a => (table a).join (b a)
  have hq := slots_count hn
  have htab : Sized s table := (hn.add (Counts.constant _ 1)).mul (hn.add (Counts.constant _ 2))
  have haux : Sized s aux := Counts.add htab hy
  unfold Network.isolate iso
  apply Emit.static hq (hn.add hw) lin
  · have bank := slot_base hb haux q
    have wires := lin.block hq (hn.add hw)
    have x := Linear.left (q := fun v : Rows q => n v.1) (w := fun v => w v.1) wires
    let trial := fun v : Rows q => (finProdFinEquiv (m := 9) (n := n v.1+3)).symm v.2
    have rows := (hn.add (Counts.constant s 3)).row q
    have ix := Counts.column s q
    have j : Counts (rowInput s q) (fun v => (trial v).1.val) := ix.div rows
    have m : Counts (rowInput s q) (fun v => (trial v).2.val) := ix.mod rows
    have hashPart := hash_read (hn.row q) bank x (hbits.row q) (hoff.row q)
      (fun v => (trial v).1) (fun v => (trial v).2) j m
    have verify := Built.run (h (B := Rows q) (t := rowInput s q) Sigma.fst ((Writes.input s).row q)
      (fun v i => block (wire v.1) v.2 (i.castAdd (w v.1))) x)
      (bank.add (Counts.row htab q))
      (Linear.right (w := fun v => w v.1) wires (hn.row q))
    exact Emit.conjunction hashPart verify
  · apply Emit.direct
    apply Formula.any hq
    apply Formula.input
    exact (lin.answers.row q).atIndex Sigma.snd (Counts.column s q)

def twoTapes (n : Nat) (bits : List Bool) (off : Nat) : DoubleTape n :=
  (readTape n bits off, readTape n bits (off + (Numbering.coins n).width))

private theorem choose_tape (n : Nat) (bits : List Bool) (off : Nat) (i : Fin 2) :
    (if i.val = 0 then (twoTapes n bits off).1 else (twoTapes n bits off).2) =
      readTape n bits (off + (Numbering.coins n).width * i.val) := by
  by_cases hi : i.val = 0
  · simp [hi,twoTapes]
  · simp [show i.val = 1 by omega,twoTapes]

variable {C : (a : A) → S a → Wires (X a) (n a) → Builder (X a) (Y a) (w a)}
  {tape : (a : A) → AmplifiedSeed (S a) (n a)}

theorem Copies.existential (h : Copies s addr b C tape)
    (hn : Counts s n) (hw : Counts s w) (hy : Sized s b)
    (hbits : Writes s bits) (hoff : Counts s off) :
    Built s addr (fun a => .ex (n a) (b a))
      (fun a => Network.existential (C a) (tape a,twoTapes (n a) (bits a) (off a))) := by
  intro B t u hu base wire hb lin
  have hy' := hy.pull u hu
  have hn' := hn.pull u hu
  have width := arity ((Counts.constant _ 2).mul (rounds_count hn')) (hw.pull u hu)
  have inner := arity (slots_count hn') (hn'.add width)
  have hq := Counts.constant t 2
  let q := fun _ : B => 2

  unfold Network.existential Numbering.ex
  apply Emit.static hq inner lin
  · have bank := slot_base hb ((hy'.amp hn').iso hn') q
    have wires := lin.block hq inner
    have offset := ((hoff.pull u hu).row q).add (((coin_count hn').row q).mul (Counts.column t q))
    simp only [choose_tape]
    apply Emit.isolate (hn'.row q) (width.row q) ((hy'.amp hn').pull Sigma.fst ((Writes.input t).row q))
      ((hbits.pull u hu).row q) offset _ bank wires
    intro D d g hg x hx
    exact h.amplify hn hw hy (fun v => u (g v).1) ((hu.row q).pull g hg) x hx
  · apply Emit.direct
    apply Formula.either
    · apply Formula.input
      exact lin.answers.atIndex (fun _ => 0) (Counts.constant _ 0)
    · apply Formula.input
      exact lin.answers.atIndex (fun _ => 1) (Counts.constant _ 1)

theorem Copies.universal (h : Copies s addr b C tape)
    (hn : Counts s n) (hw : Counts s w) (hy : Sized s b)
    (hbits : Writes s bits) (hoff : Counts s off) :
    Built s addr (fun a => .neg (.ex (n a) (.neg (b a))))
      (fun a => Network.universal (C a) (tape a,twoTapes (n a) (bits a) (off a))) := by
  have hc : Copies s addr (fun a => .neg (b a)) (fun a r x => Network.negate (C a r x)) tape := by
    intro B t u hu i x hi hx
    exact Built.negate (h u hu i x hi hx) (hw.pull u hu) (hy.pull u hu)

  have hw' := arity (Counts.constant _ 1) hw
  exact Built.negate (hc.existential hn hw' hy.neg hbits hoff) (next_count hn hw') (hy.neg.ex hn)

end NPOracle.TodaExistential.Emit
