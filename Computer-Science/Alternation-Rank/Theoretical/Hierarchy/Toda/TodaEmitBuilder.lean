import Theoretical.Hierarchy.Toda.TodaEmitCoins

namespace NPOracle.TodaExistential.Emit

open BitEmit Network ParityIsolation

variable {A : Type} {X Y S : A → Type} {w n : A → Nat} {s : A → List Bool}
  {addr : (a : A) → X a → Nat} {b : (a : A) → Numbering (Y a)}

/-- A network may occur under more selectors. Additional inputs carry
the selector indices and the starting addresses of the two wire ranges. -/
def Built (s : A → List Bool) (addr : (a : A) → X a → Nat)
    (b : (a : A) → Numbering (Y a)) (C : (a : A) → Builder (X a) (Y a) (w a)) : Prop :=
  ∀ ⦃B : Type⦄ ⦃t : B → List Bool⦄ (u : B → A), Writes t (fun v => s (u v)) →
    ∀ {base : B → Nat} {wire : (v : B) → Wires (X (u v)) (w (u v))}, Counts t base →
      Linear t (fun v => addr (u v)) wire →
      Ready t (fun v => addr (u v)) base (fun v => b (u v)) (fun v => C (u v) (wire v))

theorem Built.run {C : (a : A) → Builder (X a) (Y a) (w a)}
    (h : Built s addr b C) {base : A → Nat} {wire : (a : A) → Wires (X a) (w a)}
    (hb : Counts s base) (lin : Linear s addr wire) :
    Ready s addr base b (fun a => C a (wire a)) := h id (Writes.input _) hb lin

def Sized (s : A → List Bool) (b : (a : A) → Numbering (Y a)) :=
  Counts s (fun a => (b a).width)

theorem Sized.pull {B : Type} {t : B → List Bool} (h : Sized s b) (u : B → A)
    (hu : Writes t (fun v => s (u v))) : Sized t (fun v => b (u v)) :=
  Counts.pull h u hu

theorem Sized.batch {Z : A → Type} {c : (a : A) → Numbering (Z a)}
    (hq : Counts s n) (hb : Sized s b) (hc : Sized s c) :
    Sized s (fun a => .batch (n a) (b a) (c a)) := (hq.mul hb).add hc

theorem Sized.neg (h : Sized s b) : Sized s (fun a => .neg (b a)) :=
  Sized.batch (Counts.constant _ 1) h (show Sized s (fun _ => Numbering.empty) from Counts.constant _ 0)

theorem rounds_count (hn : Counts s n) : Counts s (fun a => rounds (n a)) :=
  (Counts.constant s 8).mul (hn.add (Counts.constant _ 4))

theorem slots_count (hn : Counts s n) : Counts s (fun a => Slots (n a)) :=
  (Counts.constant s 9).mul (hn.add (Counts.constant _ 3))

def amp {Y : Type} (n : Nat) (b : Numbering Y) : Numbering (AmpAux n Y) :=
  .batch (2*rounds n) b (cells (2*rounds n) (rounds n+1))

def iso {Y : Type} (n : Nat) (b : Numbering Y) : Numbering (IsoAux n Y) :=
  .batch (Slots n) ((cells n (n+2)).join b) .empty

theorem Sized.amp (h : Sized s b) (hn : Counts s n) : Sized s (fun a => Emit.amp (n a) (b a)) := by
  have r := rounds_count hn
  have q := (Counts.constant _ 2).mul r
  exact (Counts.mul q h).add ((q.add (Counts.constant _ 1)).mul (r.add (Counts.constant _ 1)))

theorem Sized.iso (h : Sized s b) (hn : Counts s n) : Sized s (fun a => Emit.iso (n a) (b a)) :=
  ((slots_count hn).mul (((hn.add (Counts.constant _ 1)).mul (hn.add (Counts.constant _ 2))).add h)).add
    (Counts.constant _ 0)

theorem Sized.ex (h : Sized s b) (hn : Counts s n) : Sized s (fun a => .ex (n a) (b a)) :=
  ((Counts.constant _ 2).mul ((h.amp hn).iso hn)).add (Counts.constant _ 0)

theorem next_count (hn : Counts s n) (hw : Counts s w) :
    Counts s (fun a => nextWidth (n a) (w a)) :=
  arity (Counts.constant _ 2) (arity (slots_count hn)
    (hn.add (arity ((Counts.constant _ 2).mul (rounds_count hn)) hw)))

theorem Built.negate {C : (a : A) → Builder (X a) (Y a) (w a)}
    (h : Built s addr b C) (hw : Counts s w) (hy : Sized s b) :
    Built s addr (fun a => .neg (b a)) (fun a => Network.negate (C a)) := by
  intro B t u hu base wire hb lin
  have hw' := hw.pull u hu
  have hq := Counts.constant t 1
  unfold Network.negate Numbering.neg
  apply Emit.static hq hw' lin
  · exact h (fun v => u v.1) (hu.row _) (slot_base hb (hy.pull u hu) _) (lin.block hq hw')
  · apply Emit.direct
    apply Formula.neg
    apply Formula.input
    exact lin.answers.atIndex (fun _ => 0) (Counts.constant _ 0)

def Copies (s : A → List Bool) (addr : (a : A) → X a → Nat) (b : (a : A) → Numbering (Y a))
    (C : (a : A) → S a → Wires (X a) (n a) → Builder (X a) (Y a) (w a))
    (tape : (a : A) → AmplifiedSeed (S a) (n a)) : Prop :=
  ∀ ⦃B : Type⦄ ⦃t : B → List Bool⦄ (u : B → A), Writes t (fun v => s (u v)) →
    ∀ (i : (v : B) → Fin (2 * rounds (n (u v)))) (x : (v : B) → Wires (X (u v)) (n (u v))),
    Counts t (fun v => (i v).val) → Linear t (fun v => addr (u v)) x →
    Built t (fun v => addr (u v)) (fun v => b (u v)) (fun v => C (u v) (tape (u v) (i v)) (x v))

theorem Copies.amplify {C : (a : A) → S a → Wires (X a) (n a) → Builder (X a) (Y a) (w a)}
    {tape : (a : A) → AmplifiedSeed (S a) (n a)} (h : Copies s addr b C tape)
    (hn : Counts s n) (hw : Counts s w) (hy : Sized s b)
    {B : Type} {t : B → List Bool} (u : B → A) (hu : Writes t (fun v => s (u v)))
    (x : (v : B) → Wires (X (u v)) (n (u v))) (hx : Linear t (fun v => addr (u v)) x) :
    Built t (fun v => addr (u v)) (fun v => amp (n (u v)) (b (u v)))
      (fun v => Network.amplify (C (u v)) (tape (u v)) (x v)) := by
  intro D d g hg base wire hb lin
  let z := fun v => u (g v)
  have hz : Writes d (fun v => s (z v)) := hu.pull g hg
  have hr := rounds_count (hn.pull z hz)
  have hq := (Counts.constant _ 2).mul hr
  have hw' := hw.pull z hz
  have hy' := hy.pull z hz
  unfold Network.amplify amp
  apply Emit.static hq hw' lin
  · have xx : Linear d (fun v => addr (z v)) (fun v => x (g v)) := by
      obtain ⟨_,he,e⟩ := hx
      exact ⟨_,he.pull g hg,fun v => e (g v)⟩
    let count := fun v => 2 * rounds (n (z v))
    have inner : Built (rowInput d count) (fun v => addr (z v.1)) (fun v => b (z v.1))
        (fun v => C (z v.1) (tape (z v.1) v.2) (x (g v.1))) :=
      h (fun v : Rows count => z v.1) (hz.row count) Sigma.snd _ (Counts.column _ _) (xx.row count)
    exact inner.run (slot_base hb hy' count) (lin.block hq hw')
  · exact Emit.votes hr (hb.add (hq.mul hy')) lin.answers

end NPOracle.TodaExistential.Emit
