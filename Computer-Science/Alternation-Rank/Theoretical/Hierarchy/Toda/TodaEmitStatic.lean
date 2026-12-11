import Theoretical.Hierarchy.Toda.TodaEmit

namespace NPOracle.TodaExistential.Emit

open BitEmit Network

variable {A : Type} {s : A → List Bool} {X Y Z : A → Type}
  {addr : (a : A) → X a → Nat} {w q base : A → Nat}

def Linear (s : A → List Bool) (addr : (a : A) → X a → Nat) {n : A → Nat}
    (wire : (a : A) → Wires (X a) (n a)) : Prop :=
  ∃ start, Counts s start ∧ ∀ a j, addr a (wire a j) = start a + j.val

theorem Linear.atIndex {wire : (a : A) → Wires (X a) (w a)} (hw : Linear s addr wire)
    (j : (a : A) → Fin (w a)) (hj : Counts s (fun a => (j a).val)) :
    Counts s (fun a => addr a (wire a (j a))) := by
  obtain ⟨_,h,e⟩ := hw
  exact (h.add hj).same fun a => (e a _).symm

theorem Linear.row {wire : (a : A) → Wires (X a) (w a)} (hw : Linear s addr wire)
    (n : A → Nat) : Linear (rowInput s n) (fun v => addr v.1) (fun v => wire v.1) := by
  obtain ⟨_,h,e⟩ := hw
  exact ⟨_,h.row n, fun v => e v.1⟩

theorem Linear.left {wire : (a : A) → Wires (X a) (q a + w a)} (hw : Linear s addr wire) :
    Linear s addr (fun a (i : Fin (q a)) => wire a (i.castAdd (w a))) := by
  obtain ⟨_,h,e⟩ := hw
  exact ⟨_,h,fun a i => e a _⟩

theorem Linear.right {wire : (a : A) → Wires (X a) (q a + w a)} (hw : Linear s addr wire)
    (hq : Counts s q) : Linear s addr (fun a (i : Fin (w a)) => wire a (i.natAdd (q a))) := by
  obtain ⟨_,h,e⟩ := hw
  exact ⟨_,h.add hq,fun a i => (e a _).trans (Nat.add_assoc ..).symm⟩

theorem arity (hq : Counts s q) (hw : Counts s w) :
    Counts s (fun a => StaticParity.arity (q a) (w a)) :=
  hq.add (hq.mul (hw.add (Counts.constant _ 1)))

variable {wire : (a : A) → Wires (X a) (StaticParity.arity (q a) (w a))}

theorem Linear.answers (lin : Linear s addr wire) :
    Linear s addr (fun a => Network.answers (wire a)) := by
  obtain ⟨b,h,e⟩ := lin
  exact ⟨b,h,fun a i => e a _⟩

theorem Linear.control (lin : Linear s addr wire) (hq : Counts s q) (hw : Counts s w) :
    Counts (rowInput s q) (fun v => addr v.1 (Network.control (wire v.1) v.2)) := by
  obtain ⟨b,h,e⟩ := lin
  have hpos := ((hw.add (Counts.constant _ 1)).row q).mul (Counts.column s q)
  refine ((h.row q).add ((hq.row q).add hpos)).same fun v => ?_
  rw [Network.control, e]
  change _ = b v.1 + (q v.1 + (0 + (w v.1+1)*v.2.val))
  simp

theorem Linear.block (lin : Linear s addr wire) (hq : Counts s q) (hw : Counts s w) :
    Linear (rowInput s q) (fun v => addr v.1) (fun v => Network.block (wire v.1) v.2) := by
  obtain ⟨b,h,e⟩ := lin
  have hpos := ((hw.add (Counts.constant _ 1)).row q).mul (Counts.column s q)
  refine ⟨_, ((h.row q).add ((hq.row q).add hpos)).add (Counts.constant _ 1),fun v j => ?_⟩
  simp only [Network.block,e]
  change b v.1 + (q v.1 + (j.val + 1 + (w v.1+1)*v.2.val)) =
    b v.1 + (q v.1 + (w v.1+1)*v.2.val) + 1 + j.val
  omega

variable {b : (a : A) → Numbering (Y a)} {c : (a : A) → Numbering (Z a)}

def slotBase (base : A → Nat) (b : (a : A) → Numbering (Y a)) (q : A → Nat) (v : Rows q) :=
  base v.1 + (b v.1).width * v.2.val

theorem slot_base (hb : Counts s base) (hy : Counts s (fun a => (b a).width)) (q : A → Nat) :
    Counts (rowInput s q) (slotBase base b q) :=
  (hb.row q).add ((hy.row q).mul (Counts.column _ _))

private theorem at_slot {f : (v : Rows q) → UnboundedFormula (X v.1 ⊕ Y v.1)}
    (h : Formula (rowInput s q) (fun v => locations (addr v.1) (slotBase base b q v) (b v.1)) f) :
    Formula (rowInput s q) (fun v => locations (addr v.1) (base v.1)
      (.batch (q v.1) (b v.1) (c v.1))) (fun v => Network.place (slot v.2) (f v)) := by
  apply Emit.place h
  intro v j
  change base v.1 + (((b v.1).index j).val + (b v.1).width * v.2.val) =
    base v.1 + (b v.1).width * v.2.val + ((b v.1).index j).val
  omega

private theorem at_end {f : (a : A) → UnboundedFormula (X a ⊕ Z a)}
    (h : Formula s (fun a => locations (addr a) (base a + q a * (b a).width) (c a)) f) :
    Formula s (fun a => locations (addr a) (base a) (.batch (q a) (b a) (c a)))
      (fun a => Network.place Sum.inr (f a)) := by
  apply Emit.place h
  intro a j
  exact (Nat.add_assoc ..).symm

/-- The auxiliary rows are always written. A control bit selects only
the output condition, leaving the unselected trace constrained. -/
theorem static (hq : Counts s q) (hw : Counts s w) (lin : Linear s addr wire)
    (verify : (a : A) → Fin (q a) → Wires (X a) (w a) → Network (X a) (Y a))
    (readout : (a : A) → Wires (X a) (q a) → Network (X a) (Z a))
    (hv : Ready (rowInput s q) (fun v => addr v.1) (slotBase base b q) (fun v => b v.1)
      (fun v => verify v.1 v.2 (block (wire v.1) v.2)))
    (hr : Ready s addr (fun a => base a + q a * (b a).width) c
      (fun a => readout a (answers (wire a)))) :
    Ready s addr base (fun a => .batch (q a) (b a) (c a))
      (fun a => staticRead (wire a) (verify a) (readout a)) := by
  constructor
  · apply Formula.both (at_end hr.check)
    exact Formula.all hq _ (at_slot hv.check)
  · apply Formula.both (at_end hr.output)
    apply Formula.all hq
    apply Formula.select
    · apply Formula.input
      exact lin.control hq hw
    · exact at_slot hv.output
    · apply Formula.both
      · apply Formula.neg
        apply Formula.input
        exact (lin.answers.row q).atIndex Sigma.snd (Counts.column _ _)
      · apply Formula.all (hw.row q)
        apply Formula.neg
        apply Formula.input
        exact ((lin.block hq hw).row (fun v => w v.1)).atIndex Sigma.snd (Counts.column _ _)

end NPOracle.TodaExistential.Emit
