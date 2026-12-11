import Theoretical.Machines.BitOracle.BitWriterIndex
import Theoretical.Hierarchy.Toda.TodaEmitModel

namespace NPOracle.TodaExistential.Emit

open BitEmit ThresholdEncoding

theorem code_fin {n : Nat} (p : UnboundedFormula (Fin n)) :
    code Fin.val p = encodeFormula p := by
  induction p with
  | literal | input => rfl
  | neg _ ih | all _ ih | any _ ih => simp only [code, encodeFormula, ih]

theorem code_rename {X Y : Type} (b : Y → Nat) (u : X → Y) (p : UnboundedFormula X) :
    code b (p.renameInputs u) = code (b ∘ u) p := by
  induction p with
  | literal | input => rfl
  | neg _ ih | all _ ih | any _ ih => simp only [code, UnboundedFormula.renameInputs, ih]

private theorem code_both {X : Type} (b : X → Nat) (p q : UnboundedFormula X) :
    code b (p.both q) = [true,false,false] ++ unary 2 ++ (code b p ++ code b q) := by
  unfold UnboundedFormula.both
  rw [code, show List.finRange 2 = [0,1] from rfl]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

private theorem code_either {X : Type} (b : X → Nat) (p q : UnboundedFormula X) :
    code b (p.either q) = [true,false,true] ++ unary 2 ++ (code b p ++ code b q) := by
  unfold UnboundedFormula.either
  rw [code, show List.finRange 2 = [0,1] from rfl]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

variable {A : Type} {X Y : A → Type} {s : A → List Bool} {addr : (a : A) → X a → Nat}
  {p q r : (a : A) → UnboundedFormula (X a)}

namespace Formula

theorem input (i : (a : A) → X a) (hi : Counts s (fun a => addr a (i a))) :
    Formula s addr (fun a => .input (i a)) :=
  (Writes.fixed _ [false,true,false]).append hi.unary

theorem literal (b : Bool) : Formula s addr (fun _ => .literal b) :=
  Writes.fixed _ [false,false,b]

theorem bit {b : A → Bool} (hb : Tests s b) : Formula s addr (fun a => .literal (b a)) :=
  (Writes.fixed _ [false,false]).append hb

theorem rename (hp : Formula s addr p) {target : (a : A) → Y a → Nat}
    (f : (a : A) → X a → Y a) (e : ∀ a x, target a (f a x) = addr a x) :
    Formula s target (fun a => (p a).renameInputs (f a)) := by
  unfold Formula at *
  refine hp.eq fun a => ?_
  rw [code_rename, show target a ∘ f a = addr a from funext (e a)]

theorem neg (hp : Formula s addr p) : Formula s addr (fun a => .neg (p a)) :=
  (Writes.fixed _ [false,true,true]).append hp

theorem both (hp : Formula s addr p) (hq : Formula s addr q) :
    Formula s addr (fun a => (p a).both (q a)) := by
  unfold Formula at *
  simp only [code_both]
  exact (Writes.fixed _ _).append (hp.append hq)

theorem either (hp : Formula s addr p) (hq : Formula s addr q) :
    Formula s addr (fun a => (p a).either (q a)) := by
  unfold Formula at *
  simp only [code_either]
  exact (Writes.fixed _ _).append (hp.append hq)

theorem agree (hp : Formula s addr p) (hq : Formula s addr q) :
    Formula s addr (fun a => (p a).agree (q a)) :=
  (hp.both hq).either (hp.neg.both hq.neg)

theorem xor (hp : Formula s addr p) (hq : Formula s addr q) :
    Formula s addr (fun a => (p a).xor (q a)) :=
  (hp.neg.both hq).either (hp.both hq.neg)

theorem select (hp : Formula s addr p) (hq : Formula s addr q) (hr : Formula s addr r) :
    Formula s addr (fun a => (p a).select (q a) (r a)) :=
  (hp.both hq).either (hp.neg.both hr)

theorem branch {b : A → Bool} (hb : Tests s b) (hp : Formula s addr p) (hq : Formula s addr q) :
    Formula s addr (fun a => if b a then p a else q a) := by
  unfold Formula at *
  exact (Writes.branch hb hp hq).eq fun a => by simp [apply_ite (code (addr a))]

theorem all {n : A → Nat} (hn : Counts s n)
    (f : (a : A) → Fin (n a) → UnboundedFormula (X a))
    (h : Formula (rowInput s n) (fun v => addr v.1) (fun v => f v.1 v.2)) :
    Formula s addr (fun a => .all (f a)) :=
  ((Writes.fixed _ [true,false,false]).append hn.unary).append
    (Writes.rows hn (fun a i => code (addr a) (f a i)) h)

theorem any {n : A → Nat} (hn : Counts s n)
    (f : (a : A) → Fin (n a) → UnboundedFormula (X a))
    (h : Formula (rowInput s n) (fun v => addr v.1) (fun v => f v.1 v.2)) :
    Formula s addr (fun a => .any (f a)) :=
  ((Writes.fixed _ [true,false,true]).append hn.unary).append
    (Writes.rows hn (fun a i => code (addr a) (f a i)) h)

end Formula

theorem direct {base : A → Nat} (hp : Formula s addr p) :
    Ready s addr base (fun _ => Numbering.empty) (fun a => Network.direct (p a)) :=
  ⟨Formula.literal true, hp.rename (fun _ => Sum.inl) (fun _ _ => rfl)⟩

theorem place {Z : A → Type} {base next : A → Nat}
    {b : (a : A) → Numbering (Y a)} {c : (a : A) → Numbering (Z a)}
    {f : (a : A) → UnboundedFormula (X a ⊕ Y a)}
    (h : Formula s (fun a => locations (addr a) (base a) (b a)) f)
    (u : (a : A) → Y a → Z a)
    (e : ∀ a j, next a + ((c a).index (u a j)).val = base a + ((b a).index j).val) :
    Formula s (fun a => locations (addr a) (next a) (c a)) (fun a => Network.place (u a) (f a)) :=
  h.rename (fun a => Sum.map id (u a)) (by intro a j; cases j with
    | inl => rfl
    | inr j => exact e a j)

theorem conjunction {Z : A → Type} {base : A → Nat}
    {b : (a : A) → Numbering (Y a)} {c : (a : A) → Numbering (Z a)}
    {U : (a : A) → Network (X a) (Y a)} {V : (a : A) → Network (X a) (Z a)}
    (hu : Ready s addr base b U)
    (hv : Ready s addr (fun a => base a + (b a).width) c V) :
    Ready s addr base (fun a => (b a).join (c a)) (fun a => Network.conjunction (U a) (V a)) := by
  have l (a : A) (j : Y a) :
      base a + (((b a).join (c a)).index (.inl j)).val = base a + ((b a).index j).val := rfl
  have r (a : A) (j : Z a) :
      base a + (((b a).join (c a)).index (.inr j)).val =
      base a + (b a).width + ((c a).index j).val := (Nat.add_assoc ..).symm
  exact ⟨(place hu.check (fun _ => Sum.inl) l).both (place hv.check (fun _ => Sum.inr) r),
    (place hu.output (fun _ => Sum.inl) l).both (place hv.output (fun _ => Sum.inr) r)⟩

end NPOracle.TodaExistential.Emit
