import Theoretical.Machines.Circuits.FormulaWriterModel
import Theoretical.Machines.BitOracle.BitWriterRows

namespace NPOracle.BitEmit

open BoundedTM2 ThresholdEncoding

theorem shiftCode_eq {m n : Nat} (base : Nat) (f : UnboundedFormula (Fin n)) (g : Fin n → Fin m)
    (hg : ∀ i, (g i).val = base + i.val) :
    encodeFormula (f.renameInputs g) = shiftCode base f := by
  unfold shiftCode
  induction f with
  | literal => rfl
  | input i => simp only [UnboundedFormula.renameInputs, encodeFormula, hg, Fin.val_natAdd]
  | neg _ ih | all _ ih | any _ ih => simp only [UnboundedFormula.renameInputs, encodeFormula, ih]

variable {A B : Type} {s : A → List Bool} {n base : A → Nat}

theorem Writes.fixedList (xs : List B) (f : A → B → List Bool) (h : ∀ b, Writes s (fun a => f a b)) :
    Writes s (fun a => xs.flatMap (f a)) := by
  induction xs with
  | nil => exact Writes.fixed _ []
  | cons b _ ih => exact (h b).append ih

namespace Form

variable {p q r : (a : A) → UnboundedFormula (Fin (n a))}

theorem literal (b : Bool) :
    Form s base (fun a => (UnboundedFormula.literal b : UnboundedFormula (Fin (n a)))) :=
  Writes.fixed _ [false,false,b]

theorem input (hb : Counts s base) (i : (a : A) → Fin (n a)) (hi : Counts s (fun a => (i a).val)) :
    Form s base (fun a => UnboundedFormula.input (i a)) :=
  (Writes.fixed _ [false,true,false]).append (hb.add hi).unary

theorem neg (hp : Form s base p) : Form s base (fun a => (p a).neg) :=
  (Writes.fixed _ [false,true,true]).append hp

theorem all {k : Nat} (f : (a : A) → Fin k → UnboundedFormula (Fin (n a)))
    (h : ∀ i, Form s base (fun a => f a i)) :
    Form s base (fun a => UnboundedFormula.all (f a)) :=
  (Writes.fixed _ ([true,false,false] ++ unary k)).append
    (Writes.fixedList (List.finRange k) (fun a i => shiftCode (base a) (f a i)) h)

theorem any {k : Nat} (f : (a : A) → Fin k → UnboundedFormula (Fin (n a)))
    (h : ∀ i, Form s base (fun a => f a i)) :
    Form s base (fun a => UnboundedFormula.any (f a)) :=
  (Writes.fixed _ ([true,false,true] ++ unary k)).append
    (Writes.fixedList (List.finRange k) (fun a i => shiftCode (base a) (f a i)) h)

theorem both (hp : Form s base p) (hq : Form s base q) :
    Form s base (fun a => (p a).both (q a)) := by
  unfold UnboundedFormula.both
  apply all
  refine Fin.cases hp (fun _ => hq)

theorem either (hp : Form s base p) (hq : Form s base q) :
    Form s base (fun a => (p a).either (q a)) := by
  unfold UnboundedFormula.either
  apply any
  refine Fin.cases hp (fun _ => hq)

theorem select (hp : Form s base p) (hq : Form s base q) (hr : Form s base r) :
    Form s base (fun a => (p a).select (q a) (r a)) :=
  (hp.both hq).either (hp.neg.both hr)

theorem branch {c : A → Bool} (hc : Tests s c) (hp : Form s base p) (hq : Form s base q) :
    Form s base (fun a => if c a then p a else q a) :=
  (Writes.branch hc hp hq).eq fun a => by simp [apply_ite (shiftCode (base a))]

theorem table [Enumeration B] (f : (a : A) → B → UnboundedFormula (Fin (n a)))
    (hf : Registers s base f) : Form s base (fun a => tableAny (f a)) :=
  any (fun a i => f a (Enumeration.entries (A := B))[i.val]) (fun _ => hf _)

theorem selectTable [Enumeration B] {f g : (a : A) → B → UnboundedFormula (Fin (n a))}
    (hf : Registers s base f) (hg : Registers s base g) :
    Form s base (fun a => BoundedTM2.selectTable (f a) (g a)) :=
  table _ (fun v => (hf v).both (hg v))

theorem mapTable {C : Type} [Enumeration B] [DecidableEq C] (g : B → C)
    {f : (a : A) → B → UnboundedFormula (Fin (n a))} (hf : Registers s base f) :
    Registers s base (fun a => BoundedTM2.mapTable g (f a)) :=
  fun _ => selectTable hf (fun _ => literal _)

end Form

end NPOracle.BitEmit
