import Theoretical.Hierarchy.Toda.TodaGateWriter
import Theoretical.Machines.BitOracle.BitWriterState
import Theoretical.Hierarchy.Field.ResidueInterpolationTM

namespace NPOracle.Krentel

open BitEmit ThresholdEncoding

private inductive Phase where
  | start | next (b : Bool) | tag (a b : Bool) | number (address : Bool)
  deriving Fintype

private def move : Phase → Bool → Phase
  | .start,b => .next b
  | .next a,b => .tag a b
  | .tag true _,_ => .number false
  | .tag false true,false => .number true
  | .tag false _ ,_ => .start
  | .number a,b => if b then .number a else .start

private def address : Phase → Bool
  | .number true => true
  | _ => false

private def scanner : BitStream.Table :=
  ⟨Phase,inferInstance,.start,fun p b => (move p b,none),fun p => some (address p)⟩

private def emit (base : Nat) (inside bit : Bool) : List Bool :=
  if inside then (if bit then [true,true] else unary base) else [bit]

private def expand (base : Nat) (p : Phase) : List Bool → List Bool
  | [] => []
  | b::bs => emit base (address p) b ++ expand base (move p b) bs

private theorem rows (base : Nat) (p : Phase) (w : List Bool) :
    (List.finRange w.length).flatMap (fun i =>
      emit base ((scanner.scan p (w.take i.val)).headD false) (w[i.val]?.getD false)) =
      expand base p w := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,List.finRange_succ,List.flatMap_cons,List.flatMap_map,expand]
    exact congrArg (List.append (emit base (address p) b)) (ih (move p b))

private theorem numbers (base k : Nat) (tail : List Bool) :
    expand base (.number true) (unary k ++ tail) =
      unary (2*k+base) ++ expand base .start tail ∧
    expand base (.number false) (unary k ++ tail) =
      unary k ++ expand base .start tail := by
  induction k with
  | zero => simp [unary,expand,emit,address,move]
  | succ k ih =>
    rw [show unary (k+1) = true :: unary k from rfl,
      show 2*(k+1)+base = 2*k+base+2 by omega]
    simp only [List.cons_append,expand,move,ite_true,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

private theorem formula {n m : Nat} (base : Nat) (f : Fin n → Fin m)
    (hf : ∀ i, (f i).val = 2*i.val + base) (q : UnboundedFormula (Fin n)) (tail : List Bool) :
    expand base .start (encodeFormula q ++ tail) =
      encodeFormula (q.renameInputs f) ++ expand base .start tail := by
  induction q generalizing tail with
  | literal b => cases b <;> rfl
  | input i =>
    simp only [encodeFormula,UnboundedFormula.renameInputs,hf,List.append_assoc]
    exact congrArg (List.append [false,true,false]) (numbers base i.val tail).1
  | neg q ih => exact congrArg (List.append [false,true,true]) (ih tail)
  | @all k children ih | @any k children ih =>
    have group (l : List (Fin k)) :
        expand base .start (l.flatMap (fun i => encodeFormula (children i)) ++ tail) =
        l.flatMap (fun i => encodeFormula ((children i).renameInputs f)) ++ expand base .start tail := by
      induction l with
      | nil => rfl
      | cons i l rest => simp only [List.flatMap_cons,List.append_assoc,ih,rest]
    simp only [encodeFormula,UnboundedFormula.renameInputs,List.append_assoc]
    first
    | exact congrArg (List.append [true,false,false])
        ((numbers base k _).2.trans (congrArg (List.append (unary k)) (group _)))
    | exact congrArg (List.append [true,false,true])
        ((numbers base k _).2.trans (congrArg (List.append (unary k)) (group _)))

theorem rename_writer {A : Type} {s : A → List Bool} {n m base : A → Nat}
    (q : ∀ a, UnboundedFormula (Fin (n a))) (f : ∀ a, Fin (n a) → Fin (m a))
    (hf : ∀ a i, (f a i).val = 2*i.val + base a)
    (hb : Counts s base) (hq : Writes s (fun a => encodeFormula (q a))) :
    Writes s (fun a => encodeFormula ((q a).renameInputs (f a))) := by
  let len := fun a => (encodeFormula (q a)).length
  have idx := Counts.column s len
  have scan := (((hq.row len).take idx).map (stream scanner false)).head
  have bit := (hq.row len).bit idx
  have row := Writes.branch scan (Writes.branch bit (Writes.fixed _ [true,true]) (hb.row len).unary) bit
  refine (Writes.rows hq.length (fun a i => emit (base a)
    ((scanner.scan Phase.start ((encodeFormula (q a)).take i.val)).headD false)
    ((encodeFormula (q a))[i.val]?.getD false)) row).eq fun a => ?_
  rw [rows]
  simpa only [List.append_nil,expand] using formula (base a) (f a) (hf a) (q a) []

end NPOracle.Krentel
