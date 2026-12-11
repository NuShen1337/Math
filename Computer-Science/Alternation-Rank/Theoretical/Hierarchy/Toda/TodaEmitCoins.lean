import Theoretical.Hierarchy.Toda.TodaEmitScan

namespace NPOracle.TodaExistential.Emit

open BitEmit Network ParityIsolation Quantifiers

/-- The packed tape stores one rectangular array of each height per trial. -/
def subtotal (n m : Nat) := ∑ i : Fin m, i.val * (n+1)

def position (n off trial height row column : Nat) :=
  off + (subtotal n height + (column + (n+1)*row) + subtotal n (n+3)*trial)

def readTape (n : Nat) (bits : List Bool) (off : Nat) : BatchTape n :=
  decodeCoinTape fun i => bits[off + ((Numbering.coins n).index i).val]?.getD false

def read (qs : Quantifiers) (bits : List Bool) (off : Nat) : Seed qs :=
  decodeSeed qs (fun i => bits[off + ((coinOrder qs).index i).val]?.getD false)

private theorem order_coin {n : Nat} (j : Fin 9) (m : Fin (n+3)) (r : Fin m.val) (c : Fin n ⊕ Unit) :
    ((Numbering.coins n).index (j,⟨m,r,c⟩)).val =
      subtotal n m.val + (Sum.elim Fin.val (fun _ => n) c + (n+1)*r.val) + subtotal n (n+3)*j.val := by
  let a := (Numbering.fin n).join ⟨1, finOneEquiv.symm⟩
  let f (i : Fin (n+3)) := (Numbering.fin i.val).pair a
  change (finSigmaFinEquiv (n := fun i => (f i).width) ⟨m,(f m).index (r,c)⟩).val +
    subtotal n (n+3)*j.val = _
  rw [finSigmaFinEquiv_apply]
  cases c with
  | inl i => rfl
  | inr u => cases u; rfl

private theorem read_field (b : Bool) : boolBit (fieldBit b) = b := by cases b <;> decide

theorem row_coin {n : Nat} (bits : List Bool) (off : Nat) (j : Fin 9) (m : Fin (n+3))
    (r : Fin (n+2)) (c : Fin n ⊕ Unit) :
    let z := paddedRow m (readTape n bits off j m) r
    boolBit (Sum.elim z.1 (fun _ => z.2) c) =
      if r.val < m.val then
        bits[position n off j.val m.val r.val (Sum.elim Fin.val (fun _ => n) c)]?.getD false
      else false := by
  dsimp only [paddedRow]
  split
  · rename_i h

    have e := order_coin j m ⟨r.val,h⟩ c
    cases c <;> simp only [readTape, decodeCoinTape,Sum.elim_inl,Sum.elim_inr,read_field,e,position]
  · cases c <;> simp [boolBit]

variable {A : Type} {s bits : A → List Bool} {n m off : A → Nat}

theorem total_count (hn : Counts s n) (hm : Counts s m) :
    Counts s (fun a => subtotal (n a) (m a)) :=
  Counts.sum hm (fun a i => i.val * (n a+1))
    ((Counts.column s m).mul ((hn.add (Counts.constant _ 1)).row m))

theorem coin_count (hn : Counts s n) : Counts s (fun a => (Numbering.coins (n a)).width) :=
  (Counts.constant _ 9).mul (total_count hn (hn.add (Counts.constant _ 3)))

theorem position_count {j r c : A → Nat} (hn : Counts s n) (hb : Counts s off) (hj : Counts s j)
    (hm : Counts s m) (hr : Counts s r) (hc : Counts s c) :
    Counts s (fun a => position (n a) (off a) (j a) (m a) (r a) (c a)) :=
  hb.add (((total_count hn hm).add (hc.add ((hn.add (Counts.constant _ 1)).mul hr))).add
    ((total_count hn (hn.add (Counts.constant _ 3))).mul hj))

theorem coin_test {j : A → Fin 9} {height : (a : A) → Fin (n a+3)} {r : (a : A) → Fin (n a+2)}
    (hn : Counts s n) (hw : Writes s bits) (hb : Counts s off) (hj : Counts s (fun a => (j a).val))
    (hm : Counts s (fun a => (height a).val)) (hr : Counts s (fun a => (r a).val))
    (c : (a : A) → Fin (n a) ⊕ Unit) (hc : Counts s (fun a => Sum.elim Fin.val (fun _ => n a) (c a))) :
    Tests s (fun a =>
      let z := paddedRow (height a) (readTape (n a) (bits a) (off a) (j a) (height a)) (r a)
      boolBit (Sum.elim z.1 (fun _ => z.2) (c a))) := by
  have bit := hw.bit (position_count hn hb hj hm hr hc)
  refine (Writes.branch (hr.lt hm) bit (Writes.fixed _ [false])).eq fun a => ?_
  dsimp only
  rw [row_coin]
  simp only [decide_eq_true_eq]
  split <;> rfl

theorem hash_read {X : A → Type} {addr : (a : A) → X a → Nat} {base : A → Nat}
    {wire : (a : A) → Wires (X a) (n a)}
    (hn : Counts s n) (hb : Counts s base) (lin : Linear s addr wire)
    (hw : Writes s bits) (hoff : Counts s off)
    (j : A → Fin 9) (m : (a : A) → Fin (n a+3))
    (hj : Counts s (fun a => (j a).val)) (hm : Counts s (fun a => (m a).val)) :
    Ready s addr base (fun a => cells (n a) (n a+2))
      (fun a => hashTest (m a) (readTape (n a) (bits a) (off a) (j a) (m a)) (wire a)) := by
  let k := fun a => n a + 2
  apply Emit.hash hn hb lin
  · exact coin_test (j := fun v : Rows k => j v.1) (height := fun v => m v.1) (r := Sigma.snd)
      (hn.row k) (hw.row k) (hoff.row k) (Counts.row hj k) (Counts.row hm k) (Counts.column s k)
      (fun _ => .inr ()) (hn.row k)
  · let t := nested n k
    exact coin_test (j := fun v : Rows t => j v.1.1) (height := fun v => m v.1.1) (r := Sigma.snd)
      ((hn.row n).row t) ((hw.row n).row t) ((hoff.row n).row t)
      ((Counts.row hj n).row t) ((Counts.row hm n).row t) (Counts.column _ _)
      (fun v => .inl v.1.2) ((Counts.column s n).row t)

end NPOracle.TodaExistential.Emit
