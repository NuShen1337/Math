import Theoretical.Hierarchy.Toda.TodaEmitStatic

namespace NPOracle.TodaExistential.Emit

open BitEmit Network ThresholdEncoding ParityIsolation

def cells (n k : Nat) := (Numbering.fin (n+1)).pair (.fin k)

variable {A : Type} {s : A → List Bool} {X : A → Type} {addr : (a : A) → X a → Nat}
  {n k base : A → Nat}

abbrev nested {A : Type} (n k : A → Nat) : Rows n → Nat := fun v => k v.1

theorem scan (hn : Counts s n) (hk : Counts s k) (hb : Counts s base)
    (start : (a : A) → Transcript (k a))
    (step : (a : A) → Fin (n a) → Fin (k a) → UnboundedFormula (X a ⊕ Fin (k a)))
    (finish : (a : A) → UnboundedFormula (Fin (k a)))
    (hs : Tests (rowInput s k) (fun v => start v.1 v.2))
    (hu : Formula (rowInput (rowInput s n) (nested n k))
      (fun v => locations (addr v.1.1) (base v.1.1 + k v.1.1 * v.1.2.val) (.fin (k v.1.1)))
      (fun v => step v.1.1 v.1.2 v.2))
    (hf : Formula s (fun a (j : Fin (k a)) => base a + k a * n a + j.val) finish) :
    Ready s addr base (fun a => cells (n a) (k a))
      (fun a => Network.scan (start a) (step a) (finish a)) := by
  constructor
  · apply Formula.both
    · apply Formula.all hk
      apply Formula.agree _ (Formula.bit hs)
      apply Formula.input
      refine ((hb.row k).add (Counts.column s k)).same fun v => ?_
      change _ = base v.1 + (v.2.val + k v.1 * 0)
      simp
    · apply Formula.all hn
      apply Formula.all (hk.row n)
      apply Formula.agree
      · apply Formula.input
        have hi := (Counts.column s n).add (Counts.constant _ 1)
        exact ((hb.row n).row (nested n k)).add ((Counts.column _ _).add
          (((hk.row n).row _).mul (hi.row _)))
      · apply Emit.place hu
        intro v j
        change base v.1.1 + (j.val + k v.1.1 * v.1.2.val) =
          base v.1.1 + k v.1.1 * v.1.2.val + j.val
        omega
  · apply Formula.rename hf
    intro a j
    change base a + (j.val + k a * n a) = base a + k a * n a + j.val
    omega

private theorem previous {r : A → Nat} (hb : Counts s base)
    (j : (a : A) → Fin (r a + 1)) (hj : Counts s (fun a => (j a).val)) :
    Formula s (fun a => locations (addr a) (base a) (.fin (r a + 1)))
      (fun a => Fin.cases (.literal true) (fun h => .input (.inr h.castSucc)) (j a)) := by
  have one := Counts.constant s 1
  have prev := (Writes.fixed _ [false,true,false]).append (hb.add (hj.sub one)).unary
  unfold Formula
  refine (Writes.branch (hj.lt one) (Writes.fixed _ [false,false,true]) prev).eq fun a => ?_
  dsimp only
  generalize j a = u
  induction u using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [Fin.val_succ, Nat.add_sub_cancel, Fin.cases_succ, decide_eq_true_eq,
      Nat.not_lt.mpr (Nat.le_add_left 1 i.val), ite_false]
    rfl

theorem votes {r : A → Nat} {wire : (a : A) → Wires (X a) (2 * r a)}
    (hr : Counts s r) (hb : Counts s base) (lin : Linear s addr wire) :
    Ready s addr base (fun a => cells (2*r a) (r a+1)) (fun a => Network.votes (wire a)) := by
  have hn := (Counts.constant s 2).mul hr
  have hk := hr.add (Counts.constant _ 1)
  unfold Network.votes
  apply scan hn hk hb
  · exact Writes.fixed _ [false]
  · let n := fun a => 2*r a
    let k := fun a => r a + 1
    have start := ((hb.row n).add ((hk.row n).mul (Counts.column s n))).row (nested n k)
    have j := Counts.column (rowInput s n) (nested n k)
    apply Formula.select
    · apply Formula.input
      exact ((lin.row n).atIndex Sigma.snd (Counts.column s n)).row (nested n k)
    · exact previous start Sigma.snd j
    · apply Formula.input
      exact start.add j
  · apply Formula.input
    exact (hb.add (hk.mul hn)).add hr

theorem hash {wire : (a : A) → Wires (X a) (n a)}
    (hn : Counts s n) (hb : Counts s base) (lin : Linear s addr wire)
    (m : (a : A) → Fin (n a + 3)) (t : (a : A) → Tape (n a) (m a).val)
    (h0 : Tests (rowInput s (fun a => n a + 2))
      (fun v => boolBit (paddedRow (m v.1) (t v.1) v.2).2))
    (h1 : Tests (rowInput (rowInput s n) (nested n (fun a => n a + 2)))
      (fun v => boolBit ((paddedRow (m v.1.1) (t v.1.1) v.2).1 v.1.2))) :
    Ready s addr base (fun a => cells (n a) (n a + 2))
      (fun a => hashTest (m a) (t a) (wire a)) := by
  let k := fun a => n a + 2
  have hk := hn.add (Counts.constant s 2)
  unfold hashTest
  apply scan hn hk hb _ _ _ h0
  · have start := ((hb.row n).add ((hk.row n).mul (Counts.column s n))).row (nested n k)
    apply Formula.xor
    · apply Formula.input
      exact start.add (Counts.column _ _)
    · apply Formula.branch h1 _ (Formula.literal false)
      apply Formula.input
      exact ((lin.row n).atIndex Sigma.snd (Counts.column s n)).row (nested n k)
  · apply Formula.all hk
    apply Formula.neg
    apply Formula.input
    exact ((hb.add (hk.mul hn)).row k).add (Counts.column _ _)

end NPOracle.TodaExistential.Emit
