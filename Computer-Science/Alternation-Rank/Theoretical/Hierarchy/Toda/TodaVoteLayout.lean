import Theoretical.Hierarchy.Toda.TodaVotePad

namespace NPOracle.TodaVote

open BitEmit

def reshape (n m : Nat) : Transcript (n*m) ≃ (Fin n → Transcript m) where
  toFun x i j := x (finProdFinEquiv (i,j))
  invFun a k := a (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv x := by funext i; exact congrArg x (finProdFinEquiv.apply_symm_apply i)
  right_inv a := by funext i j; simp

def trial (m b : Nat) : Transcript (m+(b+1)+1) ≃ Trial m b :=
  (Fin.consEquiv (fun _ : Fin (m+(b+1)+1) => Bool)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) (split m (b+1)))

def unpack (m b : Nat) :
    Transcript ((2*b+1)*(m+(b+1)+1)) ≃ Samples m b :=
  (reshape (2*b+1) _).trans (Equiv.piCongrRight (fun _ => trial m b))

def layout (m b : Nat) :
    Transcript (b+(2*b+1)*(m+(b+1)+1)) ≃ Transcript b × Samples m b :=
  (split b _).trans (Equiv.prodCongr (Equiv.refl _) (unpack m b))

variable {A : Type} {s : A → List Bool} {m n b : A → Nat}

theorem row_bits {x : (a : A) → Transcript (n a*m a)} (hm : Counts s m)
    (hx : Writes s (fun a => List.ofFn (x a))) :
    Writes (rowInput s n) (fun r => List.ofFn (reshape (n r.1) (m r.1) (x r.1) r.2)) := by
  let u := fun r : Rows n => m r.1
  let t := rowInput s n
  have len : Counts t u := hm.row n
  have off := len.mul (Counts.column s n)
  let cell := fun (r : Rows n) (j : Fin (u r)) => reshape (n r.1) (m r.1) (x r.1) r.2 j
  have test : Tests (rowInput t u) (fun r => cell r.1 r.2) := by
    refine (((hx.row n).row u).bit ((Counts.column t u).add (off.row u))).same fun r => ?_
    have hi := (finProdFinEquiv (r.1.2,r.2)).isLt
    simp only [finProdFinEquiv_apply_val,u] at hi
    simp only [u,List.getElem?_ofFn,hi,↓reduceDIte,Option.getD_some]
    rfl
  refine (Writes.rows len (fun r i => [cell r i]) test).eq fun r => ?_
  rw [List.ofFn_eq_map]
  change _ = (List.finRange (u r)).map (cell r)
  induction List.finRange (u r) with
  | nil => rfl
  | cons i xs ih => simp only [List.flatMap_cons,List.singleton_append,List.map_cons,ih]

theorem trial_bits {x : (a : A) → Transcript (m a+(b a+1)+1)}
    (hm : Counts s m) (hx : Writes s (fun a => List.ofFn (x a))) :
    Tests s (fun a => (trial (m a) (b a) (x a)).1) ∧
    Writes s (fun a => List.ofFn (trial (m a) (b a) (x a)).2.1) ∧
    Writes s (fun a => List.ofFn (trial (m a) (b a) (x a)).2.2) := by
  constructor
  · refine hx.head.same fun a => ?_
    rw [List.ofFn_succ]
    rfl
  · have tail : Writes s (fun a => List.ofFn (fun i : Fin (m a + (b a+1)) => x a i.succ)) := by
      refine (hx.drop (Counts.constant _ 1)).eq fun a => ?_
      rw [List.ofFn_succ]
      rfl
    exact separate (n := fun a => b a+1) hm tail

theorem samples_bits {x : (a : A) → Transcript ((2*b a+1)*(m a+(b a+1)+1))}
    (hm : Counts s m) (hb : Counts s b) (hx : Writes s (fun a => List.ofFn (x a))) :
    let n := fun a => 2*b a+1
    let u := fun r : Rows n => unpack (m r.1) (b r.1) (x r.1) r.2
    let t := rowInput s n
    Tests t (fun r => (u r).1) ∧
      Writes t (fun r => List.ofFn (u r).2.1) ∧ Writes t (fun r => List.ofFn (u r).2.2) := by
  intro n u t
  have width := (hm.add (hb.add (Counts.constant s 1))).add (Counts.constant s 1)
  have rows := row_bits (n := n) width hx
  exact trial_bits (b := fun r => b r.1) (hm.row n) rows

end NPOracle.TodaVote
