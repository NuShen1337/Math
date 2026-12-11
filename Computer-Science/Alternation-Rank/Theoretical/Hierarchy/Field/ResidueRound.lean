import Theoretical.Hierarchy.Field.ResidueRoundModel

namespace NPOracle.BinaryResidue.Rounds

open LocalArithmetization

variable {h r : Nat}

private theorem flag (xs : List (Edge h)) (valid : Bool) (x last : Coefficients h) :
    let state := xs.foldl advance (valid,x)
    (state.1 && equalCodes state.2 last) = (valid && check xs x last) := by
  induction xs generalizing valid x with
  | nil => simp [check]
  | cons y ys ih =>
    change (((ys.foldl advance (valid && equalCodes y.incoming x,y.outgoing)).1 &&
      equalCodes (ys.foldl advance (valid && equalCodes y.incoming x,y.outgoing)).2 last) =
      (valid && check (y::ys) x last))
    rw [ih]
    conv_rhs =>
      rw [check,List.foldl_cons,advance,ih]
    simp [Bool.and_assoc]

theorem check_cons (e : Edge h) (xs : List (Edge h)) (x last : Coefficients h) :
    check (e :: xs) x last = (equalCodes e.incoming x && check xs e.outgoing last) := by
  rw [check,List.foldl_cons,advance,flag,Bool.true_and]

private theorem messages_succ {d : Nat}
    (provide : List (Coefficients h) → Nat → Fin (d+1) → Coefficients h)
    (history : List (Coefficients h)) (tape : Fin (r+1) → Coefficients h) (i : Fin r) :
    messages provide history tape i.succ =
      messages provide (history ++ [tape 0]) (fun j : Fin r => tape j.succ) i := by
  simp only [messages,past,Fin.val_succ,List.ofFn_succ,List.take_succ_cons,
    List.append_assoc,List.singleton_append,Nat.succ_sub_succ_eq_sub]

theorem verify_eq (modulus : Coefficients h) (cs : List Constraint)
    (nodes : Fin (degreeBound cs+1) → Coefficients h)
    (provide : List (Coefficients h) → Nat → Fin (degreeBound cs+1) → Coefficients h)
    (history : List (Coefficients h)) (tape : Fin r → Coefficients h) (claim : Coefficients h) :
    verify modulus cs nodes history tape (messages provide history tape) claim =
      passesSamples modulus cs nodes provide history tape claim := by
  induction r generalizing history claim with
  | zero => simp [verify,check,edges,passesSamples]
  | succ r ih =>
    rw [passesSamples,← ih]
    have first : messages provide history tape 0 = provide history r := by
      simp [messages,past]
    simp only [verify,edges,List.ofFn_succ,check_cons,first,messages_succ,List.append_assoc,
      List.singleton_append,edge]

end NPOracle.BinaryResidue.Rounds
