import Theoretical.Witness.RelativeSearchModel
import Paper.CompleteNegative

namespace NPOracle.OracleDiagonal.Relative.Search

open ClockedVerifier (accepts)
open Polynomial

def number : Word → Nat
  | [] => 0
  | b::w => (if b then 2^w.length else 0) + number w

theorem of_bits {n : Nat} (v : Transcript n) : number (List.ofFn v) = binaryValue v := by
  induction n with
  | zero => simp [number,binaryValue]
  | succ n ih =>
    rw [List.ofFn_succ,number,List.length_ofFn,ih,binaryValue]

theorem number_lt (w : Word) : number w < 2^w.length := by
  have h := binary_bound w.get
  rwa [← of_bits,List.ofFn_get] at h

theorem canonical (w : Word) (n : Nat) (hn : w.length = n) :
    List.ofFn (binaryTranscript n (number w)) = w := by
  subst n
  have h : number w = binaryValue w.get := by simpa using of_bits w.get
  rw [h,encode_binaryValue,List.ofFn_get]

theorem appended (x y : Word) : number (x++y) = number x * 2^y.length + number y := by
  induction x with
  | nil => simp [number]
  | cons b x ih =>
    cases b <;> simp only [List.cons_append,number,List.length_append,ih,
      Bool.false_eq_true,ite_false,ite_true,pow_add] <;> ring

theorem ones (k : Nat) : number (List.replicate k true) + 1 = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,number,List.length_replicate,ite_eq_left rfl,pow_succ]
    omega

def mid (x : Word) (k : Nat) := number x * 2^(k+1) + 2^k

theorem interior (x : Word) (k q : Nat) (len : x.length + (k+1) = q) :
    0 < mid x k ∧ mid x k < 2^q := by
  have low := Nat.two_pow_pos k
  have high := Nat.mul_le_mul_right (2^(k+1)) (number_lt x)
  rw [Nat.succ_mul,← pow_add,len] at high
  rw [pow_succ] at high
  unfold mid
  rw [pow_succ]
  omega

theorem label (x : Word) (k q : Nat) (len : x.length + (k+1) = q) :
    x ++ false :: List.replicate k true = List.ofFn (binaryTranscript q (mid x k - 1)) := by
  let y := x ++ false :: List.replicate k true
  have hy : y.length = q := by simpa [y] using len
  have e : number y + 1 = mid x k := by
    simp only [y,appended,List.length_cons,List.length_replicate,number,
      Bool.false_eq_true,ite_false,zero_add,Nat.add_assoc,ones,mid]
  rw [← e,Nat.add_sub_cancel]
  exact (canonical y q hy).symm

theorem advance_prefix (x : Word) (b : Bool) (k : Nat) :
    number (x++[b]) * 2^k = if b then mid x k else number x * 2^(k+1) := by
  cases b <;> simp [appended,number,mid,pow_succ] <;> ring

theorem last (x : Word) (b : Bool) : (number (x++[b]) % 2 == 1) = b := by
  cases b <;> simp [appended,number]

end NPOracle.OracleDiagonal.Relative.Search
