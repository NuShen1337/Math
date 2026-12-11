import Theoretical.Machines.BitOracle.BitPowers

namespace NPOracle.BitEmit

variable {A : Type} {s : A → List Bool} {m n : A → Nat} {p q : A → Bool}

theorem Writes.digits (hn : Counts s n) (f : ∀ a, Transcript (n a))
    (bits : Tests (rowInput s n) (fun v => f v.1 v.2)) :
    Writes s (fun a => List.ofFn (f a)) := by
  refine (Writes.rows hn (fun a i => [f a i]) bits).eq fun a => ?_
  rw [List.ofFn_eq_map]
  generalize List.finRange (n a) = xs
  induction xs <;> simp_all

theorem Tests.digit {f : ∀ a, Transcript (n a)}
    (hf : Writes s (fun a => List.ofFn (f a))) (i : ∀ a, Fin (n a))
    (hi : Counts s (fun a => (i a).val)) : Tests s (fun a => f a (i a)) := by
  refine (hf.bit hi).same fun a => ?_
  have lt : (i a).val < (List.ofFn (f a)).length := by simp
  rw [List.getElem?_eq_getElem lt,List.getElem_ofFn,Option.getD_some]

theorem binary_digit (n k : Nat) (i : Fin n) :
    binaryTranscript n k i = decide (2^(n-i.val-1) ≤ k % 2^(n-i.val)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero => simp [binaryTranscript]
    | succ i => simp [binaryTranscript,ih]

theorem Writes.binary (hn : Counts s n) (size : Counts s (fun a => 2^n a))
    (hm : Counts s m) : Writes s (fun a => List.ofFn (binaryTranscript (n a) (m a))) := by
  apply Writes.digits hn
  have left := (hn.row n).sub (Counts.column s n)
  have d := left.binaryPower (size.row n)
    (fun v => Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have lo := (left.sub (Counts.constant _ 1)).binaryPower (size.row n)
    (fun v => Nat.pow_le_pow_right (by decide) (by omega))
  exact (lo.le ((hm.row n).mod d)).same (fun v => (binary_digit _ _ v.2).symm)

end NPOracle.BitEmit
