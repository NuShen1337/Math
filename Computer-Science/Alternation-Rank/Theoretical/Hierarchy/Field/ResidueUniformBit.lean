import Theoretical.Hierarchy.Field.ResidueUniformOrder
import Theoretical.Machines.BitOracle.BitDigits

namespace NPOracle.BinaryResidue.Uniform

open BinaryIrreducible BitEmit

variable {A : Type} {s : A → List Bool} {m n k : A → Nat}
  {u : ∀ a, Coefficients (n a)} {v : ∀ a, Coefficients (m a)}

theorem entry_writer (hn : Counts s n) (size : Counts s (fun a => 2^n a)) (hk : Counts s k) :
    Writes s (fun a => coeffs (entry (n a) (k a))) :=
  (Writes.binary hn size hk).eq fun _ => (entry_code _ _).symm

theorem times {f g : A → ZMod 2} (hf : Tests s (fun a => coefficientCode (f a)))
    (hg : Tests s (fun a => coefficientCode (g a))) :
    Tests s (fun a => coefficientCode (f a * g a)) :=
  (hf.and hg).same fun a => (by decide : ∀ x y : ZMod 2,
    (coefficientCode x && coefficientCode y) = coefficientCode (x*y)) (f a) (g a)

theorem plus {f g : A → ZMod 2} (hf : Tests s (fun a => coefficientCode (f a)))
    (hg : Tests s (fun a => coefficientCode (g a))) :
    Tests s (fun a => coefficientCode (f a + g a)) :=
  (hf.xor hg).same fun a => (by decide : ∀ x y : ZMod 2,
    Bool.xor (coefficientCode x) (coefficientCode y) = coefficientCode (x+y)) (f a) (g a)

theorem add_writer {b : ∀ a, Coefficients (n a)} (hn : Counts s n)
    (hu : Writes s (fun a => coeffs (u a))) (hb : Writes s (fun a => coeffs (b a))) :
    Writes s (fun a => coeffs (add (u a) (b a))) := by
  apply Writes.digits hn
  exact plus (f := fun z : Rows n => u z.1 z.2) (g := fun z : Rows n => b z.1 z.2)
    (Tests.digit (f := fun z : Rows n => vectorCode _ (u z.1)) (hu.row n) (fun z : Rows n => z.2) (Counts.column s n))
    (Tests.digit (f := fun z : Rows n => vectorCode _ (b z.1)) (hb.row n) (fun z : Rows n => z.2) (Counts.column s n))

theorem read_low (hu : Writes s (fun a => coeffs (u a))) (hk : Counts s k) :
    Tests s (fun a => coefficientCode (lowerCoeff (u a) (k a))) := by
  refine (hu.bit hk).same fun a => ?_
  by_cases h : k a < n a
  · have he : k a < (coeffs (u a)).length := by simpa [coeffs] using h
    rw [List.getElem?_eq_getElem he,lowerCoeff,dite_eq_left h]
    simp only [coeffs,List.getElem_ofFn,Option.getD_some]
    rfl
  · have he : (coeffs (u a)).length ≤ k a := by simpa [coeffs] using Nat.le_of_not_gt h
    rw [List.getElem?_eq_none he,lowerCoeff,dite_eq_right h]
    rfl

theorem read_monic (hn : Counts s n) (hu : Writes s (fun a => coeffs (u a))) (hk : Counts s k) :
    Tests s (fun a => coefficientCode (encodedCoeff (u a) (k a))) := by
  refine ((read_low hu hk).or (hk.equal hn)).same fun a => ?_
  by_cases h : k a < n a
  · simp [encodedCoeff,lowerCoeff,h,h.ne]
  by_cases e : k a = n a <;> simp [encodedCoeff,lowerCoeff,h,e]
  rfl

private theorem parity (n : Nat) (f : Fin n → ZMod 2) :
    decide ((∑ i, if coefficientCode (f i) then 1 else 0 : Nat) % 2 = 1) =
      coefficientCode ((List.ofFn f).sum) := by
  have e : (∑ i, if coefficientCode (f i) then 1 else 0 : Nat) = (∑ i, (f i).val) :=
    Finset.sum_congr rfl fun i _ => (by decide : ∀ z : ZMod 2,
      (if coefficientCode z then 1 else 0 : Nat) = z.val) _
  have eq : (∑ i, f i) = ((∑ i, (f i).val : Nat) : ZMod 2) := by
    rw [Nat.cast_sum]
    simp
  rw [e,List.sum_ofFn,eq]
  change _ = (((_ : Nat) : ZMod 2).val == 1)
  rw [ZMod.val_natCast]
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,beq_iff_eq])

theorem sum_writer (hn : Counts s n) (f : ∀ a, Coefficients (n a))
    (hf : Tests (rowInput s n) (fun z : Rows n => coefficientCode (f z.1 z.2))) :
    Tests s (fun a => coefficientCode ((List.ofFn (f a)).sum)) := by
  have h := hn.filter (fun a i => coefficientCode (f a i)) hf
  exact ((h.mod (Counts.constant _ 2)).equal (Counts.constant _ 1)).same
    fun a => parity (n a) (f a)

end NPOracle.BinaryResidue.Uniform
