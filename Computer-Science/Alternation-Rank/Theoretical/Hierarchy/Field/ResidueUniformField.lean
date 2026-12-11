import Theoretical.Hierarchy.Field.ResidueUniformFactor
import Theoretical.Hierarchy.Field.ConstructedResidueChecker

namespace NPOracle.BinaryResidue.Uniform

open BinaryIrreducible BitEmit

open LocalArithmetization.BinarySumCheckField

variable {A : Type} {s : A → List Bool} {r d : A → Nat}

private theorem bit_width (m : Nat) : Nat.clog 2 (m+1) = m.size := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    exact Nat.lt_size_self _
  · rw [Nat.size_le]
    exact Nat.le_pow_clog (by decide : 1 < 2) (m+1)

private theorem cap (m : Nat) : 2^m.size ≤ 2*(m+1) := by
  cases h : m.size with
  | zero => simp; omega
  | succ k =>
    have e : k < m.size := by omega
    have b := Nat.lt_size.mp e
    rw [pow_succ]
    omega

theorem field_size (hr : Counts s r) (hd : Counts s d) :
    Counts s (fun a => width (r a) (d a)) ∧ Counts s (fun a => 2^width (r a) (d a)) := by
  have ht := ((((Counts.constant s 4).mul hr).mul hd).add hd).add (Counts.constant _ 1)
  have hu := ht.add (Counts.constant _ 1)
  have h : Counts s (fun a => width (r a) (d a)) := hu.clog.same fun a => bit_width _
  exact ⟨h,h.binaryPower ((Counts.constant _ 2).mul hu) (fun _ => cap _)⟩

theorem point_eq (rounds degree : Nat) (i : Fin (degree+1)) :
    selectNonzeroNodes (width rounds degree) degree i =
      entry (width rounds degree) (i.val+1) := by
  have hi : i.val+1 < 2^width rounds degree := by
    have h : target rounds degree < 2^width rounds degree := Nat.lt_size_self _
    unfold target at h
    omega
  rw [selectNonzeroNodes,order,List.getElem?_tail,List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using hi),List.getElem_range]
  rfl

/-- One finite machine emits the actual chosen modulus followed by the
nonzero interpolation points in order. The input can be any encoding
from which the two size parameters can be written in unary. -/
theorem field_writer (hr : Counts s r) (hd : Counts s d) :
    Writes s (fun a => ((checkerModulus (r a) (d a)).map coeffs).getD [] ++
      (List.finRange (d a + 1)).flatMap (fun i =>
        coeffs (selectNonzeroNodes (width (r a) (d a)) (d a) i))) := by
  obtain ⟨hh,size⟩ := field_size hr hd
  let n := fun a => d a+1
  have i := (Counts.column s n).add (Counts.constant _ 1)
  have point := entry_writer (hh.row n) (size.row n) i
  apply Writes.append (choose_modulus hh size)
  apply Writes.rows (hd.add (Counts.constant _ 1))
  exact point.eq fun z => by rw [point_eq]

end NPOracle.BinaryResidue.Uniform
