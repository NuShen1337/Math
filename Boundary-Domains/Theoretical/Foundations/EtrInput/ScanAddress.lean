import Statement.Foundations.EtrInput.NamesToIndices

/-! # A bounded count for the first matching variable name -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

open Finset

theorem address_count (p : Rows) (u : Bits) :
    (∑ i ∈ range (3*p.length), if ∀ j ≤ i, slot p j ≠ u then 1 else 0) =
    (address p u).val := by
  have he : (range (3*p.length)).filter (fun i => ∀ j ≤ i, slot p j ≠ u) =
      range (address p u).val := by
    ext i
    simp only [mem_filter,mem_range,address]
    split
    · rename_i h
      have hf := Nat.find_spec h
      constructor
      · rintro ⟨_,hn⟩
        exact lt_of_not_ge (fun hi => hn _ hi hf.2)
      · intro hi
        exact ⟨hi.trans hf.1,fun j hj he =>
          Nat.find_min h (hj.trans_lt hi) ⟨hj.trans_lt (hi.trans hf.1),he⟩⟩
    · rename_i h
      exact ⟨And.left,fun hi => ⟨hi,fun j hj he => h ⟨j,hj.trans_lt hi,he⟩⟩⟩
  rw [← sum_filter,he,sum_const,card_range,smul_eq_mul,mul_one]

theorem known_slot (p : Rows) {j : ℕ} (hj : j < 3*p.length) :
    slot p (address p (slot p j)).val = slot p j := by
  have he : ∃ i < 3*p.length, slot p i = slot p j := ⟨j,hj,rfl⟩
  rw [address,dite_eq_left he]
  exact (Nat.find_spec he).2

theorem field_slot (p : Rows) (i : Fin p.length) {j : ℕ} (hj : j < 3) :
    slot p (3*i.val+j) = field (p.get i) j := by
  have hd : (3*i.val+j)/3 = i.val := by omega
  have hm : (3*i.val+j)%3 = j := by omega
  have hl : (3*i.val+j)/3 < p.length := hd.trans_lt i.isLt
  rw [slot,dite_eq_left hl,hm]
  congr 1
  exact congrArg (List.get p) (Fin.ext hd)

theorem restore_field (p : Rows) (i : Fin p.length) {j : ℕ} (hj : j < 3) :
    slot p (address p (field (p.get i) j)).val = field (p.get i) j := by
  rw [← field_slot p i hj]
  exact known_slot p (by omega)

end BoundaryDomains.EtrInput
