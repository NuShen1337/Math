import Theoretical.Compiler.CompilerTape
import MathlibImports

/-!
# Inverse rank of the original tag-selection permutation

These results concern `CompilerTape.tagPermutation` itself.  Its inverse is
the number of strictly smaller tag/index keys, including when tags collide.
The tape specialization uses the original `tagWordOffset` word parser.
-/

namespace NuSeal.Compiler

/-- Strict comparison of the numeric keys is lexicographic tag/index order. -/
theorem tagKey_lt_iff {n : Nat} (tags : Fin n → Nat) (i j : Fin n) :
    tagKey tags i < tagKey tags j ↔
      tags i < tags j ∨ (tags i = tags j ∧ i.val < j.val) := by
  rw [lt_iff_le_not_ge, tagKey_le_iff, tagKey_le_iff]
  omega

/-- The original permutation reads the corresponding position of the actual
selection-sort list. -/
theorem tagPermutation_apply_get {n : Nat} (tags : Fin n → Nat) (i : Fin n) :
    tagPermutation tags i =
      (tagSelection tags).get (Fin.cast (tagSelection_length tags).symm i) := by
  rfl

/-- The keys output by the original selection-sort permutation strictly
increase, with no distinct-tag assumption. -/
theorem tagPermutation_key_strictMono {n : Nat} (tags : Fin n → Nat) :
    StrictMono (fun i => tagKey tags (tagPermutation tags i)) := by
  intro i j hij
  have hle : tagKey tags (tagPermutation tags i) ≤
      tagKey tags (tagPermutation tags j) := by
    rw [tagPermutation_apply_get, tagPermutation_apply_get]
    apply (tagSelection_key_sorted tags).rel_get_of_lt
    exact hij
  apply lt_of_le_of_ne hle
  intro heq
  have hij' := (tagPermutation tags).injective ((tagKey_injective tags) heq)
  exact (ne_of_lt hij) hij'

/-- A key comparison in output order is exactly a comparison of positions. -/
theorem tagPermutation_key_lt_iff {n : Nat} (tags : Fin n → Nat) (i j : Fin n) :
    tagKey tags (tagPermutation tags i) < tagKey tags (tagPermutation tags j) ↔
      i < j :=
  (tagPermutation_key_strictMono tags).lt_iff_lt

/-- The inverse of the original permutation is its strict lower-key rank. -/
theorem tagPermutation_symm_val_eq_rank {n : Nat} (tags : Fin n → Nat) (i : Fin n) :
    ((tagPermutation tags).symm i).val =
      (Finset.univ.filter fun j => tagKey tags j < tagKey tags i).card := by
  calc
    ((tagPermutation tags).symm i).val =
        (Finset.Iio ((tagPermutation tags).symm i)).card := (Fin.card_Iio _).symm
    _ = (Finset.univ.filter fun j => tagKey tags j < tagKey tags i).card := by
      apply Finset.card_bij (fun j _ => tagPermutation tags j)
      · intro j hj
        simp only [Finset.mem_Iio] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa only [Equiv.apply_symm_apply] using (tagPermutation_key_strictMono tags) hj
      · intro j hj k hk heq
        exact (tagPermutation tags).injective heq
      · intro j hj
        refine ⟨(tagPermutation tags).symm j, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_Iio]
          apply (tagPermutation_key_lt_iff tags _ _).mp
          simpa only [Equiv.apply_symm_apply] using hj
        · exact (tagPermutation tags).apply_symm_apply j

/-- Rank expressed directly as tag comparison with original-index tie-breaking. -/
theorem tagPermutation_symm_val_eq_lex_rank {n : Nat} (tags : Fin n → Nat) (i : Fin n) :
    ((tagPermutation tags).symm i).val =
      (Finset.univ.filter fun j =>
        tags j < tags i ∨ (tags j = tags i ∧ j.val < i.val)).card := by
  simp only [tagPermutation_symm_val_eq_rank, tagKey_lt_iff]

/-- The exact original public-tape permutation has the same inverse-rank
description, using its actual tag-word offsets and zero-padded word parser. -/
theorem tapePermutation_symm_val_eq_rank (bits : List Bool)
    (a b rows columns wordWidth tagWidth : Nat) (i : Fin columns) :
    ((tapePermutation bits a b rows columns wordWidth tagWidth).symm i).val =
      (Finset.univ.filter fun j =>
        tagKey (fun k : Fin columns => readWord bits
          (tagWordOffset a b rows wordWidth tagWidth k.val) tagWidth) j <
        tagKey (fun k : Fin columns => readWord bits
          (tagWordOffset a b rows wordWidth tagWidth k.val) tagWidth) i).card :=
  tagPermutation_symm_val_eq_rank _ i

/-- Tape ranks in the comparison form used by a tag comparator circuit. -/
theorem tapePermutation_symm_val_eq_lex_rank (bits : List Bool)
    (a b rows columns wordWidth tagWidth : Nat) (i : Fin columns) :
    ((tapePermutation bits a b rows columns wordWidth tagWidth).symm i).val =
      (Finset.univ.filter fun j : Fin columns =>
        readWord bits (tagWordOffset a b rows wordWidth tagWidth j.val) tagWidth <
          readWord bits (tagWordOffset a b rows wordWidth tagWidth i.val) tagWidth ∨
        (readWord bits (tagWordOffset a b rows wordWidth tagWidth j.val) tagWidth =
          readWord bits (tagWordOffset a b rows wordWidth tagWidth i.val) tagWidth ∧
          j.val < i.val)).card :=
  tagPermutation_symm_val_eq_lex_rank _ i

end NuSeal.Compiler
