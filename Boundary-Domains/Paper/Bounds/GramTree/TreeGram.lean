import Theoretical.Bounds.GramTree.PaddedBag
import Theoretical.Bounds.GramTree.RankBag
import Paper.Bounds.GramTree.OneBag
import Paper.Bounds.Frames.Separator

/-! # A common height for a tree of Gram matrices -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

variable {ι : Type} {s : ℕ → Finset ι} {M : ℕ → Matrix ι ι ℂ} {I : Finset ι}

theorem common_rows (meyer : MeyerDiagonal) (h : Compatible F s M n)
    (hd : height s M n + extra F ≤ d) : d ∈ rows F s M n := by
  have hb : ∀ j < n, ∃ B : Matrix (Fin d) ι ℂ, Entries F B ∧
      ∀ i ∈ s j, ∀ l ∈ s j, (Bᴴ*B) i l = M j i l := by
    intro j hj
    have hm : (principal (s j) (M j)).rank ≤ height s M n :=
      Finset.le_sup (f := fun i => (principal (s i) (M i)).rank) (Finset.mem_range.mpr hj)
    obtain ⟨Z,hz,hg⟩ := one_bag meyer (h.positive j hj) (h.field j hj)
      ((Nat.add_le_add_right hm _).trans hd)
    exact pad_factor hz hg
  choose! B hf hg using hb
  have hp : ∀ j < n, 0 < j → ∃ p < j,
      (∀ i ∈ s j, (∃ k < j, i ∈ s k) → i ∈ s p) ∧
      (∀ i ∈ s j, i ∈ s p → ∀ l ∈ s j, l ∈ s p →
        ((B p)ᴴ*B p) i l = ((B j)ᴴ*B j) i l) := by
    intro j hj hpos
    obtain ⟨p,hp,hsub,hsep⟩ := h.parent j hj hpos
    refine ⟨p,hp,hsub,fun i hi hip l hl hlp => ?_⟩
    rw [hg p (hp.trans hj) i hip l hlp,hg j hj i hi l hl,hsep i hi hip l hl hlp]
  obtain ⟨Z,hz,hc⟩ := glue_factors (F:=F) s B n hf hp
  exact ⟨Z,hz,fun j hj i hi l hl => (hc j hj i hi l hl).trans (hg j hj i hi l hl)⟩

theorem tree_gram (meyer : MeyerDiagonal) (h : Compatible F s M n) :
    ∃ d, IsLeast (rows F s M n) d ∧ height s M n ≤ d ∧ d ≤ height s M n + extra F := by
  have hmem := common_rows meyer h (le_refl _)
  have hn : ∃ m, m ∈ rows F s M n := ⟨_,hmem⟩
  exact ⟨Nat.find hn,⟨Nat.find_spec hn,fun _ hm => Nat.find_min' hn hm⟩,
    rank_bag (Nat.find_spec hn),Nat.find_min' hn hmem⟩

end BoundaryDomains.Bounds.Bag
