import Theoretical.Bounds.CompleteSmith.OrderedPivots
import Paper.Bounds.LocalSmith.SmithChanges

/-! # Local Smith changes of basis and both costs in the same ordered coordinates -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical Matrix
variable {d r p n : ℕ} {A : Block ℤ r d} {B : Block ℤ d r} {T : Block ℚ d d}

theorem depths_unchanged (k : Fin r → ℤ) (hr : r ≤ d) :
    univ.sup (depth ∘ extendExponents d k) = univ.sup (fun i => (-k i).toNat) ∧
      (∑ i, depth (extendExponents d k i)) = ∑ i, (-k i).toNat := by
  constructor
  · apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      by_cases hi : i.val < r
      · simpa only [Function.comp_apply,extendExponents,dite_eq_left hi,depth] using
          Finset.le_sup (f := fun i => (-k i).toNat) (mem_univ ⟨i.val,hi⟩)
      simp [extendExponents,hi,depth]
    refine Finset.sup_le fun i _ => ?_
    simpa [extendExponents,i.isLt,depth] using
      Finset.le_sup (f := depth ∘ extendExponents d k) (mem_univ (Fin.castLE hr i))
  symm
  refine Fintype.sum_of_injective _ (Fin.castLE_injective hr) _ _ ?_ ?_
  · intro i h
    have hi : ¬ i.val < r := fun hv => h ⟨⟨i.val,hv⟩,rfl⟩
    simp [extendExponents,hi,depth]
  intro i
  simp [extendExponents,i.isLt,depth]

theorem local_smith (T : Block ℚ d d) (p : ℕ) [Fact p.Prime] :
    ∃ r, r = T.rank ∧ r ≤ d ∧ ∃ k : Fin r → ℤ, Monotone k ∧
      ∃ U V : (Block ℤ_[p] d d)ˣ,
        U.val.map PadicInt.Coe.ringHom * T.map (Rat.castHom ℚ_[p]) *
          V.val.map PadicInt.Coe.ringHom = diagonal (localPower p ∘ extendExponents d k) ∧
        T.den.factorization p = univ.sup (fun i => (-k i).toNat) ∧
        (inputs T p).index = p^(∑ i, (-k i).toNat) ∧ length T p = ∑ i, (-k i).toNat := by
  obtain ⟨r,⟨D⟩⟩ := integral_factors T.num
  obtain ⟨hr,k,hk,U,V,h⟩ := sorted_changes p D
  refine ⟨r,factor_count D,hr,k,hk,U,V,h,?_⟩
  obtain ⟨hm,hs⟩ := depths_unchanged k hr
  simpa only [hm,hs] using smith_changes T U V _ h

end BoundaryDomains.Bounds.LocalIndex
