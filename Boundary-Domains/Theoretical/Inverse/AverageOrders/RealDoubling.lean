import Statement.Inverse.AverageOrders.DoubleData
import Theoretical.Inverse.Forms.RepeatMap
import Theoretical.Foundations.Coefficients.Realification
import Theoretical.Inverse.Averages.TwoPhases

/-! # Realification in exactly the order of the two-fold repetition -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix
open scoped Matrix.Norms.L2Operator Classical Matrix ComplexOrder ComplexConjugate

variable {d k m n : ℕ} {F : Coeff} {c : ℚ}

open RealBlocks Complex

theorem two_real_entry (X : Square m) (i j : Fin m) (s t : Fin 2) :
    twoReal X (finProdFinEquiv (i,s)) (finProdFinEquiv (j,t)) =
      doubled X ((sideIndex m).symm (i,s)) ((sideIndex m).symm (j,t)) := by
  change reindex (doubleIndex m) (doubleIndex m)
    (reindex finSumFinEquiv finSumFinEquiv (doubled X)) _ _ = _
  simp only [doubleIndex,reindex_apply,submatrix_apply,Equiv.symm_trans_apply,
    Equiv.symm_symm,Equiv.symm_apply_apply]

theorem two_real_field (X : Square m) (x y : Fin (m*2)) :
    Coeff.real.admits (twoReal X x y) := by
  obtain ⟨⟨i,s⟩,rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j,t⟩,rfl⟩ := finProdFinEquiv.surjective y
  rw [two_real_entry]
  fin_cases s <;> fin_cases t <;> simp [sideIndex,Coeff.admits,doubled,rePart,imPart]

theorem two_real_repeat {X : Square m} (h : ∀ i j, Coeff.real.admits (X i j)) :
    twoReal X = repeatMap 2 X := by
  ext x y
  obtain ⟨⟨i,s⟩,rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j,t⟩,rfl⟩ := finProdFinEquiv.surjective y
  have hi : (X i j).im = 0 := h i j
  have hr : ((X i j).re:ℂ) = X i j := conj_eq_iff_re.mp (conj_eq_iff_im.mpr hi)
  rw [two_real_entry,repeat_entry]
  fin_cases s <;> fin_cases t <;> simp [sideIndex,doubled,rePart,imPart,hi,hr]

theorem two_real_unitary (U : unitary (Square m)) :
    twoReal U.val ∈ unitary (Square (m*2)) := by
  suffices (twoReal U.val)ᴴ * twoReal U.val = 1 from ⟨this,mul_eq_one_comm.mp this⟩
  have hh : twoReal (1 : Square m) = 1 := by
    rw [two_real_repeat (Alignment.identity_field .real),repeat_one]
  unfold twoReal at *
  rw [conjTranspose_reindex,reindex_apply,reindex_apply,submatrix_mul_equiv,← realify_star,
    ← realify_mul,show U.valᴴ*U.val = 1 from U.property.1]
  exact hh

theorem real_average : AverageOrder .real 2 := by
  intro m _ C hf hn
  obtain ⟨U,V,he⟩ := Program.two_phases hn
  refine ⟨⟨_,two_real_unitary U⟩,⟨_,two_real_unitary V⟩,two_real_field _,two_real_field _,?_⟩
  have hx : twoReal (U.val + V.val) = twoReal U.val + twoReal V.val := by
    rw [twoReal,map_add]
    rfl
  rw [two_smul] at he
  change twoReal U.val + twoReal V.val = _
  rw [← hx,he,two_smul,← two_real_repeat hf,twoReal,map_add]
  rfl

end BoundaryDomains.Factor
