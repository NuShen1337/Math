import Statement.Inverse.EdgePhases.EdgeScale
import Paper.Foundations.GroupProgram.RowCompilation

/-! # Exact widths for multiplication and the quartic test -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Reader Program RankCost Short Compiler RootTable
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

theorem record_width {V : Type} (u v w : Atom V) :
    ∃ p : Row V, calibration p = 8 ∧ ∀ {m} (X : BoundaryDomains.Table V m),
      p.value X = eval X (Gate.record u v w).term := by
  let L := (Gate.record u v w).letters
  have ha (i : Fin L.length) : 0 < (L.get i).length :=
    (one_product (.record u v w) _ (List.get_mem L i)).1
  have hb : ∑ i : Fin L.length, (L.get i).length = 3 := by
    exact (sum_finite_list (fun l : List (Atom V) => l.length) L).symm.trans
      (by simp [L,Gate.letters])
  refine ⟨⟨_,by simp [L,Gate.letters],L.get,ha,hb.le.trans (by decide)⟩,?_,?_⟩
  · simp only [calibration,Step,Fintype.card_sigma,Fintype.card_fin,hb]
    rfl
  · intro m X
    rw [← row_identity]
    exact (sum_finite_list (signedProduct X) L).symm

theorem quartic_width (b n : ℕ) :
    ∃ p : Row (Register b n), calibration p = 30 ∧
      ∀ {m} (X : BoundaryDomains.Table (Register b n) m),
        p.value X = eval X (fiveTerms b n) := by
  let v : Fin 5 → Atom (Register b n) :=
    ![power b n 3,.neg (power b n 2),.neg (power b n 1),.neg (power b n 0),.one]
  refine ⟨⟨5,by decide,fun i => [v i],fun _ => by simp,by simp⟩,?_,?_⟩
  · simp [calibration,Step,Fintype.card_sigma]
  · intro m X
    change (∑ i : Fin 5, signedProduct X [v i]) = _
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,signedProduct,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,add_zero]
    rfl

theorem calibrated_rows (a b : ℕ) :
    ∃ p : Test a b 718 → Row (Register b 718),
      (∀ j, calibration (p j) = edgeWidth j) ∧
      ∀ j, ∀ {m} (X : BoundaryDomains.Table (Register b 718) m),
        (p j).value X = eval X (mainTests a b j) := by
  have aux (j : Test a b 718) : ∃ p : Row (Register b 718), calibration p = edgeWidth j ∧
      ∀ {m} (X : BoundaryDomains.Table (Register b 718) m),
        p.value X = eval X (mainTests a b j) := by
    rcases j with ⟨_,i,g,h⟩ | ⟨i,k⟩ | k | ⟨⟩
    · exact record_width (item b 718 i (g*h)) (item b 718 i g) (item b 718 i h)
    · exact record_width (partialName 718 (mainWord Order) i k.val)
        (nameRoot b 718 (atLetter (mainWord Order) k.val))
        (partialName 718 (mainWord Order) i (k.val+1))
    · exact record_width (power b 718 k.succ) (power b 718 k.castSucc) (power b 718 0)
    · exact quartic_width _ _
  choose p h₁ h₂ using aux
  exact ⟨p,h₁,h₂⟩

end BoundaryDomains.Phase
