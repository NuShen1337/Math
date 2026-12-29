import Theoretical.Foundations.LongProgram.OriginalEvaluation

/-! # Recovering the two different test multiplicities before introducing any auxiliary registers -/

noncomputable section
namespace BoundaryDomains.RootTable

open Forms LocalRepair RankCost Matrix Program Short Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

variable {X : BoundaryDomains.Table OriginalVar d}

theorem original_difference (X : BoundaryDomains.Table OriginalVar d) (u v : Expr OriginalVar) :
    eval X (originalDiff u v) = eval X u - eval X v := by
  simp [originalDiff,eval,sub_eq_add_neg]

theorem original_numerator (a b : ℕ) (hx : Feasible F X) :
    let h : Feasible F (fun i : Register b 718 => X (originalPort i)) := fun _ => hx _
    numerator (originalTests a b) 0 X =
      expense a b (readTable h 0) (readTable h 1) (readTable h 2) (mainWord Order) (X none) := by
  intro h
  let Y : BoundaryDomains.Table (Register b 718) d := fun i => X (originalPort i)
  have hm (i : Fin 3) (g : K) : entry Y i g =
      (tableAt (readTable h 0) (readTable h 1) (readTable h 2) i g).val := by
    rw [at_read,read_entry]
  have hr := rename_gate (Y := X) (X := Y) originalPort (fun i => rfl)
  have hw := original_word_read b 718 hx (mainWord Order)
  dsimp only at hw
  rw [numerator,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type,originalTests,badCount_at_zero,Fintype.card_unit,one_mul,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,original_difference,
    eval,original_quartic_eval,hr,hw,expense,wordError,← multiplication_bill hm,tableBill]
  exact (add_assoc _ _ _).symm

theorem original_back {Y : BoundaryDomains.Table (Register b 718) d} (hy : Feasible F Y) (i : Fin 3) :
    let h : Feasible F (fun j : Register b 718 => Y (originalChoice b 718 (originalPort j))) := fun _ => hy _
    readTable h i = readTable hy i := by
  intro h
  funext g
  by_cases hg : g = 1
  · rw [hg,read_identity,read_identity]
  rw [readTable,dite_eq_right hg,readTable,dite_eq_right hg]
  rfl

theorem original_recovery (a : ℕ) (hw : (mainWord Order).length = 718+2) {Y : BoundaryDomains.Table (Register b 718) d}
    (hy : Feasible F Y) :
    numerator (originalTests a b) 0 (Y ∘ originalChoice b 718) ≤
      numerator (mainTests a b) 0 Y := by
  have h : Feasible F (Y ∘ originalChoice b 718) := fun j => hy _
  have he := original_numerator a b h
  dsimp only [Function.comp_apply] at he
  rw [original_back hy,original_back hy,original_back hy] at he
  rw [he]
  exact recovery_loss a hw hy

end BoundaryDomains.RootTable
