import Theoretical.Foundations.Correction.ReaderSlots
import Paper.Inverse.Repair.AxisRanks
import Theoretical.Inverse.LocalEstimates.Comparisons

/-! # A repaired reader transfers an explicit rank error to both original axes -/

noncomputable section
namespace BoundaryDomains.Correction

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k d n s : ℕ} {I : Type} {F : Coeff} {z : ℝ}

open Compiler Gauge

theorem reader_balance {T : Table Vertex d} (h : Fits F edge z T)
    (hz : 0 ≤ z) (ht : 25670*z < 1) (c : ℕ)
    (hl : ∀ p, d - totalRank (T ∘ block p) ≤ c) :
    |((T (selected false)).rank:ℝ) - (T (selected true)).rank| ≤ 25712*c := by
  let a := localAllowance .split d z hz c
  have hc (p) : Covers a d z (d - totalRank (T ∘ block p)) :=
    ⟨le_rfl,by simpa only [a,localAllowance,Nat.cast_le] using hl p⟩
  let e := Equiv.ofBijective _ (place_bijective basePair)
  choose W hw hf he using fun p =>
    (reindex_repair e.symm (slot_fits h p) (by linarith : 10*z < 1)).2
  have hn (s i) : Near a 21 (W s i) (T (block s i)) := he s a (hc s) i
  have hr : Related a W := by
    constructor
    · intro s
      exact active_full _ (hw s) ((hw s).full_iff.mpr (hf s))
    · intro s t i
      exact (hn s (.inr i)).trans (hn t (.inr i)).rev
    · intro b hb s t u
      let i := position b.left s t
      let j := position b.right (!s) u
      have hh := (hn b.row (.inl i)).mul (hn b.column (.inl j))
        ((hw b.column).proj _).norm_le_one (h.proj _).norm_le_one
      exact hh.trans ((hc b.row).edge (h.edge _ _ (.inr ⟨b,hb,s,t,u,rfl,rfl⟩)))
  have hm : Permits a 25670 := fun _ => by norm_num [a,localAllowance]; exact ht
  have hd : Permits a 21 := fun _ => by norm_num [a,localAllowance]; linarith
  have hu (b : Bool) : |((firstAxis W b).rank:ℝ) - (T (selected b)).rank| ≤ a.charge 21 :=
    (hn .r₁ (.inl (b,false))).rank_bound ((hw .r₁).proj _) (h.proj _) hd
  have h₁ := abs_le.mp (hu false)
  have h₂ := abs_le.mp (hu true)
  have h₃ := abs_le.mp (hr.rank_error hm)
  norm_num [a,localAllowance,Allowance.charge] at h₁ h₂ h₃
  rw [abs_le]
  constructor <;> linarith

theorem balance {P : Table (Site k) d} (h : Fits F tests z P)
    (hz : 0 ≤ z) (ht : 25670*z < 1) (j : Fin (k+1)) :
    ((P (.inl j)).rank:ℝ) ≤ (P (.inl 0)).rank + 25712 * lost P := by
  refine Fin.cases (by simp) (fun i => ?_) j
  have hu := reader_balance (arm_fits h i) hz ht _ (loss_le P i)
  rw [Function.comp_apply,Function.comp_apply,first,second] at hu
  linarith [(abs_le.mp hu).1]

end BoundaryDomains.Correction
