import Theoretical.Inverse.Words.ChainBuild
import Statement.Inverse.Shortening.EquationData
import Theoretical.Inverse.Words.BundleLaws

/-! # A coefficient scales the tolerance and leaves each chain charged once -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

variable [Fintype I] (S : I → Term V)

theorem wordPrice_nonneg : 0 ≤ wordPrice S := by
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem chains_error [IndexOrder I] (hx : Feasible F X) (Y : Table (Bundle (chains S)) d) (ht : 0 ≤ t) :
    badCount (recorded S (joined X Y) - original S X) (wordPrice S*t) ≤
      defects (aggregate (chains S)) t (joined X Y) := by
  let A (i : I) :=
    (chains S i).output X (restrict (chains S) Y i) - wordValue X (S i).2
  let t' (i : I) : ℝ := ((S i).2.length:ℝ)*t
  have hn (i : I) : 0 ≤ t' i := by unfold t'; positivity
  have h (i : I) : badCount (A i) (t' i) ≤
      (chains S i).charge X (restrict (chains S) Y i) t :=
    chain_charge (S i).2 hx _ ht
  rw [bundle_charge,recorded,original,← Finset.sum_sub_distrib,wordPrice,Finset.sum_mul]
  simp only [← smul_sub,private_output,mul_assoc]
  refine (badCount_sum Finset.univ (fun i => ((S i).1:ℂ) • A i)
    (fun i => ‖((S i).1:ℂ)‖ * t' i) (fun i => mul_nonneg (norm_nonneg _) (hn i))).trans ?_
  exact Finset.sum_le_sum fun i _ => (badCount_scalar_le _ _ (hn i)).trans (h i)

theorem chains_exact [IndexOrder I] (hx : Feasible .complex X) :
    ∃ Y : Table (Bundle (chains S)) d, Feasible .complex Y ∧
      recorded S (joined X Y) = original S X ∧
      ∀ s : ℝ, 0 ≤ s → defects (aggregate (chains S)) s (joined X Y) = 0 := by
  choose Y hy hv he using fun i : I => chain_exact (S i).2 hx
  refine ⟨together (P := chains S) Y,together_feasible hy,?_,?_⟩
  · apply Finset.sum_congr rfl
    intro i _
    rw [private_output]
    exact congrArg (fun M : Square d => ((S i).1:ℂ) • M) (hv i)
  · intro s hs
    rw [bundle_charge]
    exact Finset.sum_eq_zero fun i _ => he i s hs

end BoundaryDomains.Short
