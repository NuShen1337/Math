import Theoretical.Bounds.WorstCase.Enlargement

/-! # A two-point input also covers cardinalities below the first simplex test -/

noncomputable section
namespace BoundaryDomains.Bounds.Worst

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W K : Type} [RCLike K] {n k p d m s Δ R : ℕ} {Φ ε : ℝ} {r : V → ℕ}

theorem two_points (hn : 2 ≤ n) (hs : 2 ≤ s) (hΔ : 1 ≤ Δ) (hΦ : 1 < Φ) (he : 0 ≤ ε) :
    ∃ m ∈ metricValues s Δ n Φ ε, 1 ≤ (m:ℝ) := by
  let A : Test (Fin 2) s Δ :=
    ⟨fun i => univ.erase i,fun _ => univ,fun _ _ => true,fun i => notMem_erase _ _,
      fun i j h => mem_erase.mpr ⟨(mem_erase.mp h).1.symm,mem_univ _⟩,
      fun _ _ => rfl,fun i => by simpa using hΔ,fun _ => mem_univ _,fun _ => by simpa using hs,
      fun _ _ _ _ => rfl⟩
  let X := fun i : Fin 2 => withColor (0 : Block ℝ 0 1) i 2
  have hp : 1 ≤ Φ^2 := by nlinarith
  have hx (u v : Fin 2) (hn : u ≠ v) : energy (X u - X v) = 1 := by
    simp [X,withColor_energy _ _ _ _ (by norm_num : (0:ℝ) ≤ 2),hn,energy_zero]
  have hr (v) : 1 ≤ energy (X v)+1/2 ∧ energy (X v)+1/2 ≤ Φ^2 := by
    have hr' : energy (X v) = 1/2 := by
      unfold X energy
      rw [withColor_pair _ _ _ _ (by norm_num : (0:ℝ) ≤ 2)]
      norm_num [pair]
    rw [hr']
    constructor <;> linarith
  have hX : Aspect X Φ := fun u v hu => by rw [hx _ _ hu]; exact ⟨le_rfl,hp⟩
  obtain ⟨m,hm,hc⟩ := metric_enlargement (n := n) A X hX hr hΦ (by simpa using hn) (by omega) he
  obtain ⟨Y,hY⟩ := metric_attained A X he
  have ht := (hY 0 1 (by change (1 : Fin 2) ∈ univ.erase 0; decide)).2.1
  rw [hx 0 1 (by decide)] at ht
  have hm' : 1 ≤ m := by
    by_contra! h
    have hq : metricCost A X ε = 0 := by omega
    have hy : Y 0 - Y 1 = 0 := by
      ext i
      exact (Nat.not_lt_zero i.val (lt_of_lt_of_eq i.isLt hq)).elim
    rw [(energy_zero _).mpr hy] at ht
    norm_num at ht
  exact ⟨m,hm,by exact_mod_cast hm'⟩

end BoundaryDomains.Bounds.Worst
