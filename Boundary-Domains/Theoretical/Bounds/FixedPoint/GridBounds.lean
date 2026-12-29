import Theoretical.Bounds.FixedPoint.CountingGrid

/-! # Vanishing error and witnesses for every coordinate -/

noncomputable section
namespace BoundaryDomains.Bounds.Preference

open Finset
open scoped Classical

variable {I T : Type} {L : Type} [LinearOrder L] {u : I → T → L} {c : T → I}
  {X Y : Finset T} {C D : Finset I} {a b i j : I} {x y : T}
open Filter Topology
variable [Fintype I] {n : ℕ}

theorem grid_coloring [Nonempty I] (hn : 0 < n) (F : (I → ℝ) → I → ℝ)
    (hF : ∀ x, ∑ i, F x i = 1) (x : Mesh I n) : ∃ i, point x i ≤ F (point x) i := by
  by_contra! h
  have ht := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => h i)
  unfold point at ht
  rw [hF,← Finset.sum_div,← Nat.cast_sum] at ht
  have hle : (((∑ i, (x.val i).val) : ℕ):ℝ) ≤ n := by exact_mod_cast x.property
  exact (not_lt_of_ge ((div_le_one (by positivity : 0 < (n:ℝ))).mpr hle)) ht

theorem grid_witness [Nonempty I] (hn : 0 < n) (F : (I → ℝ) → I → ℝ)
    (hp : ∀ x i, 0 ≤ F x i) (hs : ∀ x, ∑ i, F x i = 1) :
    ∃ (z : I → ℝ) (y : I → I → ℝ), z ∈ Set.Icc 0 1 ∧
      1-Fintype.card I/(n:ℝ) ≤ ∑ i, z i ∧
      ∀ i, y i i ≤ F (y i) i ∧ ∀ j,
        z j ≤ y i j ∧ y i j ≤ z j+Fintype.card I/(n:ℝ) := by
  choose c hc using grid_coloring hn F hs
  obtain ⟨X,f,⟨o,ho⟩,hi,ht,hx⟩ := grid_floor n c
  let z := fun i => (f i:ℝ)/n
  have hpos : (0:ℝ) < n := by positivity
  have hy (i : I) : ∃ v : I → ℝ, v i ≤ F v i ∧
      ∀ j, z j ≤ v j ∧ v j ≤ z j+Fintype.card I/(n:ℝ) := by
    by_cases hz : f i = 0
    · refine ⟨z,?_,fun j => ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩⟩
      simpa [z,hz] using hp z i
    obtain ⟨x,hx',hxi⟩ := hi i (Nat.pos_of_ne_zero hz)
    refine ⟨point x,by simpa only [hxi] using hc x,fun j => ?_⟩
    have he := single_le_sum (f:=fun j => (x.val j).val - f j)
      (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [Finset.sum_tsub_distrib univ (fun j _ => hx x hx' j)] at he
    have hj : (x.val j).val ≤ f j + Fintype.card I := by
      have := x.property
      omega
    unfold z point
    rw [← add_div]
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hx x hx' j) hpos.le,
      div_le_div_of_nonneg_right (by exact_mod_cast hj) hpos.le⟩
  choose y hY using hy
  refine ⟨z,y,⟨fun i => ?_,fun i => ?_⟩,?_,hY⟩
  · exact div_nonneg (Nat.cast_nonneg _) hpos.le
  · exact (div_le_one hpos).mpr (by exact_mod_cast (hx o ho i).trans (Nat.le_of_lt_succ (o.val i).isLt))
  unfold z
  rw [← Finset.sum_div,← Nat.cast_sum,sub_le_iff_le_add,← add_div,one_le_div hpos]
  exact_mod_cast ht.le

end BoundaryDomains.Bounds.Preference
