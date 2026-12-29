import Theoretical.Bounds.FixedPoint.GridBounds

/-! # Taking a common limit of the finite witnesses -/

noncomputable section
namespace BoundaryDomains.Bounds.Preference

open Finset
open scoped Classical

variable {I T : Type} {L : Type} [LinearOrder L] {u : I → T → L} {c : T → I}
  {X Y : Finset T} {C D : Finset I} {a b i j : I} {x y : T}
open Filter Topology
variable [Fintype I] {n : ℕ}

theorem simplex_point [Nonempty I] (F : (I → ℝ) → I → ℝ) (hF : Continuous F)
    (hp : ∀ x i, 0 ≤ F x i) (hs : ∀ x, ∑ i, F x i = 1) : ∃ x, F x = x := by
  choose z y hz ht hy using (fun n : ℕ => grid_witness (Nat.succ_pos n) F hp hs)
  obtain ⟨x,_,φ,hφ,hx⟩ := (isCompact_Icc (a:=(0 : I → ℝ)) (b:=1)).tendsto_subseq hz
  have htop : Tendsto (fun n => ((φ n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
  have h0 := htop.const_div_atTop (Fintype.card I:ℝ)
  have h1 : 1 ≤ ∑ i, x i := by
    have hz' : Tendsto (fun n => ∑ i, z (φ n) i) atTop (𝓝 (∑ i, x i)) :=
      tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp hx i)
    have ha := le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x:=(1:ℝ))).sub h0)
      hz' (fun n => ht (φ n))
    simpa only [sub_zero] using ha
  have he (i : I) : x i ≤ F x i := by
    have hd : Tendsto (fun n => y (φ n) i) atTop (𝓝 x) := by
      refine tendsto_pi_nhds.mpr fun j => ?_
      have hl := tendsto_pi_nhds.mp hx j
      have hu := hl.add h0
      rw [add_zero] at hu
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun n => ((hy (φ n) i).2 j).1)
        (fun n => ((hy (φ n) i).2 j).2)
    exact le_of_tendsto_of_tendsto' (tendsto_pi_nhds.mp hd i)
      (tendsto_pi_nhds.mp ((hF.tendsto x).comp hd) i) (fun n => (hy (φ n) i).1)
  refine ⟨x,funext fun i => le_antisymm ?_ (he i)⟩
  by_contra! h
  have hv := sum_lt_sum (s:=univ) (fun j _ => he j) ⟨i,mem_univ _,h⟩
  rw [hs] at hv
  exact h1.not_gt hv

end BoundaryDomains.Bounds.Preference
