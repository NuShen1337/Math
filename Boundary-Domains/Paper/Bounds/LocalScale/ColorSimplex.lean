import Paper.Bounds.LocalMaps.LocalEstimate
import Theoretical.Bounds.Distances.ColorEnergy

/-! # Greedy coloring gives exact tested lengths at unit aspect -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Matrix Finset Real
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type} [Fintype V] {d m Δ s : ℕ} {Φ ε η : ℝ} {G : Worst.Test V s Δ}
  {X : V → Block ℝ d 1}

theorem equilateral (hx : Worst.Aspect X 1) (G : Worst.Test V s Δ) :
    ∃ Y : V → Block ℝ (Δ+1) 1, Worst.MetricFits G X Y 0 := by
  let D := fun u => insert u (G.adj u)
  have hc : Covers D (labelPairs G) := by
    refine ⟨fun u => mem_insert_self _ _,fun e he => ?_⟩
    have ha := label_adj.mp he
    exact ⟨mem_insert_of_mem (G.symmetric _ _ ha),mem_insert_of_mem ha⟩
  have hd (u : V) : (D u).card ≤ 1+Δ := by
    unfold D
    have := G.degree u
    have := card_insert_le u (G.adj u)
    omega
  obtain ⟨c,hc⟩ := group_colors hc hd
  suffices ∃ Y : V → Block ℝ (0+(Δ+1)) 1, Worst.MetricFits G X Y 0 by
    rw [Nat.zero_add] at this
    exact this
  refine ⟨fun u => withColor (0:Block ℝ 0 1) (c u) 2,?_⟩
  intro u v hv
  have hu : u ≠ v := fun h => G.loopless u (h.symm ▸ hv)
  have hne : c u ≠ c v := hc (u,v) (label_adj.mpr hv) hu
  have he : energy (X u-X v) = 1 :=
    le_antisymm ((hx u v hu).2.trans_eq (by norm_num)) (hx u v hu).1
  rw [withColor_energy _ _ _ _ (by norm_num : (0:ℝ) ≤ 2),he]
  norm_num [hne,energy,pair]

end BoundaryDomains.Bounds.Local
