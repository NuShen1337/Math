import Statement.Bounds.SixCounts.SixPairs
import Theoretical.Bounds.Weights.GramLower
import Theoretical.Bounds.ExactTests.TestCount

/-! # Recovering the hard and identity targets from the six oriented tests -/

noncomputable section
namespace BoundaryDomains.Bounds.Sparse

open Matrix Finset Module
open scoped Matrix Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {r d m : ℕ}

theorem six_edge_count : sixEdges.card = 6 := by
  decide

theorem six_input (K : Type) [RCLike K] (r : ℕ) : Ortho (sixFrame K r) := by
  intro u
  simp [sixFrame,standardFrame_cross]

theorem six_direction {Y : Frames K m (fun _ : SixPort => r)}
    (h : ∀ e ∈ sixEdges, cross Y e = cross (sixFrame K r) e)
    (u v : SixPort) (he : (u,v) ∈ sixEdges ∨ (v,u) ∈ sixEdges) :
    (Y u)ᴴ * Y v = if u.val.1 = v.val.1 then 1 else 0 := by
  have ht : (Y u)ᴴ * Y v = (sixFrame K r u)ᴴ * sixFrame K r v := by
    rcases he with h₁|h₂
    · exact h _ h₁
    · have he' := congrArg Matrix.conjTranspose (h _ h₂)
      simpa only [cross,conjTranspose_mul,conjTranspose_conjTranspose] using he'
  exact ht.trans (standardFrame_cross K r _ _)

theorem six_hard {Y : Frames K m (fun _ : SixPort => r)}
    (h : ∀ e ∈ sixEdges, cross Y e = cross (sixFrame K r) e)
    (i j : Fin 3) (hij : i ≠ j) :
    (readSix Y i j)ᴴ * readSix Y j i = 0 := by
  have he : (portAt i j hij,portAt j i hij.symm) ∈ sixEdges ∨
      (portAt j i hij.symm,portAt i j hij) ∈ sixEdges := by
    rcases lt_or_gt_of_ne hij with hl|hl
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,Or.inl ⟨hl,rfl⟩⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _,Or.inl ⟨hl,rfl⟩⟩)
  simpa [readSix,hij,hij.symm,portAt] using six_direction h _ _ he

theorem six_soft {Y : Frames K m (fun _ : SixPort => r)}
    (h : ∀ e ∈ sixEdges, cross Y e = cross (sixFrame K r) e)
    (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    (readSix Y i j)ᴴ * readSix Y i l = 1 := by
  have he : (portAt i j hij,portAt i l hil) ∈ sixEdges ∨
      (portAt i l hil,portAt i j hij) ∈ sixEdges := by
    rcases lt_or_gt_of_ne hjl with hl|hl
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,Or.inr ⟨rfl,hl⟩⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _,Or.inr ⟨rfl,hl⟩⟩)
  simpa [readSix,hij,hil,portAt] using six_direction h _ _ he

theorem six_equations (r : ℕ) :
    (∑ _u : SixPort, r^2) + 2 * (∑ _e ∈ sixEdges, r * r) = 18*r^2 := by
  have hc : Fintype.card SixPort = 6 := by decide
  simp only [sum_const,card_univ,hc,six_edge_count,smul_eq_mul]
  ring

theorem six_affine_size (r : ℕ) :
    finrank ℝ ((SixPort → Block ℝ r r) × (↥sixEdges → Block ℂ r r)) = 18*r^2 := by
  exact (Reduction.complex_count sixEdges (fun _ => r)).trans (six_equations r)

end BoundaryDomains.Bounds.Sparse
