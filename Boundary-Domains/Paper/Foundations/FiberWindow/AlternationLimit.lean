import Paper.Foundations.FiberWindow.WindowEmbedding

/-! # Taking the order supremum and comparing the two conjectures -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {d n L : ℕ} {z t : ℝ} {F : Coeff} {A B P Q : Square d}

theorem projected_supremum [LinearOrder V] [Fintype V] (F : Coeff)
    (R : Signs V) (g : Word V → Bool) :
    projectedAlt F R g = sSup {x : ℝ | ∃ d, 0 < d ∧ projective F R g d = x} := by
  let T := {x : ℝ | ∃ d, 0 < d ∧ projective F R g d = x}
  have he (d : ℕ) : projective F R g d =
      2*optimum F (conflict R g).Adj d 0 + (delta g:ℝ) := by
    rw [projective,delta]
    split <;> simp
  have hb : ∀ x ∈ T, x ≤ projectedAlt F R g := by
    rintro _ ⟨d,hd,rfl⟩
    obtain ⟨P,hp,hs⟩ := optimum_attained F (conflict R g).Adj d (le_refl 0)
    rw [he,← hs,projectedAlt]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hp.le_envelope hd) (by norm_num)) _
  refine le_antisymm ?_ (csSup_le (show T.Nonempty from ⟨_,1,one_pos,rfl⟩) hb)
  have h : strict F (conflict R g).Adj ≤ (sSup T - delta g)/2 := by
    refine envelope_le le_rfl ?_
    intro d hd P hp
    have hu := le_csSup (show BddAbove T from ⟨_,hb⟩)
      (show projective F R g d ∈ T from ⟨d,hd,rfl⟩)
    rw [he] at hu
    linarith [hp.le_optimum]
  change 2*strict F (conflict R g).Adj + delta g ≤ sSup T
  linarith

theorem conjectures_iff (F : Coeff) :
    (∀ (V : Type) [LinearOrder V] [Fintype V] (R : Signs V) (g : Word V → Bool),
      Acyclic R → projectedAlt F R g = approximateAlt F R g) ↔
    (∀ (W : Type) [Fintype W] (G : SimpleGraph W), strict F G.Adj = soft F G.Adj) := by
  constructor
  · intro h W _ G
    have he := h _ (rules (Fintype.card W)) (output (labelGraph G)) (acyclic _)
    obtain ⟨hp,ha⟩ := signed_endpoints (labelGraph G) F
    obtain ⟨hr,hs⟩ := (label_values G).2 F
    rw [hp,ha,hr,hs] at he
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he
  · intro h V _ _ R g _
    rw [projectedAlt,approximateAlt,h _ (conflict R g)]

end BoundaryDomains.Flips
