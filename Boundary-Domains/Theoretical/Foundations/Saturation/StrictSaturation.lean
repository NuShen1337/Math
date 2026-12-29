import Theoretical.Foundations.Saturation.DirectedCharge

/-! # The same graph reaches the cap as a strict supremum -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

theorem repaired_score (G : Arena m n) (hM : Measurement M) (hd : 0 < d) :
    ((m+1:ℕ):ℝ) ≤ strict .complex G.graph.Adj +
      (violations G.forbidden (flat M) 0:ℝ)/d := by
  obtain ⟨K,hK,hsub,hr⟩ := spectral_repair G.forbidden (flat M)
    (fun u => (hM.clique u.1).proj u.2) (le_refl 0)
  have hl : score (anchored K) ≤ strict .complex G.graph.Adj :=
    (strict_rows hM hK hsub).le_envelope hd
  refine le_trans ?_ (add_le_add hl (le_refl _))
  rw [← full_score hM hd,score,score,anchored_count,anchored_count,← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  exact_mod_cast show d + totalRank (flat M) ≤ d + totalRank K + violations G.forbidden
    (flat M) 0 by omega

theorem strict_deficit (hM : Measurement M) (hc : G.compatible M)
    (hd : 0 < d) (ht : 0 < t)
    (hf : ∀ x y, 0 < G.weight x y → t ≤ (G.weight x y:ℝ)) :
    t * (((m+1:ℕ):ℝ) - strict .complex G.graph.Adj) ≤ G.loss M := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ht.le) (directed_charge hM hc hf)
  exact (sub_le_iff_le_add'.mpr (repaired_score G hM hd))

theorem Arena.strict_approach (hs : G.approaches) :
    strict .complex G.graph.Adj = ((m+1:ℕ):ℝ) := by
  obtain ⟨t,ht,hf⟩ := G.floor_weight
  refine le_antisymm G.strict_le ?_
  by_contra! hh
  have hp : 0 < t * (((m+1:ℕ):ℝ) - strict .complex G.graph.Adj) :=
    mul_pos ht (sub_pos.mpr hh)
  obtain ⟨d,hd,M,hM,hc,hl⟩ := hs _ (half_pos hp)
  linarith [strict_deficit hM hc hd ht hf]

end BoundaryDomains.Saturation
