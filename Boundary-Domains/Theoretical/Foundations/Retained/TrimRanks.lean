import Theoretical.Foundations.Saturation.StrictSaturation
import Theoretical.Foundations.FullWindow.AllowedVacancy
import Theoretical.Foundations.GamePerfect.MatrixPerfect

/-! # Strict packing after deleting forbidden diagonal answers -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset Reader Bounds
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m n b : ℕ} {z t ε : ℝ} {F : Coeff}
variable {G : Arena m n} {L : Table (Node m n) d} {M N K : Strategy m n d}
variable {x y : Fin m} {a c : Fin n}

theorem Arena.remove_anchor {K : Table (Fin m × Fin n) d}
    (h : Fits .complex G.graph.Adj 0 (anchored K)) (hd : 0 < d) :
    ∃ U : Table G.vertices d, Fits .complex G.trimmed.Adj 0 U ∧
      1 + score U = score (anchored K) := by
  let U : Table G.vertices d := fun v => K v.val
  have h₀ : G.padZeros U = K := by
    ext1 v
    unfold Arena.padZeros
    split
    · rfl
    · rename_i hv
      have hb := Classical.byContradiction (fun ha =>
        hv ((G.vertex_iff v).mpr ((G.allowed_iff _ _).mpr ha)))
      have he := h.strictEdge (Arena.diagonal_edge hb)
      exact (by simpa [anchored] using he.symm)
  refine ⟨U,⟨fun i => h.proj (some i.val),fun _ _ _ => trivial,?_⟩,?_⟩
  · exact fun i j => h.edge (some i.val) (some j.val)
  · rw [← Arena.pad_score U hd,h₀]

theorem Arena.trimmed_charge (hM : Measurement M) (hc : G.compatible M)
    (hd : 0 < d) (ht : 0 < t)
    (hf : ∀ x y, 0 < G.weight x y → t ≤ (G.weight x y:ℝ)) :
    t * ((m:ℝ)-strict .complex G.trimmed.Adj) ≤ G.loss M := by
  obtain ⟨K,hK,hsub,hr⟩ := spectral_repair G.forbidden (flat M)
    (fun u => (hM.clique u.1).proj u.2) (le_refl 0)
  obtain ⟨U,hu,he⟩ := Arena.remove_anchor (strict_rows hM hK hsub) hd
  have hh : score (anchored (flat M)) ≤ score (anchored K) +
      (violations G.forbidden (flat M) 0:ℝ)/d := by
    rw [score,score,anchored_count,anchored_count,← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
    exact_mod_cast show d + totalRank (flat M) ≤ d + totalRank K + violations G.forbidden
      (flat M) 0 by omega
  rw [full_score hM hd,Nat.cast_add,Nat.cast_one,← he] at hh
  have hl : score U ≤ strict .complex G.trimmed.Adj := hu.le_envelope hd
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ht.le) (directed_charge hM hc hf)
  linarith

theorem Arena.trimmed_perfect (h : G.perfect) :
    ∃ d, 0 < d ∧ ∃ U : Table G.vertices d, Fits .complex G.trimmed.Adj 0 U ∧
      score U = (m:ℝ) := by
  obtain ⟨d,hd,M,hm,he⟩ := Arena.perfect_rows h
  obtain ⟨U,hu,ht⟩ := Arena.remove_anchor (perfect_table hm he) hd
  rw [full_score hm hd,Nat.cast_add,Nat.cast_one] at ht
  exact ⟨d,hd,U,hu,by linarith⟩

end BoundaryDomains.Saturation
