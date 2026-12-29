import Paper.Foundations.ScoreRecovery.ResidualQuota

/-! # What equality of the saturated score forces -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n : ℕ} {V J : Type} {F : Coeff} {z : ℝ}

variable [Fintype J] [Fintype V] {L : J → Row V}
variable {P : Table (Node L) d} {X : Table J d}

theorem all_control_full (h : Fits F (sharpEdge L) z (Sum.elim P X))
    (hz : 0 ≤ z) (ht : z ≤ 1/32768) (hd : 0 < d)
    (hs : (globalQuota L:ℝ) ≤ score (Sum.elim P X ∘ globalName L)) :
    globalLoss L P = 0 ∧
    (∀ b, totalRank (P ∘ (setup L).layout.label b) = d) ∧ ∀ j, 11*(X j).rank = d := by
  rw [score,le_div_iff₀ (by positivity : 0 < (d:ℝ))] at hs
  have hk : globalQuota L*d ≤ totalRank (Sum.elim P X ∘ globalName L) := by exact_mod_cast hs
  have hg : globalLoss L P = 0 := by
    have hh := missing_payment h hz ht
    omega
  refine ⟨hg,?_,?_⟩
  · intro b
    have hb : markLost (setup L).layout P b ≤ globalLoss L P :=
      single_le_sum (f := markLost (setup L).layout P) (fun _ _ => Nat.zero_le _)
        (mem_univ _)
    have hu := mark_cap (layout_fits (sharp_control h)) (show 10*z < 1 by linarith) b
    rw [markLost] at hb
    omega
  intro j
  have hlo := missing_trial h hz ht j
  have hhi := data_bound_raw h hz ht j
  omega

theorem full_representatives {T : Table (GlobalGraph L) d}
    (h : Fits F (globalEdge L) z T) (hz : 0 ≤ z) (ht : z ≤ 1/32768)
    (hd : 0 < d) (hs : (globalQuota L:ℝ) ≤ score T) :
    ∃ (P : Table (Node L) d) (X : Table J d),
      Fits F (sharpEdge L) z (Sum.elim P X) ∧
      (∀ w, (T w).rank ≤ (Sum.elim P X (globalName L w)).rank) ∧
      (∀ b, totalRank (P ∘ (setup L).layout.label b) = d) ∧ ∀ j, 11*(X j).rank = d := by
  obtain ⟨Y,hy,hq,hv⟩ := representatives (E := sharpEdge L) (f := globalName L) hz h
  let P := Y ∘ Sum.inl
  let X := Y ∘ Sum.inr
  have he : Y = Sum.elim P X := by funext i; cases i <;> rfl
  rw [he] at hy hq hv
  exact ⟨P,X,hy,hq,(all_control_full hy hz ht hd (hs.trans hv)).2⟩

end BoundaryDomains.Compiler
