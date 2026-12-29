import Paper.Bounds.FiniteReadings.OneRead
import Paper.Foundations.Packing.JoinBounds

/-! # The independent side of a join gives a constant trajectory -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Flow Spectral
open scoped Matrix Matrix.Norms.L2Operator
variable {V : Type} [Fintype V]

theorem independent_run {B : ℕ} (H : SimpleGraph V) (hB : 1 < B) :
    let G := graphJoin H (⊥ : SimpleGraph (Fin (B-1)))
    let P : Table (V ⊕ Fin (B-1)) 1 := Sum.elim 0 (fun _ => 1)
    Fits .complex G.Adj 0 P ∧ score P = (B:ℝ)-1 ∧
    IsPath P (fun _ => P) ∧ value P P = (B:ℝ)-1 ∧
    ∀ T : ℝ, 1 ≤ T → (B:ℝ)-1 ≤ corrected G.Adj T := by
  intro G P
  have : Nonempty (Fin (B-1)) := Fin.pos_iff_nonempty.mp (by omega)
  have hx : Fits .complex (⊥ : SimpleGraph (Fin (B-1))).Adj 0 (fun _ => (1 : Square 1)) :=
    ⟨fun _ => projection_one _,fun _ => admits_one_matrix .complex,fun _ _ h => h.elim⟩
  have hp : Fits .complex G.Adj 0 P := join_zero_left H hx le_rfl
  have he : score P = (B:ℝ)-1 := by
    unfold P
    rw [padded_right]
    simp [score,totalRank,Nat.cast_sub hB.le]
  have hq : 0 < totalRank P := by
    unfold P
    rw [join_rank]
    simp [totalRank,show 0 < B-1 by omega]
  have hs : ∀ i, mass P*P i = ((B:ℝ)-1) • P i := by
    rw [← he]
    exact scalar_balanced hp.proj
  refine ⟨hp,he,⟨rfl,fun t _ => ?_⟩,balanced_value hp.proj hq hs,
    fun _ ht => balanced_rate hp one_pos hq he hs ht⟩
  rw [balanced_velocity hp.proj hs]
  exact hasDerivAt_const t P

end BoundaryDomains.Bounds.Budget
