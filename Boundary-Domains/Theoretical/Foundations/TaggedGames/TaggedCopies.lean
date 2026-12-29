import Statement.Foundations.TaggedGames.TaggedTest
import Theoretical.Foundations.Tables.Amplification
import Theoretical.Foundations.GameCoding.GameTail

/-! # Repeating a measurement preserves normalized loss -/

noncomputable section
namespace BoundaryDomains.Effective

open Finset Filter Topology
open scoped Classical ComplexOrder

open Saturation Reader Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {m n a b p q d e k : ℕ} {G : Arena m n} {A : Arena a p} {B : Arena b q}
  {t s : ℝ}

theorem amplified_one (d k : ℕ) : amplify k (1 : Square d) = 1 := by
  change reindex finProdFinEquiv finProdFinEquiv
    (blockDiagonal (1 : Fin k → Square d)) = _
  rw [blockDiagonal_one,reindex_apply,submatrix_one_equiv]

theorem manyCopies_measurement {M : Strategy m n d} (hm : Measurement M) (k : ℕ) :
    Measurement (manyCopies M k) := by
  unfold manyCopies
  constructor
  · intro x
    refine ⟨fun u => map_projection _ (amplify_mul k) (amplify_star k)
      ((hm.clique x).proj u),fun u v huv => ?_⟩
    rw [← amplify_mul,(hm.clique x).orth _ _ huv,map_zero]
  · intro x
    rw [← map_sum,hm.full,amplified_one]

theorem manyCopies_commute {A B : Square d} (h : Commute A B) (k : ℕ) :
    Commute (amplify k A) (amplify k B) := by
  change amplify k A * amplify k B = amplify k B * amplify k A
  rw [← amplify_mul,← amplify_mul,h.eq]

theorem manyCopies_cost (G : Arena m n) (M : Strategy m n d) (k : ℕ)
    (x y : Fin m) (u v : Fin n) :
    G.cost (manyCopies M k) x y u v = G.cost M x y u v * k := by
  have ht (P : Square d) : (amplify k P).trace = P.trace*k := by
    change (reindex finProdFinEquiv finProdFinEquiv (blockDiagonal fun _ : Fin k => P)).trace = _
    rw [reindex_trace,trace_blockDiagonal]
    simp [mul_comm]
  unfold Arena.cost manyCopies
  split
  · rw [← amplify_mul,ht]
    simp
  rw [zero_mul]

theorem manyCopies_loss (G : Arena m n) (M : Strategy m n d) (hk : 0 < k) :
    G.loss (manyCopies M k) = G.loss M := by
  unfold Arena.loss
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => congrArg (_ * ·) ?_
  simp only [Arena.lossAt,manyCopies_cost,← Finset.sum_mul,Nat.cast_mul]
  exact mul_div_mul_right _ _ (by positivity)

theorem lift_play {D : ℕ} (M : Strategy m n d) (hm : Measurement M)
    (hc : ∀ x y, (∃ u v, G.bad x y u v = true) → ∀ a b, Commute (M x a) (M y b))
    (hl : G.loss M ≤ t) (hD : 0 < D) (hmul : d ∣ D) :
    ∃ U : Strategy m n D, Measurement U ∧
      (∀ x y, (∃ u v, G.bad x y u v = true) → ∀ a b, Commute (U x a) (U y b)) ∧
      G.loss U ≤ t := by
  obtain ⟨k,rfl⟩ := hmul
  exact ⟨manyCopies M k,manyCopies_measurement hm k,
    fun x y h a b => manyCopies_commute (hc x y h a b) k,
    (manyCopies_loss G M (Nat.pos_of_mul_pos_left hD)).trans_le hl⟩

end BoundaryDomains.Effective
