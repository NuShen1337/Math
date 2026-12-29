import Theoretical.Foundations.FullWindow.RetainedRows
import Theoretical.Foundations.GameLoss.CompleteOutput

/-! # Completing a repaired row at one of its surviving answers -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I : Type} {d m n b : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D P Q : Square d}

open Reader Bounds

variable {G : Arena m n} {L : Table (Node m n) d} {M N K : Strategy m n d}
variable {x y : Fin m} {a c : Fin n} {s : Fin m → Finset (Fin n)}

theorem repair_rows (h : Fits F G.graph.Adj z L) (hz : 0 ≤ z)
    (hb : 0 < b) (ht : ((b:ℝ)-1)*z < 1)
    (hs : ∀ x, (s x).card ≤ b) (ho : ∀ x a, a ∉ s x → answers L x a = 0) :
    ∃ N : Strategy m n d, Patched L N (((b:ℝ)-1)*z) ∧
      (∀ x a, ‖N x a-answers L x a‖ ≤ 2*((b:ℝ)-1)*z) ∧
      ∀ x a, a ∉ s x → N x a = 0 := by
  have hm (x) : Controlled (s x) (answers L x) z :=
    ⟨fun a _ => (row_fits h x).proj a,fun a _ c _ => (row_fits h x).edge a c⟩
  choose N hn hr he hzero using fun x => repair_support (hm x) (ho x) hz (hs x) ht
  refine ⟨N,⟨hn,hr,?_⟩,?_,hzero⟩
  · intro x a
    have hu : 1 ≤ (n:ℝ) := by exact_mod_cast G.answers
    refine (repaired_energy (P := answers L x a) (h.proj _) ((hn x).proj a)
      (hr x a) (he x a)).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg (((b:ℝ)-1)*z))]
  · intro x a
    rw [mul_assoc]
    exact repaired_distance (P := answers L x a) (h.proj _) ((hn x).proj a)
      (hr x a) (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hb)) hz) (he x a)

theorem fill_survivors (hr : ∀ x, Clique (N x)) (hs : ∀ x, (s x).Nonempty)
    (ho : ∀ x a, a ∉ s x → N x a = 0) :
    ∃ M K : Strategy m n d, Filled N M K ∧ ∀ x a, a ∉ s x → M x a = 0 := by
  choose i hi using hs
  let K : Strategy m n d := fun x a => if a = i x then residual (N x) else 0
  have ht (x) : ∑ a, K x a = residual (N x) := by
    simp only [K,sum_ite_eq',mem_univ,ite_true]
  refine ⟨fun x a => N x a + K x a,K,⟨⟨fun x => assigned_clique (hr x) (i x),?_⟩,
    fun _ _ => rfl,?_,ht⟩,?_⟩
  · intro x
    rw [sum_add_distrib,ht,residual,add_sub_cancel]
  · intro x a
    unfold K
    split
    · exact residual_projection (hr x)
    · exact projection_zero _
  · intro x a ha
    have hne : a ≠ i x := fun e => ha (e ▸ hi x)
    simp only [ho x a ha,K,hne,↓reduceIte,zero_add]

end BoundaryDomains.Saturation
