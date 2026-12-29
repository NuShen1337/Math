import Paper.Foundations.Clipping.ClipGraph

/-! # The fixed-threshold graph map and the halting-direction promise -/

noncomputable section
namespace BoundaryDomains.Clip

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U : Type} {G : SimpleGraph V} {H : SimpleGraph W} {F : Coeff}
variable {k m n d s B : ℕ} {z t : ℝ}

variable [Fintype V] [Fintype W]

theorem threshold_graph (h : unitValues G B) (X : SimpleGraph W) (m : ℕ)
    (δ : ℚ) (hd : 0 < δ) :
    ∃ (U : Type) (_ : Fintype U) (H : SimpleGraph U) (k M : ℕ),
      (clipped H G k M).Connected ∧ plateau (clipped H G k M) M ∧
      gap (clipped H G k M) = max 0 ((δ:ℝ) - ((m:ℝ) - soft .complex X.Adj)) ∧
      ((δ:ℝ) ≤ gap (clipped H G k M) ↔ (m:ℝ) ≤ soft .complex X.Adj) := by
  obtain ⟨U,hU,H,k,M,_,_,_,hc,hp,hg⟩ := clipping h X (m:ℚ) δ (s := 1)
    le_rfl (m:ℤ) (by simp) hd.le
  have he : gap (clipped H G k M) = max 0 ((δ:ℝ) - ((m:ℝ) - soft .complex X.Adj)) := by
    rw [hg]
    push_cast
    congr 1
    ring
  refine ⟨U,hU,H,k,M,hc,hp,he,?_⟩
  rw [he,le_max_iff]
  have hd' : 0 < (δ:ℝ) := by exact_mod_cast hd
  constructor
  · rintro (h₁|h₁) <;> linarith
  · intro h₁
    exact Or.inr (by linarith)

theorem lower_signal (h : unitValues G B) (X : SimpleGraph W) (m : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (J : SimpleGraph Y),
      J.Connected ∧ (soft .complex X.Adj = m → gap J = 1) ∧
      (soft .complex X.Adj ≤ (m:ℝ)-1 → gap J = 0) := by
  obtain ⟨U,hU,H,k,M,hc,_,he,_⟩ := threshold_graph h X m 1 (by norm_num)
  refine ⟨_,inferInstance,_,hc,?_,?_⟩
  · intro ht
    simp [he,ht]
  · intro ht
    rw [he,max_eq_left]
    push_cast
    linarith

end BoundaryDomains.Clip
