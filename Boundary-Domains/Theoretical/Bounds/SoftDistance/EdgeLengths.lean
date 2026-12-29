import Statement.Bounds.LocalMaps.MapProblem
import Theoretical.Bounds.LocalMaps.NormTriangle

/-! # Ordered labels of an undirected test and their degree bound -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {V E : Type} [Fintype E] {l r j : E → V}
  {q : Block ℝ k 1} {W : E → Weight A}
variable [Fintype V] {d s : ℕ} {Φ ε η : ℝ} {G : Worst.Test V s Δ}
  {X : V → Block ℝ d 1}

theorem label_adj {e : V × V} : e ∈ labelPairs G ↔ e.2 ∈ G.adj e.1 := by
  simp [labelPairs]

theorem label_ne (e : Edge G) : e.val.1 ≠ e.val.2 := by
  have h := label_adj.mp e.property
  intro he
  rw [← he] at h
  exact G.loopless _ h

theorem label_degrees (G : Worst.Test V s Δ) :
    degreeLimit (fun e : Edge G => e.val.1) (fun e => e.val.2) Δ := by
  constructor
  · intro v
    refine le_trans ?_ (G.degree v)
    apply card_le_card_of_injOn (fun e => e.val.2)
    · intro e he
      have h : e.val.1 = v := (mem_filter.mp he).2
      rw [← h]
      exact label_adj.mp e.property
    intro e he a ha h
    exact Subtype.ext (Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp ha).2.symm) h)
  intro v
  refine le_trans ?_ (G.degree v)
  apply card_le_card_of_injOn (fun e => e.val.1)
  · intro e he
    have h : e.val.2 = v := (mem_filter.mp he).2
    rw [← h]
    exact G.symmetric _ _ (label_adj.mp e.property)
  intro e he a ha h
  exact Subtype.ext (Prod.ext h ((mem_filter.mp he).2.trans (mem_filter.mp ha).2.symm))

omit [Fintype V] in
theorem aspect_length (hΦ : 1 ≤ Φ) (hx : Worst.Aspect X Φ) (u v : V) (h : u ≠ v) :
    1 ≤ len (X u-X v) ∧ len (X u-X v) ≤ Φ := by
  obtain ⟨hl,hu⟩ := hx u v h
  rw [← len_sq] at hl hu
  constructor <;> nlinarith [len_nonneg (X u-X v)]

theorem normal_direction {z : Block ℝ d 1} (h : 1 ≤ len z) :
    energy ((len z)⁻¹ • z) = 1 := by
  have hp : 0 < len z := by linarith
  rw [← len_sq,len_scale,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne',one_pow]

end BoundaryDomains.Bounds.Local
