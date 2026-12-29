import Statement.Bounds.LayerPrice.FieldCut

/-! # Only the finitely many shifted log eigenvalues can change the charge -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Module Inertia
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {r : V → ℕ} {E : V → V → Prop}
variable {d n m : ℕ} {p : ℝ} {U : Block ℂ d n} {W : Frames ℂ d r}
variable {R : Square n} {D : ∀ i, Square (r i)}

open Flow
variable {H : Square d} {w x y : ℝ}

theorem spectral_interval (h : H.PosDef) (w : ℝ)
    (hx : ∀ i, x < logList h i - w ↔ y < logList h i - w) :
    spectral h (Real.exp (x+w)) = spectral h (Real.exp (y+w)) := by
  have hc (i : Fin d) : Real.exp (x+w) < h.isHermitian.eigenvalues i ↔
      Real.exp (y+w) < h.isHermitian.eigenvalues i := by
    rw [← Real.lt_log_iff_exp_lt (h.eigenvalues_pos i),
      ← Real.lt_log_iff_exp_lt (h.eigenvalues_pos i)]
    exact (lt_sub_iff_add_lt.symm.trans (hx i)).trans lt_sub_iff_add_lt
  unfold spectral
  congr 2
  funext i
  simp only [pick,hc]

variable [Fintype V]

theorem price_thresholds (E : V → V → Prop) (W : Frames ℂ d r) (h : H.PosDef)
    (hD : ∀ i, (D i).PosDef) (p : ℝ) :
    ∃ S : Finset ℝ, ∀ x y : ℝ, (∀ t ∈ S, x < t ↔ y < t) →
      atLevel E W h hD p x = atLevel E W h hD p y := by
  let f (i : V) (a : Fin (r i)) := logList (hD i) a - Real.log (1+p)
  refine ⟨univ.image (logList h) ∪ univ.biUnion (fun i => univ.image (f i)),?_⟩
  intro x y hxy
  have ha : spectral h (Real.exp x) = spectral h (Real.exp y) := by
    simpa using spectral_interval (x:=x) (y:=y) h 0 (fun i => by
      rw [sub_zero]
      exact hxy _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i))))
  have hb (i : V) := spectral_interval (x:=x) (y:=y) (hD i) (Real.log (1+p)) (fun a =>
    hxy _ (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (mem_univ a)⟩)))
  simp only [atLevel,ha,hb]

end BoundaryDomains.Bounds.Budget
