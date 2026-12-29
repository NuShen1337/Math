import Theoretical.Inverse.Printer.ExecCode

/-! # Every permitted request is checked and no other test is charged -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

variable {f : ℕ → Mark} {allowed : Request → Prop} {l j : ℕ} {g : Core → R}

theorem count_mono (f : ℕ → Mark) (n : ℕ) : Monotone fun j => (observe f n j).count := by
  apply monotone_nat_of_le_succ
  intro i
  rw [observe]
  cases (f (n+i)).act <;> simp [advance]

theorem Spelling.count (h : Spelling f n l k allowed) (hj : j ≤ l) :
    (observe f n j).count ≤ k :=
  (count_mono f n hj).trans_eq h.posted

theorem Spelling.testing (h : Spelling f n l k allowed)
    {b : Bool} (hs : ∀ j ≤ l, D.rk (computed (convert b f) n g j) ≤ y)
    (a : Request) (ha : allowed a) : D.rk (inspect g a) ≤ y := by
  obtain ⟨j,hj,rfl,_⟩ := (h.exactRows a).mp ha
  rw [← computed_output b]
  exact hs j hj

theorem Spelling.inspect_or_skip (h : Spelling f n l k allowed) (hj : j ≤ l) :
    allowed (query f n j) ∨ query f n j=.skip := by
  by_cases hv : query f n j=.skip
  · exact Or.inr hv
  exact Or.inl ((h.exactRows _).mpr ⟨j,hj,rfl,hv⟩)

theorem Spelling.graph_output (h : Spelling f n l k allowed) (g : Core → R) :
    earned (convert true f) n g l=pool g k := by
  rw [earned_output,h.posted]

end BoundaryDomains.Controller
