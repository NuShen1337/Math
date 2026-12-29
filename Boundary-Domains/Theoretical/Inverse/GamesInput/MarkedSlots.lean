import Theoretical.Inverse.GamesInput.ProbeScalar
import Theoretical.Inverse.DiagramInput.PrintedBound

/-! # Bounding the five families of tests by the printed rows -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

open Payment
variable {q m l i j : ℕ} {G : Game n q} {f : ℕ → Mark} {T : ℕ → ℕ}
  {P Z W : Square d} {g : Core → Square d} {y : ℝ} {b : Bool}

theorem marked_sums (hy : 0 ≤ y)
    (h : ∀ a, gameRows G a → D.rk (inspect g a) ≤ y) :
    G.sums D (g keyP) (answersAt (g keyP) (g keyZ) (g keyV)) ≤ q*y := by
  unfold Game.sums
  apply count_tests _ _ hy (by simp)
  intro a _
  rw [← list_value]
  exact request_question g _ (h (.question _) ⟨a,rfl⟩)

theorem marked_clashes (hy : 0 ≤ y)
    (h : ∀ a, gameRows G a → D.rk (inspect g a) ≤ y) :
    clashes D (answersAt (g keyP) (g keyZ) (g keyV)) G.inner ≤ (n*n:ℕ)*y := by
  unfold clashes
  apply count_tests _ _ hy (arc_card _)
  intro a ha
  have he := h (.edge a.1.val a.2.val) ⟨a,ha,rfl,rfl⟩
  simpa only [inspect,look,lens_sensor,answersAt] using he

theorem marked_cost (hy : 0 ≤ y)
    (h : ∀ a, gameRows G a → D.rk (inspect g a) ≤ y) :
    shifts D (g keyP) (g keyZ) G.len +
      G.softCost D (tau n) (g keyP) (answersAt (g keyP) (g keyZ) (g keyV))
        (G.cert (g keyP) (g keyZ) (g keyV)) ≤
    G.len*y + (n*y + q*y + (n*n:ℕ)*y + (n*n:ℕ)*y) := by
  have hs : shifts D (g keyP) (g keyZ) G.len ≤ G.len*y :=
    count_tests _ (fun j hj => h (.shift j) hj) hy (shift_card _)
  unfold Game.softCost Game.localCost
  refine add_le_add hs (add_le_add (add_le_add (add_le_add ?_ (marked_sums hy h))
    (marked_clashes hy h)) ?_)
  · unfold defects
    apply count_tests _ _ hy (by simp)
    intro a _
    have he := h (.square a.val) a.isLt
    simpa only [inspect,look,lens_sensor,answersAt] using he
  · apply count_tests _ _ hy (arc_card _)
    intro a ha
    have he := h _ (marked_cert G ⟨a,ha⟩)
    rw [checked_value] at he
    exact he

end BoundaryDomains.Controller
