import Statement.Inverse.Cubic.ThreadGraph
import Theoretical.Foundations.Tables.Edge

/-! # Connecting even an empty graph by a center and a leaf -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {F : Coeff} {z t τ : ℝ} {P Q R A B C T U X Y : Square d}

theorem fan_connected (G : SimpleGraph V) : (fan G).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inr false,?_⟩
  rintro (v|(_|_))
  · exact Adj.reachable (show (fan G).Adj (.inr false) (.inl v) from rfl)
  · exact Reachable.rfl
  exact Adj.reachable (show (fan G).Adj (.inr false) (.inr true) from Bool.false_ne_true)

theorem fan_assignment {L : Table V d} (h : Fits F G.Adj z L) (hz : 0 ≤ z) :
    Fits F (fan G).Adj z (Sum.elim L (fun b => if b then 1 else 0)) := by
  constructor
  · rintro (x|(_|_))
    · exact h.proj x
    · exact projection_zero _
    exact projection_one _
  · rintro (x|(_|_)) i j
    · exact h.coeff x i j
    · exact F.zero
    exact admits_one_matrix _ i j
  rintro (x|(_|_)) (y|(_|_)) e
  · exact h.edge x y e
  all_goals simp [fan] at e ⊢ <;> exact hz

theorem fan_restrict {L : Table (V ⊕ Bool) d} (h : Fits F (fan G).Adj z L) :
    Fits F G.Adj z (fun x => L (.inl x)) :=
  ⟨fun _ => h.proj _,fun _ => h.coeff _,fun x y e => h.edge (.inl x) (.inl y) e⟩

end BoundaryDomains.Cubic
