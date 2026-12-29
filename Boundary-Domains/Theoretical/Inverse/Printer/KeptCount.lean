import Theoretical.Inverse.Printer.ProbeState
import Theoretical.Inverse.Printer.PrintRange

/-! # All temporary registers stay in the closed unit ball on intended inputs -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

open Payment

variable {f : ℕ → Mark} {allowed : Request → Prop} {l j : ℕ} {g : Core → Square d}
  {P Z W : Square d} {b : Bool} {z : ℝ}

theorem load_box (h : ∀ i, InBox F (g i)) (c : Cursor)
    (hp : InBox F (pool g c.count)) (i : Cell Aux) : InBox F (loadAt g c i) := by
  cases i with
  | inl i => exact h i
  | inr i =>
    cases i with
    | x => exact (h keyZ).pow _
    | y => exact (h keyZ).pow _
    | z => exact (h keyZ).pow _
    | rate => exact .dyadic _ _ _
    | mass => exact .dyadic _ _ _
    | avg => exact in_answers h _
    | power => exact (h keyZ).pow _
    | total => exact hp

theorem Spelling.realizes (h : Spelling f n l k allowed) (hv : Registers F P Z W)
    (hs : 0 ≤ s) (hp : ∀ j ≤ k, InBox F (pool (basis P Z W) j))
    (he : ∀ a, allowed a → ‖inspect (basis P Z W) a‖ ≤ s)
    (ha : Entries F (earned (convert b f) n (basis P Z W) l))
    (hb : IsProjection (earned (convert b f) n (basis P Z W) l))
    (hr : z-r ≤ ((earned (convert b f) n (basis P Z W) l).rank:ℝ)/d) :
    Realizes F (convert b f) n l s r z (basis P Z W) := by
  refine ⟨fixed_defects hv,?_,?_,ha,hb,hr⟩
  · intro j hj i
    rw [walk_output]
    exact load_box (in_core hv) _ (hp _ (h.count hj)) i
  · intro j hj
    rw [computed_output]
    rcases h.inspect_or_skip hj with hy|hy
    · exact he _ hy
    rw [hy,inspect,norm_zero]
    exact hs

end BoundaryDomains.Controller
