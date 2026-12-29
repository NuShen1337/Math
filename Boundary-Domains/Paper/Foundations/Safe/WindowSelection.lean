import Paper.Foundations.Safe.CappedQuery

/-! # Uniform choice of a near-optimal dimension cap -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

variable {T : A → Graph} {z r : A → ℚ}

theorem cap_selection (q : Computes Zero query) (hx : Run X jump)
    (ht : Run X T) (hz : Run X z) (hr : Run X r)
    (hp : ∀ a, 0 ≤ z a) (he : ∀ a, 0 < r a) :
    ∃ D : A → ℕ, Run X D ∧ ∀ a, 0 < D a ∧
      (T a).B (z a) - (r a:ℝ) ≤ capped .complex (T a).G.Adj (D a) (z a) := by
  exact (cap_test q hx ht hz hr hp).select (fun a => cap_exists (T a) (hp a) (he a))

theorem supplied_upper (q : Computes Zero query) (hx : Run X jump) : SuppliesCaps X := by
  have ht : Run X (fun p : WindowInput => p.1) := Run.fst
  have hz : Run X (fun p : WindowInput => max 0 p.2.1) :=
    (Run.const 0).qmax Run.snd.left
  have hr : Run X (fun p : WindowInput => if 0 < p.2.2 then p.2.2 else 1) :=
    ((Run.const 0).qlt Run.snd.right).ite Run.snd.right (.const 1)
  have hp (p : WindowInput) : 0 < (if 0 < p.2.2 then p.2.2 else 1) := by
    split <;> first | assumption | norm_num
  obtain ⟨D,hD,h⟩ := cap_selection q hx ht hz hr (fun _ => le_max_left _ _) hp
  exact ⟨D,hD,fun T z η hz' hη => by
    simpa only [max_eq_right hz'.le,hη,↓reduceIte] using h (T,z,η)⟩

end BoundaryDomains.Effective
