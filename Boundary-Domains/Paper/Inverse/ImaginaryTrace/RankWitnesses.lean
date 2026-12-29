import Paper.Inverse.ImaginaryTrace.CommonOrientation
import Paper.Inverse.ImaginaryTrace.FiniteComponents

/-! # An imaginary reading in the quotient controls true matrix means on a common sign -/

noncomputable section
namespace BoundaryDomains.Moment

open Matrix Filter Topology Program RankRing Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {ι κ L : Type} {D : Tower} {ε : ℚ}

theorem rank_trace_tail {α : Type} {w : Filter α} {ρ l : α → ℝ} {a c δ : ℝ}
    (h : Tendsto ρ w (𝓝 0)) (hb : ∀ i, l i ≤ a + c * ρ i) (hδ : 0 < δ) :
    ∀ᶠ i in w, l i < a+δ := by
  have ht := h.const_mul c
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const hδ] with i hi
  exact (hb i).trans_lt (add_lt_add_right hi _)

theorem imaginary_rank_rows {N : ℕ} {t : ℚ} (hN : 0 < N) (hε : 0 < ε)
    (h : Expr ι) {X : Option ι ⊕ Bool → D.Space}
    (hx : ∀ v, X v ∈ unitary D.Space)
    (hc : ∀ j, ringValue (scalars D) X (centralTests N t ε h j) = 0) :
    ∃ (r : D.index → ℕ) (Y : ∀ i, Table (Option ι ⊕ Bool) (r i)),
      (∀ i, 0 < r i ∧ r i ≤ D.ord i ∧ D.ord i ≤ 2*r i) ∧
      (∀ i, Feasible .complex (Y i)) ∧
      (∀ i, Y i (.inl none) = Complex.I • (1 : Square (r i))) ∧
      (∀ f, ringValue (scalars D) X f = 0 →
        Tendsto (fun i => ((eval (Y i) f).rank:ℝ) / r i) (D.ω : Filter D.index) (𝓝 0)) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ i in (D.ω : Filter D.index),
        ‖((mean (eval (fun v => Y i (.inl (some v))) h)).im:ℂ) - (t:ℂ)‖ < (ε:ℝ) + δ := by
  obtain ⟨hs,ht⟩ := central_relations (scalars D) (X := X) (.inl none)
    (hc (.inr (.inl ()))) (fun i => hc (.inr (.inr i)))
  obtain ⟨r,Y,hr,hy,hj,hf⟩ := oriented_rank_rows _ hx hs ht
  refine ⟨r,Y,hr,hy,hj,hf,fun δ hδ => ?_⟩
  refine rank_trace_tail (c := weight (imaginary h) + ‖(t:ℂ)‖ + (ε:ℝ))
    (hf _ (hc (.inl ()))) (fun i => ?_) hδ
  let inst : NeZero (r i) := ⟨(hr i).1.ne'⟩
  exact imaginary_finite hN hε h (hy i) (hj i)

end BoundaryDomains.Moment
