import Paper.Inverse.ImaginaryTrace.RankWitnesses

/-! # One matrix assignment for the whole rank diagram and every real and imaginary moment -/

noncomputable section
namespace BoundaryDomains.Moment

open Matrix Filter Topology Program RankRing Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {ι κ L : Type} {D : Tower} {ε : ℚ}

theorem joint_rank_sample [Fintype κ] [Fintype L] {N : κ → Bool → ℕ}
    (hN : ∀ k b, 0 < N k b) (hε : 0 < ε) (t : κ → Bool → ℚ)
    (h : κ → Expr ι) {X : JointVars ι κ → D.Space} (hx : ∀ v, X v ∈ unitary D.Space)
    (hc : ∀ j, ringValue (scalars D) X (jointTests N t ε h j) = 0)
    (A : L → Expr (JointVars ι κ)) (ha : ∀ a, ringValue (scalars D) X (A a) = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (d : ℕ) (T : Table (JointVars ι κ) d), 0 < d ∧ Feasible .complex T ∧
      T imaginaryUnit = Complex.I • (1 : Square d) ∧
      (∀ a, ((eval T (A a)).rank:ℝ) / d < δ) ∧
      ∀ k b, ‖(part (mean (eval (T ∘ original) (h k))) b:ℂ) - (t k b:ℂ)‖ < (ε:ℝ) + δ := by
  obtain ⟨hs,ht⟩ := central_relations (scalars D) (X := X) imaginaryUnit
    (hc (.inr (.inl ()))) (fun i => hc (.inr (.inr i)))
  obtain ⟨r,Y,hr,hy,hj,hf⟩ := oriented_rank_rows _ hx hs ht
  have h₁ : ∀ᶠ i in (D.ω : Filter D.index), ∀ a, ((eval (Y i) (A a)).rank:ℝ) / r i < δ :=
    eventually_all.mpr fun a => (hf _ (ha a)).eventually_lt_const hδ
  have h₂ : ∀ᶠ i in (D.ω : Filter D.index), ∀ k b,
      ‖(part (mean (eval (Y i ∘ original) (h k))) b:ℂ) - (t k b:ℂ)‖ < (ε:ℝ) + δ := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun b => ?_
    refine rank_trace_tail (c := weight (component (h k) b) + ‖(t k b:ℂ)‖ + (ε:ℝ))
      (hf _ (hc (.inl (k,b)))) (fun i => ?_) hδ
    let inst : NeZero (r i) := ⟨(hr i).1.ne'⟩
    exact joint_finite hN hε h t (hy i) (hj i) k b
  obtain ⟨i,hi⟩ := (h₁.and h₂).exists
  exact ⟨r i,Y i,(hr i).1,hy i,hj i,hi⟩

end BoundaryDomains.Moment
