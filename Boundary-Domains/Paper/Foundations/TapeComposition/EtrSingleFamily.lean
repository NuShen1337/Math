import Paper.Foundations.TapeComposition.EtrSingleMachine

/-! # A single graph printer preserves the whole spectrum of perfect orders -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Turing FiniteTape FiniteTest Effective Template

theorem single_rows :
    ∃ g : Rows → Graph, (∃ M : TM2ComputableInPolyTime write graphCode g,
      ∀ i, Finite (M.tm.Γ i)) ∧
      ∀ p : Rows, let T := g p
        ReplicaOutput (compact p) T ∧
          (∀ d, 0 < d →
            ((T.n / (11:ℝ) ≤ optimum .complex T.G.Adj d 0 ↔ satisfies p ∧ 11 ∣ d) ∧
            (T.n / (11:ℝ) ≤ optimum .real T.G.Adj d 0 ↔ satisfies p ∧ 22 ∣ d))) ∧
          (¬satisfies p → soft .complex T.G.Adj < T.n / (11:ℝ)) := by
  obtain ⟨⟨U,_⟩,g,⟨V,_⟩,ht⟩ := named_tables
  exact ⟨g ∘ compact,compose_binary ⟨U⟩ ⟨V⟩,ht⟩

theorem single_hard_family (h : OrdinaryInversion) (P : Problem)
    (hp : ReducesWithFiniteStacks P equations) :
    ∃ g : P.Input → Graph, (∃ M : TM2ComputableInPolyTime P.write graphCode g,
      ∀ i, Finite (M.tm.Γ i)) ∧
      ∀ x, let T := g x
        (∀ d, 0 < d →
          ((T.n / (11:ℝ) ≤ optimum .complex T.G.Adj d 0 ↔ P.yes x ∧ 11 ∣ d) ∧
          (T.n / (11:ℝ) ≤ optimum .real T.G.Adj d 0 ↔ P.yes x ∧ 22 ∣ d))) ∧
        (¬P.yes x → soft .complex T.G.Adj < T.n / (11:ℝ)) := by
  obtain ⟨f,⟨U,_⟩,hf⟩ := collapse hp
  obtain ⟨r,hr,he⟩ := h
  obtain ⟨g,⟨V,hv⟩,hg⟩ := single_rows
  obtain ⟨W,hw⟩ := compose_binary (f := f) (g := r) (v := text) ⟨U⟩ hr
  refine ⟨g ∘ r ∘ f,compose_machine W V hw hv,fun x => ?_⟩
  have hy : P.yes x ↔ satisfies (r (f x)) :=
    (hf x).trans ((finiteRoot_iff _).symm.trans ((he _).trans (finiteInversion_iff _)))
  obtain ⟨_,ht,hn⟩ := hg (r (f x))
  exact ⟨fun d hd => ⟨(ht d hd).1.trans (and_congr_left' hy.symm),
    (ht d hd).2.trans (and_congr_left' hy.symm)⟩,fun hx => hn (mt hy.mpr hx)⟩

end BoundaryDomains.EtrInput
