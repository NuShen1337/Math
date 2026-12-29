import Paper.Inverse.Recovery.BothDirections

/-! # The graph and the minimum directly from a list of signed rows -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Program Short
open scoped Classical Matrix.Norms.L2Operator

variable {V J : Type}

theorem signed_expression (w : List (Atom V)) :
    ∃ f : Expr V, ∀ {d : ℕ} (X : Table V d), signedProduct X w = eval X f := by
  induction w with
  | nil => exact ⟨.const 1,fun _ => by simp [signedProduct,eval]⟩
  | cons a w ih =>
    obtain ⟨f,h⟩ := ih
    refine ⟨.mul a.term f,fun X => ?_⟩
    rw [eval,← h X]
    simp [signedProduct,Atom.read]

theorem Row.expression (p : Row V) :
    ∃ f : Expr V, ∀ {d : ℕ} (X : Table V d), p.value X = eval X f := by
  suffices ∀ s : Finset (Fin p.terms), ∃ f : Expr V,
      ∀ {d : ℕ} (X : Table V d), ∑ i ∈ s, signedProduct X (p.word i) = eval X f from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨.const 0,fun _ => by simp [eval]⟩
  | @insert i s hi ih =>
    obtain ⟨f,h⟩ := ih
    obtain ⟨g,k⟩ := signed_expression (p.word i)
    refine ⟨.add g f,fun X => ?_⟩
    rw [Finset.sum_insert hi,k X,h X,eval]

variable [Fintype J] [Fintype V]

/-- No separately supplied polynomial or evaluation identity is needed. -/
theorem graph_of_rows (L : J → Row V) :
    let H := undirected _ (global_irrefl L)
    Fintype.card (GlobalGraph L) = 11 * globalQuota L ∧
    (∀ m : ℕ, 0 < m →
      IsLeast {r : ℝ | ∃ X : Table V m, Feasible .complex X ∧
        r = (↑(∑ j, ((L j).value X).rank) : ℝ) / m}
        ((globalQuota L:ℝ) - optimum .complex H.Adj (11*m) 0)) ∧
    (∀ d, 0 < d → ∀ z : ℝ, 0 ≤ z → z ≤ 1/2^27 →
      optimum .complex H.Adj d z ≤ globalQuota L) ∧
    (∀ m, 0 < m → ∀ z : ℝ, 0 ≤ z → ∀ Y : Table V m, Feasible .complex Y →
      (∀ j, ‖(L j).value Y‖ ≤ z) →
      ∃ P : Table (GlobalGraph L) (11*m), Fits .complex H.Adj z P ∧
        score P = globalQuota L) := by
  choose f hf using fun j => (L j).expression
  obtain ⟨he,hu,hl⟩ := short_equations_on L f hf
  refine ⟨global_size L,fun m hm => ?_,hu,fun m hm z hz Y hy h =>
    hl m hm z hz Y hy (fun j => by rw [← hf j Y]; exact h j)⟩
  rw [he m hm]
  have hn (X : Table V m) : (∑ j, ((L j).value X).rank) = numerator f 0 X := by
    simp only [numerator,hf,badCount_at_zero]
  constructor
  · obtain ⟨X,hX,hv⟩ := price_attained .complex f m 0
    exact ⟨X,hX,by rw [hn,hv]⟩
  · rintro _ ⟨X,hX,rfl⟩
    rw [hn]
    exact price_le f 0 hX

end BoundaryDomains.Compiler
