import Paper.Foundations.VariableTrace.AlongModel
import Paper.Foundations.VariableTrace.AlongReference
import Paper.Foundations.ScoreRecovery.SameSequence
import Paper.Foundations.FiniteDecision.ExplicitRows
import Theoretical.Foundations.FiniteDecision.RowIdentity

/-! # The recovered unitaries themselves solve the equations in the tracial quotient -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Filter Topology Matrix Compiler Program Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V J : Type} [Fintype J] [Fintype V] {F : Coeff}
variable (f : J → Expr V) {p : Fin (rows f).length → Row (Wires f)}

theorem read_quotient
    (hp : ∀ j, List.ofFn (p j).word = ((rows f).get j).letters)
    {H : SimpleGraph (GlobalGraph p)}
    (he : ∀ u v, H.Adj u v ↔ globalEdge p u v ∨ globalEdge p v u)
    {m : ℕ → ℕ} {t : ℕ → ℝ} (T : ∀ i, Table (GlobalGraph p) (m i))
    (hd : ∀ i, 0 < m i) (hf : ∀ i, Fits F H.Adj (t i) (T i))
    (hz : ∀ i, 0 ≤ t i) (ht : Tendsto t atTop (𝓝 0))
    (hs : Tendsto (fun i => score (T i)) atTop (𝓝 (globalQuota p:ℝ))) :
    ∃ (U : ∀ i, Wires f → Forms.Frame (m i)) (A : V → Along.Family m),
      (∀ v i, (A v).val i = tuple (U i) (Sum.inl v)) ∧
      (∀ i, Feasible .complex (tuple (U i) ∘ Sum.inl : Table V (m i))) ∧
      (∀ᶠ i in atTop, (Program.numerator f (factor f*(2^107*t i)) (tuple (U i) ∘ Sum.inl):ℝ)/m i ≤
        (globalQuota p:ℝ) - score (T i)) ∧
      (∀ j, Tendsto (fun i => hsSquare (eval (tuple (U i) ∘ Sum.inl) (f j))) atTop (𝓝 0)) ∧
      ∀ w : Ultrafilter ℕ, (w : Filter ℕ) ≤ atTop →
        (1 : Along.Product m w) ≠ 0 ∧ Along.tau m w 1 = 1 ∧
        (∀ X, (Along.tau m w (star X * X)).re = 0 ↔ X = 0) ∧
        (∀ X Y, Along.tau m w (X*Y) = Along.tau m w (Y*X)) ∧
        (∀ v, Along.quotient w (A v) ∈ unitary (Along.Product m w)) ∧
        (∀ j, Along.polynomial (fun v => Along.quotient w (A v)) (f j) = 0) ∧
        (∀ g : Expr V, Tendsto (fun i => (eval (tuple (U i) ∘ Sum.inl) g).trace / m i)
          (w : Filter ℕ) (𝓝 (Along.tau m w (Along.polynomial (fun v => Along.quotient w (A v)) g)))) ∧
        ∀ (Z : ∀ i, Axes (Along.expanded m i) (m i)) (hZ : ∀ i, Orthogonal (Z i)),
          let X := fun v => Along.quotient w (A v)
          let P := Along.insert hZ 0 0 (1 : Along.Product m w)
          let Y := fun v => Along.insert hZ 0 0 (X v)
          (∀ v, Y v = Along.quotient w (Along.entry hZ 0 0 (A v))) ∧
          star P = P ∧ P * P = P ∧ 11 * Along.tau (Along.expanded m) w P = 1 ∧
          (∀ v, star (Y v) * Y v = P ∧ Y v * star (Y v) = P) ∧
          (∀ j, P * Along.polynomial Y (f j) * P = 0) ∧
          ∀ g, 11 * Along.tau (Along.expanded m) w (P * Along.polynomial Y g * P) =
            Along.tau m w (Along.polynomial X g) := by
  obtain ⟨r,hr,hrv⟩ := written_rows f
  have hrow : r = p := funext fun j => row_identity_of_lists ((hr j).trans (hp j).symm)
  subst r
  have hf' (i : ℕ) : Fits F (globalEdge p) (t i) (T i) :=
    ⟨(hf i).proj,(hf i).coeff,fun u v h => (hf i).edge u v ((he u v).mpr (Or.inl h))⟩
  obtain ⟨U,hu,hb,hl⟩ := read_sequence f hrv T hd hf' hz ht hs
  obtain ⟨A,ha,hq⟩ := Along.original_model f (fun i => tuple (U i) ∘ Sum.inl) hu hl
  refine ⟨U,A,ha,hu,hb,hl,fun w hw => ?_⟩
  obtain ⟨hn,h1,-,-,-,-,hc,-,hfaith⟩ := Along.trace_properties hd w
  obtain ⟨hv,heq,htrace⟩ := hq w hw
  refine ⟨hn,h1,hfaith,hc,hv,heq,htrace,fun _ hZ => ?_⟩
  exact ⟨fun v => Along.insert_class hZ 0 0 (A v),
    Along.model_corner hZ hd w f (fun v => Along.quotient w (A v)) hv heq⟩

end BoundaryDomains.FiniteTest
