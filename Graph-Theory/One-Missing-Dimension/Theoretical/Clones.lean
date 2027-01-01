import Theoretical.Deck
import Statement.Fifteen

/-! Counting labels and removing weights by independent copies. -/

noncomputable section
namespace Fifteen
open Module Submodule LinearMap
open scoped InnerProductSpace ComplexConjugate Classical
open PackingToRank (Space)

variable {E D F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

open PackingToRank (IsPacking packingRank le_packingRank_iff)

variable {X I : Type} (P : I → Formula X)

structure Assignment (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  main : Deck (Main P) → Submodule ℂ E
  aux : Test P → Deck Aux → Submodule ℂ E
  data : I → Submodule ℂ E

namespace Assignment
variable {P} (Y : Assignment P E)

def test (t : Test P) := Y.aux t (.inl 0)

def entry : Label P → Submodule ℂ E
  | .inl u => Y.main u
  | .inr (.inl (t,u)) => Y.aux t u
  | .inr (.inr i) => Y.data i

structure Valid : Prop where
  main : Compatible (wiring P) Y.main
  aux : ∀ t, Compatible starSite (Y.aux t)
  link : ∀ ⦃t u⦄, Link P t u → Y.test t ⟂ Y.main u
  off : ∀ i a, a ∉ (P i).recordSupport → Y.data i ⟂ Y.main (.inl a)
  step : ∀ i k, Y.data i ⟂ Y.main (stepOut P i k)
  sign : ∀ i, Y.data i ⟂ Y.test (.inr (.inr i))

omit [FiniteDimensional ℂ E] in
theorem valid_iff :
    Y.Valid ↔ ∀ ⦃u v⦄, Edge P u v → Y.entry u ⟂ Y.entry v := by
  constructor
  · rintro h u v e
    cases e with
    | main e => exact h.main e
    | aux t e => exact h.aux t e
    | link e => exact h.link e
    | off i a ha => exact h.off i a ha
    | step i k => exact h.step i k
    | sign i => exact h.sign i
  · intro h
    exact ⟨fun {_ _} e => h (.main e), fun t {_ _} e => h (.aux t e), fun {_ _} e => h (.link e),
      fun i a ha => h (.off i a ha),fun i k => h (.step i k),fun i => h (.sign i)⟩

omit [FiniteDimensional ℂ E] in
theorem lift (h : Y.Valid) (B : ℕ) :
    IsPacking (graph P B) (fun v => Y.entry (label P v)) := by
  intro x y e
  rcases e with e|e
  · exact Y.valid_iff.mp h e
  · exact (Y.valid_iff.mp h e).symm

omit [FiniteDimensional ℂ E] in
/-- One may take the span of each entire class of clones, including a
zero-dimensional class. Every pair of spans joined by an edge is orthogonal. -/
theorem collapse {B} {W : Vertex P B → Submodule ℂ E} (h : IsPacking (graph P B) W) :
    ∃ Y : Assignment P E, Y.Valid ∧ ∀ v, W v ≤ Y.entry (label P v) := by
  let A (u : Label P) := ⨆ v : {v // label P v = u}, W v.val
  let Z : Assignment P E :=
    ⟨fun u => A (mainNode P u), fun t u => A (auxNode P t u), fun i => A (dataNode P i)⟩
  have ez (u) : Z.entry u = A u := by rcases u with _ | (⟨_,_⟩|_) <;> rfl
  refine ⟨Z,Z.valid_iff.mpr ?_,fun v => ?_⟩
  · intro u v e
    rw [ez,ez]
    apply isOrtho_iSup_left.mpr
    intro x
    apply isOrtho_iSup_right.mpr
    intro y
    exact h (u := x.val) (v := y.val) (Or.inl (by rw [x.property,y.property]; exact e))
  · rw [ez]
    exact le_iSup (fun w : {w // label P w = label P v} => W w.val) ⟨v,rfl⟩

variable [Fintype X] [Fintype I]

def gap := deficit (wiring P) Y.main + ∑ t, deficit starSite (Y.aux t)
def controls := deckScore (wiring P) Y.main + ∑ t, deckScore starSite (Y.aux t)
def dataScore := ∑ i, (P i).weight * finrank ℂ (Y.data i)
def score (B : ℕ) := B*Y.controls + 15*Y.dataScore

omit [FiniteDimensional ℂ E] in
theorem clone_score (B) :
    ∑ v : Vertex P B, finrank ℂ (Y.entry (label P v)) = Y.score B := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type,Fintype.sum_sigma]
  have h₁ : ∀ s : Stub P, (∑ k : Fin B, finrank ℂ (Y.entry (label P (.inl (s,k))))) =
      B * finrank ℂ (Y.entry (stubLabel P s)) := by
    intro s
    change (∑ _ : Fin B, finrank ℂ (Y.entry (stubLabel P s))) = _
    simp
  have h₂ : ∀ i, (∑ k : Fin (15*(P i).weight),
      finrank ℂ (Y.entry (label P (B := B) (.inr ⟨i,k⟩)))) =
      15 * ((P i).weight * finrank ℂ (Y.data i)) := by
    intro i
    change (∑ _ : Fin (15*(P i).weight), finrank ℂ (Y.data i)) = _
    simp [mul_assoc]
  simp_rw [h₁,h₂]
  rw [← Finset.mul_sum,← Finset.mul_sum,Fintype.sum_sum_type,Fintype.sum_prod_type]
  rfl

theorem account (h : Y.Valid) : Y.controls + Y.gap = panels P * finrank ℂ E := by
  unfold controls gap
  rw [add_add_add_comm,h.main.score,← Finset.sum_add_distrib]
  simp_rw [fun t => (h.aux t).score]
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← mul_assoc,← add_mul]
  rfl

omit [FiniteDimensional ℂ E] in
theorem gap_main : deficit (wiring P) Y.main ≤ Y.gap := Nat.le_add_right _ _

omit [FiniteDimensional ℂ E] in
theorem gap_aux (t) : deficit starSite (Y.aux t) ≤ Y.gap := by
  exact (Finset.single_le_sum (f := fun u => deficit starSite (Y.aux u))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans (Nat.le_add_left _ _)

end Assignment

variable [Fintype X] [Fintype I]

theorem weighted_iff {r m B} :
    r ≤ packingRank (graph P B) m ↔
      ∃ Y : Assignment P (Space m), Y.Valid ∧ r ≤ Y.score B := by
  rw [le_packingRank_iff]
  constructor
  · rintro ⟨W,hw,hr⟩
    obtain ⟨Y,hy,hsub⟩ := Assignment.collapse hw
    refine ⟨Y,hy,hr.trans ?_⟩
    rw [← Y.clone_score]
    exact Finset.sum_le_sum (fun v _ => finrank_mono (hsub v))
  · rintro ⟨Y,hy,hr⟩
    exact ⟨_,Y.lift hy B,hr.trans_eq (Y.clone_score B).symm⟩

theorem labels_card : Fintype.card (Label P) =
    15 + 20 * Fintype.card (Main P) + 295 * Fintype.card (Test P) + Fintype.card I := by
  simp only [Label,Deck,Aux,Axis,Extra,Answer,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool]
  ring

theorem stubs_card : Fintype.card (Stub P) = 15 * panels P := by
  simp only [Stub,Ticket,Aux,Axis,Extra,Seat,Answer,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,panels]
  ring

theorem vertex_card (B : ℕ) : Fintype.card (Vertex P B) = 15 * Q P B := by
  rw [Fintype.card_sum,Fintype.card_prod,stubs_card,Fintype.card_fin,Fintype.card_sigma]
  simp_rw [Fintype.card_fin,← Finset.mul_sum]
  unfold Q weights
  ring

end Fifteen
end
