import Theoretical.Outputs

/-! Accounting once per panel occurrence. The total deficit governs every individual reader. -/

noncomputable section
namespace Fifteen
open Module Submodule LinearMap
open scoped InnerProductSpace ComplexConjugate Classical
open PackingToRank (Space)

variable {E D F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

variable {R : Type} {S : R → Site} {Y : Deck R → Submodule ℂ E}

def Starred (S : R → Site) : Prop :=
  ∀ i, i ≠ 0 → ∃ r, (S r).i = 0 ∧ (S r).j = i

def Compatible (S : R → Site) (Y : Deck R → Submodule ℂ E) : Prop :=
  ∀ ⦃x y⦄, DeckEdge S x y → Y x ⟂ Y y

def baseSum (Y : Deck R → Submodule ℂ E) := ∑ i : Axis, finrank ℂ (Y (.inl i))
def panelSum (S : R → Site) (Y : Deck R → Submodule ℂ E) (r : R) (p : Prompt) :=
  ∑ u : Seat, finrank ℂ (Y (seat S r p u))

def controlCount (R : Type) [Fintype R] := 1 + Fintype.card R * 5

def deckScore [Fintype R] (S : R → Site) (Y : Deck R → Submodule ℂ E) :=
  ∑ t : Ticket R, finrank ℂ (Y (owner S t))

def deficit [Fintype R] (S : R → Site) (Y : Deck R → Submodule ℂ E) :=
  (finrank ℂ E - baseSum Y) +
    ∑ r, ∑ k : Extra, (finrank ℂ E - panelSum S Y r (some k))

namespace Compatible
variable (h : Compatible S Y)
include h

omit [FiniteDimensional ℂ E] in
theorem axes : Pairwise (fun i j => Y (.inl i) ⟂ Y (.inl j)) :=
  fun {i j} hij => h (.axis i j hij)

omit [FiniteDimensional ℂ E] in
theorem panel (r) (p : Prompt) :
    Pairwise (fun u v => Y (seat S r p u) ⟂ Y (seat S r p v)) := by
  intro u v huv
  cases p with
  | none =>
    have e (w : Seat) : seat S r none w = .inl ((S r).layout w) := by cases w <;> rfl
    rw [e,e]
    exact h.axes ((S r).layout.injective.ne huv)
  | some k => exact h (.panel r k u v huv)

theorem base_le : baseSum Y ≤ finrank ℂ E := by
  rw [baseSum, ← PackingToRank.dim_iSup_ortho h.axes]
  exact finrank_le _

theorem panel_le (r p) : panelSum S Y r p ≤ finrank ℂ E := by
  rw [panelSum, ← PackingToRank.dim_iSup_ortho (h.panel r p)]
  exact finrank_le _

variable [Fintype R] {δ : ℕ}

theorem score : deckScore S Y + deficit S Y = controlCount R * finrank ℂ E := by
  have hs : deckScore S Y = baseSum Y + ∑ r, ∑ k : Extra, panelSum S Y r (some k) := by
    simp only [deckScore, Fintype.sum_sum_type, Fintype.sum_prod_type, owner, baseSum, panelSum]
    rfl
  rw [hs,deficit,add_add_add_comm,Nat.add_sub_of_le h.base_le,← Finset.sum_add_distrib]
  have eq (r : R) : (∑ k : Extra, panelSum S Y r (some k)) +
      (∑ k : Extra, (finrank ℂ E - panelSum S Y r (some k))) = 5 * finrank ℂ E := by
    rw [← Finset.sum_add_distrib]
    simp [Nat.add_sub_of_le (h.panel_le r _),Extra]
  simp_rw [eq]
  simp [controlCount,add_mul,mul_assoc]

omit [FiniteDimensional ℂ E] h in
theorem base_budget (hd : deficit S Y ≤ δ) : finrank ℂ E ≤ baseSum Y + δ := by
  unfold deficit at hd
  omega

omit [FiniteDimensional ℂ E] h in
theorem budget (hd : deficit S Y ≤ δ) (r : R) (p : Prompt) :
    finrank ℂ E ≤ panelSum S Y r p + δ := by
  cases p with
  | none =>
    have e : panelSum S Y r none = baseSum Y := by
      unfold panelSum baseSum
      exact Equiv.sum_comp (S r).layout (fun i => finrank ℂ (Y (.inl i)))
    rw [e]
    exact base_budget hd
  | some k =>
    have e : finrank ℂ E - panelSum S Y r (some k) ≤ deficit S Y := by
      apply le_trans _ (Nat.le_add_left _ _)
      apply le_trans _ (Finset.single_le_sum (f := fun r =>
        ∑ k : Extra, (finrank ℂ E - panelSum S Y r (some k))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
      exact Finset.single_le_sum (f := fun k : Extra =>
        finrank ℂ E - panelSum S Y r (some k)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega

def reader (h : Compatible S Y) (hd : deficit S Y ≤ δ) (r : R) : Reader E δ where
  panel p := ⟨fun u => Y (seat S r p u), h.panel r p⟩
  publicAxes _ _ _ := rfl
  conflict i j a b hh := h (.cross r i j a b hh)
  budget := budget hd r

theorem compare (hd : deficit S Y ≤ δ) (star : Starred S) (i j : Axis) :
    finrank ℂ (Y (.inl i)) ≤ finrank ℂ (Y (.inl j)) + 92*δ := by
  have hi (k : Axis) :
      finrank ℂ (Y (.inl k)) ≤ finrank ℂ (Y (.inl 0)) + 46*δ ∧
      finrank ℂ (Y (.inl 0)) ≤ finrank ℂ (Y (.inl k)) + 46*δ := by
    by_cases he : k = 0
    · subst k; omega
    obtain ⟨r,h₁,h₂⟩ := star k he
    rw [← h₁, ← h₂]
    exact ⟨(h.reader hd r).axis_bound true, (h.reader hd r).axis_bound false⟩
  have := hi i
  have := hi j
  omega

theorem balanced (hd : deficit S Y ≤ δ) (star : Starred S) {d}
    (he : finrank ℂ E = 15*d) (i : Axis) :
    d ≤ finrank ℂ (Y (.inl i)) + 93*δ ∧ finrank ℂ (Y (.inl i)) ≤ d + 93*δ := by
  have u := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h.compare hd star j i)
  have v := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h.compare hd star i j)
  have ht := base_budget hd
  have hb := h.base_le
  unfold baseSum at ht hb
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at u
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at v
  omega

theorem decode (hd : deficit S Y ≤ δ) (star : Starred S)
    (he : finrank ℂ E = 15*finrank ℂ D) :
    ∃ (L : Frame D E) (U : R → Iso D),
      (∀ i, Loss (L.block i) (Y (.inl i)) (93*δ)) ∧
      ∀ r b, Loss (L.graph (S r) (U r) b) (Y (output r b)) (235*δ) := by
  obtain ⟨L,hL⟩ := repair he (fun i => Y (.inl i)) h.axes (h.balanced hd star he)
  choose U hu using fun r => (h.reader hd r).read L (S r) (hL (S r).i).1 (hL (S r).j).2
  exact ⟨L,U,fun i => (hL i).1,hu⟩

end Compatible

end Fifteen
end
