import Theoretical.Source.ProjectionCover

/-! # Balanced-game counting for the explicit cover construction

Uniform question marginals are stated as exact finite fiber cardinalities.
They imply that a cover with at most 32 times the YES threshold has at least
half its edges incident to at most 128 selected columns. These are counting
identities about the actual incidence data, not gap-source assumptions.
-/
namespace NuSeal.Exploration.ProjectionCover
open scoped BigOperators

variable {q m n E d : Nat}

/-- The two question spaces have the same size, and both maps are d-to-one. -/
def Balanced (g : Game q q m n E) (d : Nat) : Prop :=
  (∀ v, (Finset.univ.filter (fun e => g.left e=v)).card=d) ∧
  (∀ w, (Finset.univ.filter (fun e => g.right e=w)).card=d)

theorem balanced_edge_count (g : Game q q m n E) (hbal : Balanced g d) : E=d*q := by
  have h : (∑ v : Fin q, (Finset.univ.filter (fun e => g.left e=v)).card)=E := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  simpa [hbal.1,Nat.mul_comm] using h.symm

theorem incident_fiber_count (g : Game q q m n E) (hbal : Balanced g d) (c : Column q q m n) :
    (Finset.univ.filter (fun e => incident g e c=true)).card=d := by
  cases c with
  | inl v =>
    have he : (Finset.univ.filter (fun e => incident g e (.inl v)=true)) =
        Finset.univ.filter (fun e => g.left e=v.1) := by
      ext e
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      change (v.1 == g.left e)=true ↔ g.left e=v.1
      rw [beq_iff_eq,eq_comm]
    rw [he]
    exact hbal.1 v.1
  | inr w =>
    have he : (Finset.univ.filter (fun e => incident g e (.inr w)=true)) =
        Finset.univ.filter (fun e => g.right e=w.1) := by
      ext e
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      change (w.1 == g.right e)=true ↔ g.right e=w.1
      rw [beq_iff_eq,eq_comm]
    rw [he]
    exact hbal.2 w.1

/-- Double count incidences between selected columns and game edge occurrences. -/
theorem sum_localColumns_card (g : Game q q m n E) (hbal : Balanced g d)
    (F : Finset (Column q q m n)) :
    (∑ e : Fin E, (localColumns g e F).card)=d*F.card := by
  simp only [localColumns,Finset.card_filter]
  rw [Finset.sum_comm]
  have he : ∀ c, (∑ e : Fin E, if incident g e c=true then 1 else 0)=d := by
    intro c
    simpa only [Finset.card_filter] using incident_fiber_count g hbal c
  simp [he,Nat.mul_comm]

def smallEdges (g : Game q q m n E) (F : Finset (Column q q m n)) : Finset (Fin E) :=
  Finset.univ.filter (fun e => (localColumns g e F).card≤128)

/-- The constant 128 is fixed once for the factor-32 source gap. -/
theorem at_least_half_edges_small (g : Game q q m n E) (hbal : Balanced g d)
    (F : Finset (Column q q m n)) (hF : F.card≤32*(q+q)) :
    E≤2*(smallEdges g F).card := by
  let bad : Finset (Fin E) := Finset.univ.filter (fun e => ¬(localColumns g e F).card≤128)
  have hpartition : (smallEdges g F).card+bad.card=E := by
    simpa only [smallEdges,bad,Finset.card_univ,Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun e : Fin E => (localColumns g e F).card≤128)
  have hbad : 129*bad.card≤∑ e : Fin E, (localColumns g e F).card := by
    calc
      129*bad.card = ∑ _e∈bad, 129 := by simp [Nat.mul_comm]
      _ ≤ ∑ e∈bad, (localColumns g e F).card := by
        apply Finset.sum_le_sum
        intro e he
        have hh := (Finset.mem_filter.mp he).2
        omega
      _ ≤ ∑ e : Fin E, (localColumns g e F).card := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (by intros; omega)
  rw [sum_localColumns_card g hbal F] at hbad
  have hedge := balanced_edge_count g hbal
  have hf := Nat.mul_le_mul_left d hF
  nlinarith

def leftCandidates (F : Finset (Column q q m n)) (v : Fin q) : Finset (Fin m) :=
  Finset.univ.filter (fun x => Sum.inl (v,x)∈F)

def rightCandidates (F : Finset (Column q q m n)) (w : Fin q) : Finset (Fin n) :=
  Finset.univ.filter (fun y => Sum.inr (w,y)∈F)

@[simp] theorem mem_leftCandidates (F : Finset (Column q q m n)) (v : Fin q) (x : Fin m) :
    x∈leftCandidates F v ↔ Sum.inl (v,x)∈F := by simp [leftCandidates]

@[simp] theorem mem_rightCandidates (F : Finset (Column q q m n)) (w : Fin q) (y : Fin n) :
    y∈rightCandidates F w ↔ Sum.inr (w,y)∈F := by simp [rightCandidates]

theorem leftCandidates_card_le (g : Game q q m n E) (F : Finset (Column q q m n)) (e : Fin E) :
    (leftCandidates F (g.left e)).card≤(localColumns g e F).card := by
  apply Finset.card_le_card_of_injOn (fun x => Sum.inl (g.left e,x))
  · intro x hx
    exact Finset.mem_filter.mpr ⟨(mem_leftCandidates F _ x).mp hx, by simp [incident]⟩
  · intro x hx y hy he
    exact (Prod.mk.inj (Sum.inl.inj he)).2

theorem rightCandidates_card_le (g : Game q q m n E) (F : Finset (Column q q m n)) (e : Fin E) :
    (rightCandidates F (g.right e)).card≤(localColumns g e F).card := by
  apply Finset.card_le_card_of_injOn (fun y => Sum.inr (g.right e,y))
  · intro y hy
    exact Finset.mem_filter.mpr ⟨(mem_rightCandidates F _ y).mp hy, by simp [incident]⟩
  · intro x hx y hy he
    exact (Prod.mk.inj (Sum.inr.inj he)).2

end NuSeal.Exploration.ProjectionCover

#print axioms NuSeal.Exploration.ProjectionCover.sum_localColumns_card
#print axioms NuSeal.Exploration.ProjectionCover.at_least_half_edges_small
