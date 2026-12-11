import Theoretical.Transfer.SmallPartitionSystem

/-! # Concrete projection-game incidence and local cover decoding

The two sides of each game edge use complementary parts from the explicit
small partition system. A satisfying labeling gives an exact cover. Conversely,
a cover having at most L incident selected columns on an edge contains a
compatible selected pair on that edge. These are finite construction proofs,
not a postulated gap-reduction theorem or PCP theorem.
-/
namespace NuSeal.Exploration.ProjectionCover
open SmallPartitionSystem

structure Game (leftCount rightCount leftLabels rightLabels edges : Nat) where
  left : Fin edges → Fin leftCount
  right : Fin edges → Fin rightCount
  project : Fin edges → Fin rightLabels → Fin leftLabels

abbrev Column (a b m n : Nat) := (Fin a × Fin m) ⊕ (Fin b × Fin n)

def incident {a b m n E : Nat} (g : Game a b m n E) (e : Fin E) : Column a b m n → Bool
  | .inl (v,_) => v == g.left e
  | .inr (w,_) => w == g.right e

def columnPart {a b m n E : Nat} (g : Game a b m n E) (e : Fin E) : Column a b m n → Fin m × Bool
  | .inl (_,x) => (x,true)
  | .inr (_,y) => (g.project e y,false)

def incidence {a b m n E : Nat} (g : Game a b m n E) (e : Fin E)
    (s : Finset (Fin m)) (c : Column a b m n) : Bool :=
  incident g e c && part s (columnPart g e c)

def localColumns {a b m n E : Nat} (g : Game a b m n E) (e : Fin E)
    (F : Finset (Column a b m n)) : Finset (Column a b m n) := F.filter (fun c => incident g e c=true)

def localParts {a b m n E : Nat} (g : Game a b m n E) (e : Fin E)
    (F : Finset (Column a b m n)) : Finset (Fin m × Bool) :=
  (localColumns g e F).image (columnPart g e)

theorem localParts_card_le {a b m n E : Nat} (g : Game a b m n E) (e : Fin E)
    (F : Finset (Column a b m n)) : (localParts g e F).card≤(localColumns g e F).card :=
  Finset.card_image_le

@[simp] theorem mem_localParts_true {a b m n E : Nat} (g : Game a b m n E) (e : Fin E)
    (F : Finset (Column a b m n)) (x : Fin m) :
    (x,true)∈localParts g e F ↔ Sum.inl (g.left e,x)∈F := by
  simp only [localParts,Finset.mem_image,localColumns,Finset.mem_filter]
  constructor
  · rintro ⟨c,⟨hc,hi⟩,he⟩
    cases c with
    | inl v =>
      obtain ⟨v,y⟩ := v
      simp only [incident,beq_iff_eq] at hi
      have hy := (Prod.mk.inj he).1
      subst v
      subst y
      exact hc
    | inr w => simp [columnPart] at he
  · intro hx
    exact ⟨.inl (g.left e,x),⟨hx,by simp [incident]⟩,rfl⟩

@[simp] theorem mem_localParts_false {a b m n E : Nat} (g : Game a b m n E) (e : Fin E)
    (F : Finset (Column a b m n)) (x : Fin m) :
    (x,false)∈localParts g e F ↔ ∃ y, Sum.inr (g.right e,y)∈F ∧ g.project e y=x := by
  simp only [localParts,Finset.mem_image,localColumns,Finset.mem_filter]
  constructor
  · rintro ⟨c,⟨hc,hi⟩,he⟩
    cases c with
    | inl v => simp [columnPart] at he
    | inr w =>
      obtain ⟨w,y⟩ := w
      simp only [incident,beq_iff_eq] at hi
      subst w
      exact ⟨y,hc,(Prod.mk.inj he).1⟩
  · rintro ⟨y,hy,he⟩
    exact ⟨.inr (g.right e,y),⟨hy,by simp [incident]⟩,by simp [columnPart,he]⟩

/-- Cover every point in the independently generated universe for this edge. -/
def CoversEdge {a b m n E : Nat} (g : Game a b m n E) (L : Nat) (e : Fin E)
    (F : Finset (Column a b m n)) : Prop :=
  ∀ s∈points m L, ∃ c∈F, incidence g e s c=true

theorem cover_projects_to_parts {a b m n E L : Nat} (g : Game a b m n E) (e : Fin E)
    (F : Finset (Column a b m n)) (hcover : CoversEdge g L e F) :
    ∀ s∈points m L, ∃ c∈localParts g e F, part s c=true := by
  intro s hs
  obtain ⟨c,hc,hit⟩ := hcover s hs
  have hh := Bool.and_eq_true_iff.mp hit
  exact ⟨columnPart g e c,Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨hc,hh.1⟩,rfl⟩,hh.2⟩

/-- A small local cover yields actual compatible labels among the selected
columns. This is the list-decoding step of the ordinary-cover NO proof. -/
theorem small_edge_cover_decodes {a b m n E L : Nat} (g : Game a b m n E) (e : Fin E)
    (F : Finset (Column a b m n)) (hsmall : (localColumns g e F).card≤L)
    (hcover : CoversEdge g L e F) :
    ∃ x y, Sum.inl (g.left e,x)∈F ∧ Sum.inr (g.right e,y)∈F ∧ g.project e y=x := by
  obtain ⟨x,hxfalse,hxtrue⟩ := small_cover_contains_pair (localParts g e F)
    ((localParts_card_le g e F).trans hsmall) (cover_projects_to_parts g e F hcover)
  obtain ⟨y,hy,he⟩ := (mem_localParts_false g e F x).mp hxfalse
  exact ⟨x,y,(mem_localParts_true g e F x).mp hxtrue,hy,he⟩

/-- The proposed YES family selects one label for each question on each side. -/
def chosenColumns {a b m n : Nat} (leftLabel : Fin a → Fin m) (rightLabel : Fin b → Fin n) :
    Finset (Column a b m n) :=
  (Finset.univ.image (fun v => Sum.inl (v,leftLabel v))) ∪
    (Finset.univ.image (fun w => Sum.inr (w,rightLabel w)))

@[simp] theorem mem_chosen_left {a b m n : Nat} (leftLabel : Fin a → Fin m) (rightLabel : Fin b → Fin n)
    (v : Fin a) (x : Fin m) : Sum.inl (v,x)∈chosenColumns leftLabel rightLabel ↔ leftLabel v=x := by
  simp [chosenColumns]

@[simp] theorem mem_chosen_right {a b m n : Nat} (leftLabel : Fin a → Fin m) (rightLabel : Fin b → Fin n)
    (w : Fin b) (y : Fin n) : Sum.inr (w,y)∈chosenColumns leftLabel rightLabel ↔ rightLabel w=y := by
  simp [chosenColumns]

theorem chosenColumns_card {a b m n : Nat} (leftLabel : Fin a → Fin m) (rightLabel : Fin b → Fin n) :
    (chosenColumns leftLabel rightLabel).card=a+b := by
  unfold chosenColumns
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective,Finset.card_image_of_injective]
    · simp
    · intro v w he
      exact (Prod.mk.inj (Sum.inr.inj he)).1
    · intro v w he
      exact (Prod.mk.inj (Sum.inl.inj he)).1
  · apply Finset.disjoint_left.mpr
    intro c hc hd
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨w,_,he⟩ := Finset.mem_image.mp hd
    contradiction

/-- Perfect game completeness becomes exact coverage, including disjointness. -/
theorem chosenColumns_exact {a b m n E : Nat} (g : Game a b m n E)
    (leftLabel : Fin a → Fin m) (rightLabel : Fin b → Fin n)
    (hconsistent : ∀ e, g.project e (rightLabel (g.right e))=leftLabel (g.left e))
    (e : Fin E) (s : Finset (Fin m)) :
    ∃! c, c∈chosenColumns leftLabel rightLabel ∧ incidence g e s c=true := by
  let x := leftLabel (g.left e)
  by_cases hx : x∈s
  · have hxbase : leftLabel (g.left e)∈s := hx
    refine ⟨.inl (g.left e,x),⟨by simp [x],by simp [incidence,incident,columnPart,part,hx]⟩,?_⟩
    intro c hc
    cases c with
    | inl v =>
      obtain ⟨v,y⟩ := v
      have hv := (Bool.and_eq_true_iff.mp hc.2).1
      simp only [incident,beq_iff_eq] at hv
      subst v
      have hy := (mem_chosen_left leftLabel rightLabel _ _).mp hc.1
      subst y
      rfl
    | inr w =>
      obtain ⟨w,y⟩ := w
      have hw := (Bool.and_eq_true_iff.mp hc.2).1
      simp only [incident,beq_iff_eq] at hw
      subst w
      have hy := (mem_chosen_right leftLabel rightLabel _ _).mp hc.1
      subst y
      have hh := hc.2
      simp [incidence,incident,columnPart,part,hconsistent,hxbase] at hh
  · have hxbase : leftLabel (g.left e)∉s := hx
    refine ⟨.inr (g.right e,rightLabel (g.right e)),⟨by simp,?_⟩,?_⟩
    · simp [incidence,incident,columnPart,part,hconsistent,hxbase]
    · intro c hc
      cases c with
      | inl v =>
        obtain ⟨v,y⟩ := v
        have hv := (Bool.and_eq_true_iff.mp hc.2).1
        simp only [incident,beq_iff_eq] at hv
        subst v
        have hy := (mem_chosen_left leftLabel rightLabel _ _).mp hc.1
        subst y
        have hh := hc.2
        simp [incidence,incident,columnPart,part,hxbase] at hh
      | inr w =>
        obtain ⟨w,y⟩ := w
        have hw := (Bool.and_eq_true_iff.mp hc.2).1
        simp only [incident,beq_iff_eq] at hw
        subst w
        have hy := (mem_chosen_right leftLabel rightLabel _ _).mp hc.1
        subst y
        rfl

end NuSeal.Exploration.ProjectionCover

#print axioms NuSeal.Exploration.ProjectionCover.small_edge_cover_decodes
#print axioms NuSeal.Exploration.ProjectionCover.chosenColumns_exact
#print axioms NuSeal.Exploration.ProjectionCover.chosenColumns_card
