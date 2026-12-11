import Theoretical.Source.ProjectionCoverCounting

/-! # Concrete repeated projection-game data and balanced fibers

This constructs the actual product game, proves coordinatewise acceptance and
perfect completeness, and derives exact repeated question-fiber counts. It does
not assume or prove parallel-repetition soundness: that separate theorem must
be imported and verified against this very game experiment.
-/
namespace NuSeal.Exploration.ProjectionGameRepetition
open scoped BigOperators
open ProjectionCover

/-- Fiber decomposition of a coordinatewise finite map. -/
def fiberEquiv {E q t : Nat} (f : Fin E → Fin q) (y : Fin t → Fin q) :
    {x : Fin t → Fin E // (fun i => f (x i))=y} ≃ ((i : Fin t) → {e : Fin E // f e=y i}) where
  toFun x i := ⟨x.val i,congrFun x.property i⟩
  invFun z := ⟨fun i => (z i).val,funext (fun i => (z i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem product_fiber_card {E q t d : Nat} (f : Fin E → Fin q)
    (hf : ∀ y, (Finset.univ.filter (fun e => f e=y)).card=d) (y : Fin t → Fin q) :
    (Finset.univ.filter (fun x : Fin t → Fin E => (fun i => f (x i))=y)).card=d^t := by
  rw [←Fintype.card_subtype]
  rw [Fintype.card_congr (fiberEquiv f y),Fintype.card_pi]
  simp only [Fintype.card_subtype,hf]
  simp

/-- Encode all repeated coordinates with the existing finite-function codec. -/
def repeated {q m n E : Nat} (g : Game q q m n E) (t : Nat) :
    Game (q^t) (q^t) (m^t) (n^t) (E^t) where
  left e := finFunctionFinEquiv (fun i : Fin t => g.left (finFunctionFinEquiv.symm e i))
  right e := finFunctionFinEquiv (fun i : Fin t => g.right (finFunctionFinEquiv.symm e i))
  project e a := finFunctionFinEquiv (fun i : Fin t =>
    g.project (finFunctionFinEquiv.symm e i) (finFunctionFinEquiv.symm a i))

@[simp] theorem repeat_project_iff {q m n E t : Nat} (g : Game q q m n E)
    (edges : Fin t → Fin E) (answer : Fin t → Fin n) (label : Fin t → Fin m) :
    (repeated g t).project (finFunctionFinEquiv edges) (finFunctionFinEquiv answer) =
      finFunctionFinEquiv label ↔ ∀ i, g.project (edges i) (answer i)=label i := by
  simp only [repeated,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq,funext_iff]

def repeatedLabel {q m t : Nat} (label : Fin q → Fin m) : Fin (q^t) → Fin (m^t) :=
  fun question => finFunctionFinEquiv (fun i : Fin t => label (finFunctionFinEquiv.symm question i))

theorem repeat_complete {q m n E : Nat} (g : Game q q m n E) (t : Nat)
    (left : Fin q → Fin m) (right : Fin q → Fin n)
    (hconsistent : ∀ e, g.project e (right (g.right e))=left (g.left e)) :
    ∀ e, (repeated g t).project e (repeatedLabel right ((repeated g t).right e))=
      repeatedLabel left ((repeated g t).left e) := by
  intro e
  simp only [repeated,repeatedLabel,Equiv.symm_apply_apply]
  apply congrArg finFunctionFinEquiv
  funext i
  exact hconsistent _

/-- Exact coordinate reindexing of a repeated question fiber. -/
def encodedFiberEquiv {E q t : Nat} (f : Fin E → Fin q) (y : Fin (q^t)) :
    {x : Fin (E^t) // finFunctionFinEquiv (fun i : Fin t => f (finFunctionFinEquiv.symm x i))=y} ≃
      {x : Fin t → Fin E // (fun i => f (x i))=finFunctionFinEquiv.symm y} where
  toFun x := ⟨finFunctionFinEquiv.symm x.val,by
    have h := congrArg finFunctionFinEquiv.symm x.property
    simpa only [Equiv.symm_apply_apply] using h⟩
  invFun x := ⟨finFunctionFinEquiv x.val,by
    simp only [Equiv.symm_apply_apply,x.property,Equiv.apply_symm_apply]⟩
  left_inv x := by apply Subtype.ext; exact Equiv.apply_symm_apply _ _
  right_inv x := by apply Subtype.ext; exact Equiv.symm_apply_apply _ _

theorem encoded_product_fiber_card {E q t d : Nat} (f : Fin E → Fin q)
    (hf : ∀ y, (Finset.univ.filter (fun e => f e=y)).card=d) (y : Fin (q^t)) :
    (Finset.univ.filter (fun x : Fin (E^t) =>
      finFunctionFinEquiv (fun i : Fin t => f (finFunctionFinEquiv.symm x i))=y)).card=d^t := by
  rw [←Fintype.card_subtype,Fintype.card_congr (encodedFiberEquiv f y),Fintype.card_subtype]
  exact product_fiber_card f hf _

/-- Balance survives every fixed repetition, with exact degree d^t. -/
theorem repeat_balanced {q m n E d : Nat} (g : Game q q m n E) (t : Nat) (hbal : Balanced g d) :
    Balanced (repeated g t) (d^t) := by
  constructor
  · intro y
    exact encoded_product_fiber_card g.left hbal.1 y
  · intro y
    exact encoded_product_fiber_card g.right hbal.2 y

end NuSeal.Exploration.ProjectionGameRepetition

#print axioms NuSeal.Exploration.ProjectionGameRepetition.repeat_project_iff
#print axioms NuSeal.Exploration.ProjectionGameRepetition.repeat_complete
#print axioms NuSeal.Exploration.ProjectionGameRepetition.repeat_balanced
