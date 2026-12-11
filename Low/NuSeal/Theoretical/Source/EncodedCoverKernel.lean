import Theoretical.Source.EncodedCoverFinite

/-! Constant-size Boolean kernel for the exact canonical repeated-game cover.
The only variable-size input work is delegated to already proved atomic
rotation/relation readers. The kernel reproduces the original ordered finite
search, rather than selecting an arbitrary satisfying pair. -/
set_option maxRecDepth 8000
set_option maxHeartbeats 400000
noncomputable section
namespace NuSeal.Exploration.EncodedCover
open Complexity RegularConstraintGame ProjectionCover ProjectionGameRepetition

/-- Same pair order and same all-zero fallback as the semantic construction. -/
def repair {A : Nat} (hA : 0<A) (table : Fin A → Fin A → Bool)
    (a : Fin (A*A)) : Fin A × Fin A :=
  let p := finProdFinEquiv.symm a
  if table p.1 p.2 then p else
    ((pairList A).find? (fun p => table p.1 p.2)).getD (⟨0,hA⟩,⟨0,hA⟩)

@[simp] theorem repair_eq {V D A : Nat} (g : Data V D A) (hA : 0<A)
    (p : Fin (V*D)) (a : Fin (A*A)) :
    repair hA (g.constraint p) a = validPair g hA p a := rfl

abbrev AnswerChoice (A t : Nat) := Fin (A^t) ⊕ Fin ((A*A)^t)

/-- All non-numerical row/column fields range over one input-independent finite type. -/
abbrev Mode (A D t : Nat) :=
  (Fin t → Fin 2) × (Fin t → Fin D) × Finset (Fin (A^t)) × AnswerChoice A t

/-- The finite kernel needs exactly t local A² truth tables and t incidence flags. -/
abbrev Feature (A t : Nat) := (Fin t × Fin A × Fin A) ⊕ Fin t

def kernel {A D t : Nat} (hA : 0<A) (m : Mode A D t) (f : Feature A t → Bool) : Bool :=
  let incident := decide (∀ i, f (.inr i)=true)
  match m.2.2.2 with
  | .inl a => incident && SmallPartitionSystem.part m.2.2.1 (a,true)
  | .inr b =>
    let p : Fin t → Fin A := fun i =>
      let pair := repair hA (fun a b => f (.inl (i,a,b))) (finFunctionFinEquiv.symm b i)
      if m.1 i=0 then pair.1 else pair.2
    incident && SmallPartitionSystem.part m.2.2.1 (finFunctionFinEquiv p,false)

/-- A checked finite-table composition; the required leaves are single local
constraint and endpoint-equality bits, never the desired cover bit itself. -/
theorem kernel_mem_FP {A D t : Nat} (hA : 0<A) (m : Mode A D t)
    (f : Feature A t → List Bool → Bool)
    (hf : ∀ i, (fun z => [f i z]) ∈ FP) :
    (fun z => [kernel hA m (fun i => f i z)]) ∈ FP :=
  fintype_bool_map_mem_FP f hf (fun v => [kernel hA m v])

/-- Public row descriptor and public column descriptor for the semantic game. -/
def semanticColumn {q A t : Nat} (questions : Fin t → Fin q) (a : AnswerChoice A t) :
    Column (q^t) (q^t) (A^t) ((A*A)^t) :=
  match a with
  | .inl x => .inl (finFunctionFinEquiv questions,x)
  | .inr y => .inr (finFunctionFinEquiv questions,y)

def semanticFeature {V D A t : Nat} (g : Data V D A) (hA : 0<A)
    (rows : Fin t → Edge V D) (questions : Fin t → Fin (V*D))
    (a : AnswerChoice A t) : Feature A t → Bool
  | .inl (i,x,y) => g.constraint (rows i).1 x y
  | .inr i => match a with
      | .inl _ => questions i == (game g hA).left (edgeIndex V D (rows i))
      | .inr _ => questions i == (game g hA).right (edgeIndex V D (rows i))

/-- The kernel is exactly the previous repeated incidence definition. -/
theorem kernel_eq_incidence {V D A t : Nat} (g : Data V D A) (hA : 0<A)
    (rows : Fin t → Edge V D) (questions : Fin t → Fin (V*D))
    (s : Finset (Fin (A^t))) (a : AnswerChoice A t) :
    kernel hA ((fun i => (rows i).2.1),(fun i => (rows i).2.2),s,a)
      (semanticFeature g hA rows questions a) =
    incidence (repeated (game g hA) t)
      (finFunctionFinEquiv (fun i => edgeIndex V D (rows i))) s (semanticColumn questions a) := by
  cases a with
  | inl a =>
    simp only [kernel, semanticFeature, semanticColumn, incidence,incident,columnPart,
      repeated,Equiv.symm_apply_apply]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,beq_iff_eq,Equiv.apply_eq_iff_eq,funext_iff]
  | inr a =>
    simp only [kernel, semanticFeature, semanticColumn, incidence,incident,columnPart,
      repeated,Equiv.symm_apply_apply,repair_eq,game_project_edge]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,beq_iff_eq,Equiv.apply_eq_iff_eq,funext_iff]

end NuSeal.Exploration.EncodedCover
#print axioms NuSeal.Exploration.EncodedCover.kernel_eq_incidence
#print axioms NuSeal.Exploration.EncodedCover.kernel_mem_FP
