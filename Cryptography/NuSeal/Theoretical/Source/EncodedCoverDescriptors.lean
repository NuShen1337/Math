import Theoretical.Source.EncodedCoverTemplates

/-! Public rows and columns are decoded into finite modes and bounded unary
numbers. These data depend only on dimensions and output coordinates, not on
any runtime key or relation table. -/
set_option maxRecDepth 8000
noncomputable section
namespace NuSeal.Exploration.EncodedCover
open Complexity RegularConstraintGame ProjectionCover ProjectionGameRepetition

/-- Decode the repeated edge, preserving its ordered coordinate tuple. -/
def rowEdges {V D t : Nat} (e : Fin ((edgeCount V D)^t)) : Fin t → Edge V D :=
  fun i => (edgeIndex V D).symm (finFunctionFinEquiv.symm e i)

@[simp] theorem rowEdges_encode {V D t : Nat} (e : Fin ((edgeCount V D)^t)) :
    finFunctionFinEquiv (fun i => edgeIndex V D (rowEdges e i))=e := by
  simp only [rowEdges,Equiv.apply_symm_apply]

/-- Repeated question indices on either side use the same tuple codec. -/
def columnQuestions {q A t : Nat} : Column (q^t) (q^t) (A^t) ((A*A)^t) → Fin t → Fin q
  | .inl (q,_) => finFunctionFinEquiv.symm q
  | .inr (q,_) => finFunctionFinEquiv.symm q

def columnAnswer {q A t : Nat} : Column (q^t) (q^t) (A^t) ((A*A)^t) → AnswerChoice A t
  | .inl (_,a) => .inl a
  | .inr (_,a) => .inr a

@[simp] theorem semanticColumn_inverse {q A t : Nat}
    (c : Column (q^t) (q^t) (A^t) ((A*A)^t)) :
    semanticColumn (columnQuestions c) (columnAnswer c)=c := by
  cases c with
  | inl p => simp [semanticColumn,columnQuestions,columnAnswer]
  | inr p => simp [semanticColumn,columnQuestions,columnAnswer]

def publicMode {V D A t : Nat} (e : Fin ((edgeCount V D)^t))
    (s : Finset (Fin (A^t)))
    (c : Column ((V*D)^t) ((V*D)^t) (A^t) ((A*A)^t)) : Mode A D t :=
  ((fun i => (rowEdges e i).2.1),(fun i => (rowEdges e i).2.2),s,columnAnswer c)

/-- Mixed-radix triples have positions 3*i, 3*i+1, 3*i+2. -/
def descriptorValues {V D A t : Nat} (e : Fin ((edgeCount V D)^t))
    (c : Column ((V*D)^t) ((V*D)^t) (A^t) ((A*A)^t)) : Fin (t*3) → Nat := fun j =>
  let ic : Fin t × Fin 3 := finProdFinEquiv.symm j
  if ic.2=0 then ((finProdFinEquiv.symm (rowEdges e ic.1).1).1 : Fin V).val
  else if ic.2=1 then ((finProdFinEquiv.symm (rowEdges e ic.1).1).2 : Fin D).val
  else (columnQuestions c ic.1).val

def descriptors {V D A t : Nat} (e : Fin ((edgeCount V D)^t))
    (c : Column ((V*D)^t) ((V*D)^t) (A^t) ((A*A)^t)) : List Nat :=
  List.ofFn (descriptorValues e c)

@[simp] theorem descriptors_length {V D A t : Nat} (e : Fin ((edgeCount V D)^t))
    (c : Column ((V*D)^t) ((V*D)^t) (A^t) ((A*A)^t)) :
    (descriptors e c).length=t*3 := by simp [descriptors]

theorem descriptor_vertex {V D A t : Nat} (e : Fin ((edgeCount V D)^t))
    (c : Column ((V*D)^t) ((V*D)^t) (A^t) ((A*A)^t)) (i : Fin t) :
    numberAt (3*i.val) (encodeNumbers (descriptors e c))=
      ((finProdFinEquiv.symm (rowEdges e i).1).1 : Fin V).val := by
  have h := numberAt_encodeNumbers (descriptorValues e c) (finProdFinEquiv (i,(0 : Fin 3)))
  simpa [descriptors,descriptorValues,mul_comm,add_comm] using h

theorem descriptor_dart {V D A t : Nat} (e : Fin ((edgeCount V D)^t))
    (c : Column ((V*D)^t) ((V*D)^t) (A^t) ((A*A)^t)) (i : Fin t) :
    numberAt (3*i.val+1) (encodeNumbers (descriptors e c))=
      ((finProdFinEquiv.symm (rowEdges e i).1).2 : Fin D).val := by
  have h := numberAt_encodeNumbers (descriptorValues e c) (finProdFinEquiv (i,(1 : Fin 3)))
  simpa [descriptors,descriptorValues,mul_comm,add_comm] using h

theorem descriptor_question {V D A t : Nat} (e : Fin ((edgeCount V D)^t))
    (c : Column ((V*D)^t) ((V*D)^t) (A^t) ((A*A)^t)) (i : Fin t) :
    numberAt (3*i.val+2) (encodeNumbers (descriptors e c))=(columnQuestions c i).val := by
  have h := numberAt_encodeNumbers (descriptorValues e c) (finProdFinEquiv (i,(2 : Fin 3)))
  simpa [descriptors,descriptorValues,mul_comm,add_comm] using h

theorem descriptors_bound {V D A t : Nat} (hV : 0<V) (hD : 0<D)
    (e : Fin ((edgeCount V D)^t))
    (c : Column ((V*D)^t) ((V*D)^t) (A^t) ((A*A)^t)) :
    ∀ n∈descriptors e c,n≤V*D := by
  intro n hn
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hn
  let ic : Fin t × Fin 3 := finProdFinEquiv.symm j
  have hv : V≤V*D := by simpa using Nat.mul_le_mul_left V hD
  have hd : D≤V*D := by simpa using Nat.mul_le_mul_right D hV
  dsimp only [descriptorValues]
  split
  · exact Nat.le_trans (Nat.le_of_lt (Fin.isLt _)) hv
  · split
    · exact Nat.le_trans (Nat.le_of_lt (Fin.isLt _)) hd
    · exact Nat.le_of_lt (Fin.isLt _)

/-- The same triples at the global query's 3*t input arity. -/
def queryDescriptorValues {V D A t : Nat} (e : Fin ((edgeCount V D)^t))
    (c : Column ((V*D)^t) ((V*D)^t) (A^t) ((A*A)^t)) : Fin (3*t) → Nat :=
  fun j => descriptorValues e c (Fin.cast (Nat.mul_comm 3 t) j)

@[simp] theorem queryDescriptorValues_list {V D A t : Nat} (e : Fin ((edgeCount V D)^t))
    (c : Column ((V*D)^t) ((V*D)^t) (A^t) ((A*A)^t)) :
    List.ofFn (queryDescriptorValues e c)=descriptors e c := by
  apply List.ext_getElem
  · simp [descriptors,Nat.mul_comm]
  · intro i hi hj
    simp [queryDescriptorValues,descriptors]

/-- Public descriptor extraction leaves the genuine repeated incidence unchanged. -/
theorem publicMode_kernel_eq {V D A t : Nat} (g : Data V D A) (hA : 0<A)
    (e : Fin ((edgeCount V D)^t)) (s : Finset (Fin (A^t)))
    (c : Column ((V*D)^t) ((V*D)^t) (A^t) ((A*A)^t)) :
    kernel hA (publicMode e s c)
      (semanticFeature g hA (rowEdges e) (columnQuestions c) (columnAnswer c))=
    incidence (repeated (game g hA) t) e s c := by
  have h := kernel_eq_incidence g hA (rowEdges e) (columnQuestions c) s (columnAnswer c)
  simpa only [publicMode,rowEdges_encode,semanticColumn_inverse] using h

end NuSeal.Exploration.EncodedCover
#print axioms NuSeal.Exploration.EncodedCover.publicMode_kernel_eq
#print axioms NuSeal.Exploration.EncodedCover.descriptors_bound
