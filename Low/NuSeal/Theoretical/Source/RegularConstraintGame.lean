import Theoretical.Source.ProjectionCoverCounting
import Theoretical.Transfer.ProjectionListRounding

/-! # Regular constraint data to a balanced finite projection game

This is an own-code finite adapter, not an import of a foreign PCP library.
Darts are paired by an explicit permutation; involutivity is not needed for
this direction. Every dart constraint is locally satisfiable. Empty local
constraints can instead be detected and mapped to a fixed NO instance.

A projection-game left question is (vertex, independent copy); a right question
is a dart. Both question spaces have V*D elements. Each question has exactly
2*D edge occurrences. The independent copy is important: assigning copies to
incident edges deterministically would discard consistency and be unsound.
-/
namespace NuSeal.Exploration.RegularConstraintGame
open scoped BigOperators
open ProjectionCover ProjectionListRounding

structure Data (V D A : Nat) where
  rotate : Fin (V*D) ≃ Fin (V*D)
  constraint : Fin (V*D) → Fin A → Fin A → Bool

def vertex {V D : Nat} (dart : Fin (V*D)) : Fin V := (finProdFinEquiv.symm dart).1

def neighbor {V D A : Nat} (g : Data V D A) (dart : Fin (V*D)) : Fin V :=
  vertex (g.rotate dart)

def pairList (A : Nat) : List (Fin A × Fin A) :=
  (List.finRange A).flatMap (fun x => (List.finRange A).map (fun y => (x,y)))

@[simp] theorem mem_pairList {A : Nat} (p : Fin A × Fin A) : p∈pairList A := by
  simp [pairList,List.mem_flatMap]

/-- The local default is found by a finite search over A² explicit pairs. -/
def defaultPair {V D A : Nat} (g : Data V D A) (hA : 0<A) (dart : Fin (V*D)) : Fin A × Fin A :=
  ((pairList A).find? (fun p => g.constraint dart p.1 p.2)).getD (⟨0,hA⟩,⟨0,hA⟩)

def LocallySatisfiable {V D A : Nat} (g : Data V D A) : Prop :=
  ∀ dart, ∃ x y, g.constraint dart x y=true

theorem defaultPair_valid {V D A : Nat} (g : Data V D A) (hA : 0<A)
    (hloc : LocallySatisfiable g) (dart : Fin (V*D)) :
    g.constraint dart (defaultPair g hA dart).1 (defaultPair g hA dart).2=true := by
  obtain ⟨x,y,hxy⟩ := hloc dart
  have hex : ∃ p∈pairList A, g.constraint dart p.1 p.2=true := ⟨(x,y),mem_pairList _,hxy⟩
  have hsome : ((pairList A).find? (fun p => g.constraint dart p.1 p.2)).isSome := by
    simpa only [List.find?_isSome] using hex
  cases hf : (pairList A).find? (fun p => g.constraint dart p.1 p.2) with
  | none => simp [hf] at hsome
  | some p =>
    have hp := List.find?_some hf
    simpa [defaultPair,hf] using hp

/-- Every answer decodes to a satisfying pair. A rejected raw answer is
replaced by the found local default; it cannot create an always-accept symbol. -/
def validPair {V D A : Nat} (g : Data V D A) (hA : 0<A)
    (dart : Fin (V*D)) (answer : Fin (A*A)) : Fin A × Fin A :=
  let p := finProdFinEquiv.symm answer
  if g.constraint dart p.1 p.2 then p else defaultPair g hA dart

theorem validPair_valid {V D A : Nat} (g : Data V D A) (hA : 0<A)
    (hloc : LocallySatisfiable g) (dart : Fin (V*D)) (answer : Fin (A*A)) :
    g.constraint dart (validPair g hA dart answer).1 (validPair g hA dart answer).2=true := by
  dsimp only [validPair]
  split
  · assumption
  · exact defaultPair_valid g hA hloc dart

theorem validPair_of_satisfying {V D A : Nat} (g : Data V D A) (hA : 0<A)
    (dart : Fin (V*D)) (x y : Fin A) (hxy : g.constraint dart x y=true) :
    validPair g hA dart (finProdFinEquiv (x,y))=(x,y) := by
  simp only [validPair,Equiv.symm_apply_apply,hxy,ite_true]

abbrev edgeCount (V D : Nat) := (V*D)*(2*D)

abbrev Edge (V D : Nat) := Fin (V*D) × (Fin 2 × Fin D)

def edgeIndex (V D : Nat) : Edge V D ≃ Fin (edgeCount V D) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def endpoint {V D A : Nat} (g : Data V D A) (dart : Fin (V*D)) (side : Fin 2) : Fin V :=
  if side=0 then vertex dart else neighbor g dart

def game {V D A : Nat} (g : Data V D A) (hA : 0<A) :
    Game (V*D) (V*D) A (A*A) (edgeCount V D) where
  left e :=
    let row := (edgeIndex V D).symm e
    finProdFinEquiv (endpoint g row.1 row.2.1,row.2.2)
  right e := ((edgeIndex V D).symm e).1
  project e a :=
    let row := (edgeIndex V D).symm e
    let p := validPair g hA row.1 a
    if row.2.1=0 then p.1 else p.2

@[simp] theorem game_left_edge {V D A : Nat} (g : Data V D A) (hA : 0<A) (row : Edge V D) :
    (game g hA).left (edgeIndex V D row)=finProdFinEquiv (endpoint g row.1 row.2.1,row.2.2) := by
  simp [game]

@[simp] theorem game_right_edge {V D A : Nat} (g : Data V D A) (hA : 0<A) (row : Edge V D) :
    (game g hA).right (edgeIndex V D row)=row.1 := by simp [game]

@[simp] theorem game_project_edge {V D A : Nat} (g : Data V D A) (hA : 0<A)
    (row : Edge V D) (a : Fin (A*A)) :
    (game g hA).project (edgeIndex V D row) a=
      if row.2.1=0 then (validPair g hA row.1 a).1 else (validPair g hA row.1 a).2 := by
  simp [game]

/-- The independent copy index is ignored by an honest global labeling. -/
def liftedLeft {V D A : Nat} (label : Fin V → Fin A) : Fin (V*D) → Fin A :=
  fun q => label (vertex q)

def liftedRight {V D A : Nat} (g : Data V D A) (label : Fin V → Fin A) : Fin (V*D) → Fin (A*A) :=
  fun dart => finProdFinEquiv (label (vertex dart),label (neighbor g dart))

theorem game_complete {V D A : Nat} (g : Data V D A) (hA : 0<A) (label : Fin V → Fin A)
    (hlabel : ∀ dart, g.constraint dart (label (vertex dart)) (label (neighbor g dart))=true) :
    ∀ e, (game g hA).project e (liftedRight g label ((game g hA).right e)) =
      liftedLeft label ((game g hA).left e) := by
  intro e
  obtain ⟨row,rfl⟩ := (edgeIndex V D).surjective e
  rw [game_project_edge,game_right_edge,game_left_edge]
  simp only [liftedRight,validPair_of_satisfying g hA _ _ _ (hlabel _)]
  simp only [liftedLeft,vertex,Equiv.symm_apply_apply,endpoint]
  split <;> rfl

/-- The permutation of darts makes incoming and outgoing vertex fibers equal. -/
theorem sum_vertex_indicator {V D : Nat} (v : Fin V) :
    (∑ dart : Fin (V*D), if vertex dart=v then 1 else 0)=D := by
  rw [←Equiv.sum_comp (finProdFinEquiv : Fin V × Fin D ≃ Fin (V*D))]
  simp only [vertex,Equiv.symm_apply_apply,Fintype.sum_prod_type]
  change (∑ x : Fin V, ∑ _j : Fin D, if x=v then (1 : Nat) else 0)=D
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←Finset.mul_sum]
  simp

theorem sum_neighbor_indicator {V D A : Nat} (g : Data V D A) (v : Fin V) :
    (∑ dart : Fin (V*D), if neighbor g dart=v then 1 else 0)=D := by
  change (∑ dart : Fin (V*D), if vertex (g.rotate dart)=v then 1 else 0)=D
  exact (Equiv.sum_comp g.rotate (fun dart => if vertex dart=v then (1 : Nat) else 0)).trans
    (sum_vertex_indicator v)

/-- Both question maps are exactly 2D-to-one, so question marginals are uniform
and their spaces have identical cardinality. -/
theorem game_balanced {V D A : Nat} (g : Data V D A) (hA : 0<A) :
    Balanced (game g hA) (2*D) := by
  constructor
  · intro q
    obtain ⟨⟨v,copy⟩,rfl⟩ := (finProdFinEquiv : Fin V × Fin D ≃ Fin (V*D)).surjective q
    rw [Finset.card_filter,←Equiv.sum_comp (edgeIndex V D)]
    simp only [game_left_edge,Equiv.apply_eq_iff_eq,Fintype.sum_prod_type,Prod.mk.injEq]
    have hsum : ∀ dart : Fin (V*D),
        (∑ side : Fin 2, ∑ j : Fin D,
          if endpoint g dart side=v ∧ j=copy then 1 else 0) =
        (if vertex dart=v then 1 else 0)+(if neighbor g dart=v then 1 else 0) := by
      intro dart
      rw [Fin.sum_univ_two]
      by_cases hv : vertex dart=v <;> by_cases hn : neighbor g dart=v <;>
        simp [endpoint,hv,hn]
    simp_rw [hsum]
    rw [Finset.sum_add_distrib,sum_vertex_indicator,sum_neighbor_indicator]
    omega
  · intro dart
    rw [Finset.card_filter,←Equiv.sum_comp (edgeIndex V D)]
    simp only [game_right_edge,Fintype.sum_prod_type]
    change (∑ x : Fin (V*D), ∑ _side : Fin 2, ∑ _copy : Fin D, if x=dart then (1 : Nat) else 0)=2*D
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp_rw [←Nat.mul_assoc]
    rw [←Finset.mul_sum]
    simp

def constraintSatisfied {V D A : Nat} (g : Data V D A) (label : Fin V → Fin A) : Finset (Fin (V*D)) :=
  Finset.univ.filter (fun dart => g.constraint dart (label (vertex dart)) (label (neighbor g dart))=true)

def copyLabel {V D A : Nat} (label : Fin (V*D) → Fin A) (copy : Fin D) : Fin V → Fin A :=
  fun v => label (finProdFinEquiv (v,copy))

def pairScore {V D A : Nat} (g : Data V D A) (hA : 0<A)
    (left : Fin (V*D) → Fin A) (right : Fin (V*D) → Fin (A*A))
    (dart : Fin (V*D)) (copy : Fin D) : Nat :=
  let p := validPair g hA dart (right dart)
  (if p.1=copyLabel left copy (vertex dart) then 1 else 0)+
    (if p.2=copyLabel left copy (neighbor g dart) then 1 else 0)

/-- An invalid global edge cannot agree with both endpoints of any locally
satisfying answer pair. This is the elementary constant-gap loss. -/
theorem pairScore_le {V D A : Nat} (g : Data V D A) (hA : 0<A)
    (hloc : LocallySatisfiable g)
    (left : Fin (V*D) → Fin A) (right : Fin (V*D) → Fin (A*A))
    (dart : Fin (V*D)) (copy : Fin D) :
    pairScore g hA left right dart copy ≤
      1+(if g.constraint dart (copyLabel left copy (vertex dart))
        (copyLabel left copy (neighbor g dart))=true then 1 else 0) := by
  have hv := validPair_valid g hA hloc dart (right dart)
  dsimp only [pairScore]
  by_cases h1 : (validPair g hA dart (right dart)).1=copyLabel left copy (vertex dart) <;>
    by_cases h2 : (validPair g hA dart (right dart)).2=copyLabel left copy (neighbor g dart) <;>
    simp_all

/-- Count exactly the actual game experiment, keeping all dart occurrences,
both endpoints, and every independent question-copy index. -/
theorem gameSatisfied_eq_sum {V D A : Nat} (g : Data V D A) (hA : 0<A)
    (left : Fin (V*D) → Fin A) (right : Fin (V*D) → Fin (A*A)) :
    (satisfiedEdges (game g hA).left (game g hA).right (game g hA).project left right).card=
      ∑ copy : Fin D, ∑ dart : Fin (V*D), pairScore g hA left right dart copy := by
  rw [satisfiedEdges,Finset.card_filter,←Equiv.sum_comp (edgeIndex V D)]
  simp only [game_project_edge,game_right_edge,game_left_edge,Fintype.sum_prod_type]
  let f := fun (dart : Fin (V*D)) (side : Fin 2) (copy : Fin D) =>
    if (if side=0 then (validPair g hA dart (right dart)).1 else (validPair g hA dart (right dart)).2)=
      left (finProdFinEquiv (endpoint g dart side,copy)) then (1 : Nat) else 0
  change (∑ dart, ∑ side, ∑ copy, f dart side copy)=_
  calc
    (∑ dart, ∑ side, ∑ copy, f dart side copy) = ∑ dart, ∑ copy, ∑ side, f dart side copy :=
      Finset.sum_congr rfl (fun dart _ => Finset.sum_comm)
    _ = ∑ copy, ∑ dart, ∑ side, f dart side copy := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro copy _
      apply Finset.sum_congr rfl
      intro dart _
      rw [Fin.sum_univ_two]
      simp [f,pairScore,copyLabel,endpoint] ; rfl

/-- If every CSP labeling satisfies at most B darts, every strategy in the
constructed balanced game satisfies at most D*(V*D+B) edge occurrences.
The graph's unsatisfied fraction therefore loses at most a factor of two. -/
theorem game_sound_count {V D A B : Nat} (g : Data V D A) (hA : 0<A)
    (hloc : LocallySatisfiable g)
    (hsound : ∀ label : Fin V → Fin A, (constraintSatisfied g label).card≤B)
    (left : Fin (V*D) → Fin A) (right : Fin (V*D) → Fin (A*A)) :
    (satisfiedEdges (game g hA).left (game g hA).right (game g hA).project left right).card≤
      D*(V*D+B) := by
  rw [gameSatisfied_eq_sum]
  calc
    (∑ copy : Fin D, ∑ dart : Fin (V*D), pairScore g hA left right dart copy) ≤
        ∑ copy : Fin D, ∑ dart : Fin (V*D),
          (1+(if g.constraint dart (copyLabel left copy (vertex dart))
            (copyLabel left copy (neighbor g dart))=true then 1 else 0)) :=
      Finset.sum_le_sum (fun copy _ => Finset.sum_le_sum (fun dart _ =>
        pairScore_le g hA hloc left right dart copy))
    _ = ∑ copy : Fin D, (V*D+(constraintSatisfied g (copyLabel left copy)).card) := by
      apply Finset.sum_congr rfl
      intro copy _
      rw [Finset.sum_add_distrib]
      simp only [constraintSatisfied,Finset.card_filter,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_id]
    _ ≤ ∑ _copy : Fin D, (V*D+B) :=
      Finset.sum_le_sum (fun copy _ => Nat.add_le_add_left (hsound _) _)
    _ = D*(V*D+B) := by simp

end NuSeal.Exploration.RegularConstraintGame

#print axioms NuSeal.Exploration.RegularConstraintGame.defaultPair_valid
#print axioms NuSeal.Exploration.RegularConstraintGame.game_complete

#print axioms NuSeal.Exploration.RegularConstraintGame.game_balanced

#print axioms NuSeal.Exploration.RegularConstraintGame.game_sound_count
