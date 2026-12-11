import Theoretical.Source.EncodedCoverQuery

/-! Exact descriptor-to-semantic correspondence for the global query.
The hypotheses below are the atomic rotation/constraint correctness equations;
no computational-complexity or complete incidence-map premise is assumed. -/
set_option maxRecDepth 8000
set_option maxHeartbeats 400000
noncomputable section
namespace NuSeal.Exploration.EncodedCover
open Complexity SupportRegCSPBridge RegularConstraintGame ProjectionCover ProjectionGameRepetition
variable [NumEnc DinurAlpha]

/-- Position j of the ith public unary descriptor triple. -/
def triplePos {t : Nat} (i : Fin t) (j : Fin 3) : Fin (3*t) := ⟨3*i.val+j.val,by omega⟩

omit [NumEnc DinurAlpha] in
theorem queryNumber_triple {t : Nat} (m : QueryMode t) (x : List Bool)
    (w : Fin (3*t) → Nat) (i : Fin t) (j : Fin 3) :
    queryNumber (3*i.val+j.val) (encodeQuery t m x w)=w (triplePos i j) :=
  queryNumber_encodeQuery t m x w (triplePos i j)

omit [NumEnc DinurAlpha] in
@[simp] theorem queryNumber_triple0 {t : Nat} (m : QueryMode t) (x : List Bool)
    (w : Fin (3*t) → Nat) (i : Fin t) :
    queryNumber (3*i.val) (encodeQuery t m x w)=w (triplePos i 0) := by
  simpa only [Fin.val_zero,Nat.add_zero] using queryNumber_triple m x w i 0
omit [NumEnc DinurAlpha] in
@[simp] theorem queryNumber_triple1 {t : Nat} (m : QueryMode t) (x : List Bool)
    (w : Fin (3*t) → Nat) (i : Fin t) :
    queryNumber (3*i.val+1) (encodeQuery t m x w)=w (triplePos i 1) :=
  queryNumber_triple m x w i 1
omit [NumEnc DinurAlpha] in
@[simp] theorem queryNumber_triple2 {t : Nat} (m : QueryMode t) (x : List Bool)
    (w : Fin (3*t) → Nat) (i : Fin t) :
    queryNumber (3*i.val+2) (encodeQuery t m x w)=w (triplePos i 2) :=
  queryNumber_triple m x w i 2

/-- Exact agreement between the reader's finite feature vector and the genuine
semantic game's feature vector. The descriptor is public, not graph advice. -/
theorem queryFeature_eq_semantic {V t : Nat} (g : Data V degree alphabet)
    (rows : Fin t → Edge V degree) (questions : Fin t → Fin (V*degree))
    (s : Finset (Fin (alphabet^t))) (a : AnswerChoice alphabet t)
    (x : List Bool) (w : Fin (3*t) → Nat)
    (hq : ∀ i, w (triplePos i 2)=(questions i).val)
    (hflat : ∀ i, w (triplePos i 0)*degree+w (triplePos i 1)=(rows i).1.val)
    (hendpoint : ∀ i,
      endpointNum ((rows i).2.1) x (w (triplePos i 0)) (w (triplePos i 1))=
        (endpoint g (rows i).1 (rows i).2.1).val)
    (hrel : ∀ i b c,
      diagonalBit x (w (triplePos i 0)) (w (triplePos i 1)) b c=g.constraint (rows i).1 b c) :
    let m : QueryMode t := ((fun i => (rows i).2.1),(fun i => (rows i).2.2),s,a)
    queryFeature t m (encodeQuery t m x w) =
      semanticFeature g (Fintype.card_pos (α := DinurAlpha)) rows questions a := by
  dsimp only
  funext f
  cases f with
  | inl p =>
    rcases p with ⟨i,b,c⟩
    simp only [queryFeature,querySource_encodeQuery,semanticFeature]
    rw [queryNumber_triple0,queryNumber_triple1]
    exact hrel i b c
  | inr i =>
    cases a with
    | inl a =>
      simp only [queryFeature,querySource_encodeQuery,semanticFeature,game_left_edge]
      rw [queryNumber_triple0,queryNumber_triple1,queryNumber_triple2,hq,hendpoint]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,beq_iff_eq]
      rw [Fin.ext_iff]
      change (questions i).val = (endpoint g (rows i).1 (rows i).2.1).val*degree+(rows i).2.2.val ↔
        (questions i).val = (rows i).2.2.val+degree*(endpoint g (rows i).1 (rows i).2.1).val
      simp only [Nat.add_comm,Nat.mul_comm]
    | inr a =>
      simp only [queryFeature,semanticFeature,game_right_edge]
      rw [queryNumber_triple0,queryNumber_triple1,queryNumber_triple2,hq,hflat]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,beq_iff_eq]
      exact Fin.ext_iff.symm

/-- The one global FP query computes the actual repeated cover incidence. -/
theorem coreQuery_eq_incidence {V t : Nat} (g : Data V degree alphabet)
    (rows : Fin t → Edge V degree) (questions : Fin t → Fin (V*degree))
    (s : Finset (Fin (alphabet^t))) (a : AnswerChoice alphabet t)
    (x : List Bool) (w : Fin (3*t) → Nat)
    (hq : ∀ i, w (triplePos i 2)=(questions i).val)
    (hflat : ∀ i, w (triplePos i 0)*degree+w (triplePos i 1)=(rows i).1.val)
    (hendpoint : ∀ i,
      endpointNum ((rows i).2.1) x (w (triplePos i 0)) (w (triplePos i 1))=
        (endpoint g (rows i).1 (rows i).2.1).val)
    (hrel : ∀ i b c,
      diagonalBit x (w (triplePos i 0)) (w (triplePos i 1)) b c=g.constraint (rows i).1 b c) :
    let m : QueryMode t := ((fun i => (rows i).2.1),(fun i => (rows i).2.2),s,a)
    coreQuery t (encodeQuery t m x w) =
      incidence (repeated (game g (Fintype.card_pos (α := DinurAlpha))) t)
        (finFunctionFinEquiv (fun i => edgeIndex V degree (rows i))) s (semanticColumn questions a) := by
  dsimp only
  rw [coreQuery_encodeQuery,queryFeature_eq_semantic g rows questions s a x w hq hflat hendpoint hrel]
  exact kernel_eq_incidence g (Fintype.card_pos (α := DinurAlpha)) rows questions s a

end NuSeal.Exploration.EncodedCover
#print axioms NuSeal.Exploration.EncodedCover.coreQuery_eq_incidence
