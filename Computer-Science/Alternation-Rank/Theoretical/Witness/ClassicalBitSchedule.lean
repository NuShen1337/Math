import Theoretical.Quantum.OrderedGramSDPModel

namespace NPOracle.QuantumQuery

open OrderedGramSDP

abbrev ResponseHistory (width : Nat → Nat) (r : Nat) :=
  (t : Fin r) → Fin (width t.val) → Bool

abbrev PastResponses (width : Nat → Nat) {r : Nat} (t : Fin r) :=
  (u : {u : Fin r // u < t}) → Fin (width u.val.val) → Bool

structure ClassicalBitSchedule (Q : Type) (width : Nat → Nat) (r : Nat) where
  ask : (t : Fin r) → PastResponses width t → Fin (width t.val) → Q
  output : ResponseHistory width r → Bool

namespace ClassicalBitSchedule

variable {Q : Type} {width : Nat → Nat} {r : Nat}

def update (P : ClassicalBitSchedule Q width r) (answer : Q → Bool)
    (history : ResponseHistory width r) (t : Fin r) : ResponseHistory width r :=
  Function.update history t fun j => Bool.xor (history t j)
    (answer (P.ask t (fun u => history u.val) j))

def history (P : ClassicalBitSchedule Q width r) (answer : Q → Bool) : Nat → ResponseHistory width r
  | 0 => fun _ _ => false
  | s + 1 => if h : s < r then P.update answer (P.history answer s) ⟨s, h⟩ else P.history answer s

def eval (P : ClassicalBitSchedule Q width r) (answer : Q → Bool) : Bool :=
  P.output (P.history answer r)

private abbrev Register (Q : Type) (width : Nat → Nat) {r : Nat} (t : Fin r) :=
  (Fin (width t.val) → Q) × (Fin (width t.val) → Bool)

private abbrev RegisterFile (Q : Type) (width : Nat → Nat) (r : Nat) :=
  (t : Fin r) → Register Q width t

private abbrev OtherRegisters (Q : Type) (width : Nat → Nat) {r : Nat} (t : Fin r) :=
  (u : {u : Fin r // u ≠ t}) → Register Q width u.val

private def packed (dummy : Q) (h : ResponseHistory width r) : RegisterFile Q width r :=
  fun t => (fun _ => dummy, h t)

private def controlledAddress [DecidableEq Q] (P : ClassicalBitSchedule Q width r)
    (dummy : Q) (t : Fin r) (work : OtherRegisters Q width t) :
    Equiv.Perm (Fin (width t.val) → Q) :=
  Equiv.piCongrRight fun j => Equiv.swap dummy (P.ask t
    (fun u => (work ⟨u.val, ne_of_lt u.property⟩).2) j)

private def addressLayout [DecidableEq Q] (P : ClassicalBitSchedule Q width r) (dummy : Q)
    (t : Fin r) : Register Q width t × OtherRegisters Q width t ≃
      BatchBasis Q (OtherRegisters Q width t) (width t.val) where
  toFun z := (controlledAddress P dummy t z.2 z.1.1, z.1.2, z.2)
  invFun z := (((controlledAddress P dummy t z.2.2).symm z.1, z.2.1), z.2.2)
  left_inv z := by simp
  right_inv z := by simp

private def activeBatch [DecidableEq Q] (P : ClassicalBitSchedule Q width r) (dummy : Q)
    (t : Fin r) : Batch Q (RegisterFile Q width r) (width t.val) where
  Label := Q
  Work := OtherRegisters Q width t
  layout := (Equiv.piSplitAt t (Register Q width)).trans (addressLayout P dummy t)
  key := id

private def dormantBatch (Q B : Type) : Batch Q B 0 where
  Label := Q
  Work := B
  layout :=
    { toFun := fun b => (Fin.elim0, Fin.elim0, b)
      invFun := fun z => z.2.2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨a, u, b⟩
        have ha : (Fin.elim0 : Fin 0 → Q) = a := funext fun j => Fin.elim0 j
        have hu : (Fin.elim0 : Fin 0 → Bool) = u := funext fun j => Fin.elim0 j
        rw [← ha, ← hu] }
  key := id

private def bitBatch [DecidableEq Q] (P : ClassicalBitSchedule Q width r) (dummy : Q)
    (s : Nat) : Batch Q (RegisterFile Q width r) (stoppedWidth width r s) :=
  if h : s < r then
    (show width s = stoppedWidth width r s by simp [stoppedWidth, h]) ▸ activeBatch P dummy ⟨s, h⟩
  else
    (show 0 = stoppedWidth width r s by simp [stoppedWidth, h]) ▸ dormantBatch _ _

private def pointState {B : Type} [DecidableEq B] (b : B) : EuclideanSpace ℂ B :=
  WithLp.toLp 2 fun c => if c = b then 1 else 0

private theorem point_state_probability {B : Type} [Fintype B] [DecidableEq B]
    (b : B) (E : B → Prop) (hE : E b) : eventProbability E (pointState b) = 1 := by
  classical
  unfold eventProbability
  rw [Finset.sum_eq_single b]
  · simp [hE, pointState]
  · intro c _ hcb
    simp [pointState, hcb]
  · simp

private theorem point_state_unit {B : Type} [Fintype B] [DecidableEq B] (b : B) :
    ‖pointState b‖ = 1 := by
  have h : ‖pointState b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [eventProbability, ite_true] using point_state_probability b (fun _ => True) trivial
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h)

private theorem bit_state_point {B : Type} [DecidableEq B] {k : Nat}
    (batch : Batch Q B k) (answer : Q → Bool) (b : B) :
    batch.bitState answer (pointState b) =
      pointState (batch.layout.symm (batchFlip (answer ∘ batch.key) (batch.layout b))) := by
  apply PiLp.ext
  intro c
  let e := batch.layout.trans ((batchPermutation (answer ∘ batch.key)).trans batch.layout.symm)
  change (if e.symm c = b then (1 : ℂ) else 0) = if c = e b then 1 else 0
  simp only [Equiv.symm_apply_eq]

private theorem cast_batch_bitState {B : Type} {m n : Nat} (h : m = n) (batch : Batch Q B m)
    (answer : Q → Bool) (x : EuclideanSpace ℂ B) :
    (h ▸ batch : Batch Q B n).bitState answer x = batch.bitState answer x := by
  cases h
  rfl

private theorem active_batch_update [DecidableEq Q] (P : ClassicalBitSchedule Q width r)
    (dummy : Q) (t : Fin r) (answer : Q → Bool) (h : ResponseHistory width r) :
    (activeBatch P dummy t).layout.symm
      (batchFlip answer ((activeBatch P dummy t).layout (packed dummy h))) =
    packed dummy (P.update answer h t) := by
  apply (activeBatch P dummy t).layout.injective
  rw [Equiv.apply_symm_apply]
  have hwork : (fun (u : {u : Fin r // u ≠ t}) => packed dummy (P.update answer h t) u.val) =
      (fun (u : {u : Fin r // u ≠ t}) => packed dummy h u.val) := by
    funext u
    simp [packed, update, Function.update_of_ne u.property]
  have hactive : (P.update answer h t) t = fun j => Bool.xor (h t j)
      (answer (P.ask t (fun u => h u.val) j)) := by simp [update]
  change batchFlip answer (addressLayout P dummy t
    (packed dummy h t, fun u => packed dummy h u.val)) =
    addressLayout P dummy t (packed dummy (P.update answer h t) t,
      fun u => packed dummy (P.update answer h t) u.val)
  rw [hwork]
  simp [batchFlip, addressLayout, controlledAddress, packed, hactive]

/-- A deterministic finite schedule is a bit-query plan with the same
computational-basis output and identity inter-batch gates. -/
theorem realize {S : Type} [Fintype Q] [DecidableEq Q] (P : ClassicalBitSchedule Q width r)
    (dummy : Q) (answer : S → Q → Bool) :
    ∃ (B : Type) (finite : Fintype B),
      letI := finite
      ∃ plan : Plan Q B (stoppedWidth width r),
        (∀ t x, plan.post t x = x) ∧
        ∀ s, eventProbability (fun b => plan.output b = P.eval (answer s))
          (plan.state r (answer s)) = 1 := by
  let B := RegisterFile Q width r
  let plan : Plan Q B (stoppedWidth width r) :=
    { initial := pointState (packed dummy (fun _ _ => false))
      initial_unit := point_state_unit _
      batch := bitBatch P dummy
      post := fun _ x => x
      post_isometry := fun _ => isometry_id
      post_zero := fun _ => rfl
      output := fun b => P.output (fun t => (b t).2) }
  have hstate (s : S) (n : Nat) (hn : n ≤ r) :
      plan.state n (answer s) = pointState (packed dummy (P.history (answer s) n)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hnr : n < r := hn
      change (bitBatch P dummy n).bitState (answer s) (plan.state n (answer s)) = _
      rw [ih hnr.le, bitBatch, dite_eq_left hnr, cast_batch_bitState, bit_state_point]
      change pointState ((activeBatch P dummy ⟨n, hnr⟩).layout.symm
        (batchFlip (answer s) ((activeBatch P dummy ⟨n, hnr⟩).layout
          (packed dummy (P.history (answer s) n))))) = _
      rw [active_batch_update, history, dite_eq_left hnr]
  refine ⟨B, inferInstance, plan, fun _ _ => rfl, fun s => ?_⟩
  rw [hstate s r le_rfl]
  exact point_state_probability _ _ rfl

end ClassicalBitSchedule

end NPOracle.QuantumQuery
