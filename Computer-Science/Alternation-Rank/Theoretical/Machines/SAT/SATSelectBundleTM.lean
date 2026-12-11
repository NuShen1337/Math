import Theoretical.Machines.SAT.SATSelectBundleIndex
import Theoretical.Hierarchy.Advice.AdaptiveSATShiftTM

namespace NPOracle.SATSelectBundleTM

open Turing StateTransition AdaptiveSATBlocks

noncomputable section

private def ready (p : Part) (mask random : List Bool) (rows : Rows) : Cfg :=
  ⟨some (.inr (.inl (p,.choose))), .inr (.inl {}), bank mask random rows⟩

private def done (p : Part) (mask random : List Bool) (rows : Rows) : Cfg :=
  ⟨some (.inr (.inr (.inr (some p)))), .inr (.inl {found := true}), bank mask random rows⟩

private theorem row_inj (p : Part) : Function.Injective (rowPhase p).slot := by
  intro a b e
  exact congrArg Prod.snd (Sum.inl.inj e)

private theorem read_row (p : Part) (mask random : List Bool) (rows : Rows)
    {m n : Nat} (table : Transcript (m * n)) (j : Fin m)
    (input : rows p = FixedBlockSelectTM.start (List.ofFn table) n j.val) :
    ∃ suffix, RunsIn (ready p mask random rows)
      (done p mask random (Function.update rows p (FixedBlockSelectTM.finish (List.ofFn (readTable table j)) suffix)))
      (m * (2 * n + 3)) := by
  obtain ⟨suffix,run⟩ := AdaptiveSATRowSelect.select_table_row table j
  let a := FixedBlockSelectTM.start (List.ofFn table) n j.val
  let b := FixedBlockSelectTM.finish (List.ofFn (readTable table j)) suffix
  let t := bank mask random rows
  have beginEq : StackPhaseLink.place (rowPhase p) t a.stk = t := by
    apply StackPhaseLink.place_agrees _ (row_inj p)
    · intro k
      change (rows p).stk k = a.stk k
      rw [input]
    · exact fun _ _ => rfl
  have endEq : StackPhaseLink.place (rowPhase p) t b.stk = bank mask random (Function.update rows p b) := by
    apply StackPhaseLink.place_agrees _ (row_inj p)
    · intro k
      change (Function.update rows p b p).stk k = b.stk k
      rw [Function.update_self]
    · rintro (⟨q,k⟩|u) outside
      · change (Function.update rows p b q).stk k = (rows q).stk k
        have diff : q ≠ p := by rintro rfl; exact outside ⟨k,rfl⟩
        rw [Function.update_of_ne diff]
      · rcases u with _ | u
        · rfl
        · cases u <;> rfl
  have h := StackPhaseLink.embed_run (rowPhase p) (row_inj p) (fun _ => rfl) t
    FixedBlockSelectTM.instructions instructions (fun _ => rfl) run
  have first : StackPhaseLink.image (rowPhase p) t a = ready p mask random rows :=
    congrArg (fun s => (⟨some (.inr (.inl (p,.choose))), .inr (.inl {}), s⟩ : Cfg)) beginEq
  have last : StackPhaseLink.image (rowPhase p) t b = done p mask random (Function.update rows p b) :=
    congrArg (fun s => (⟨some (.inr (.inr (.inr (some p)))), .inr (.inl {found := true}), s⟩ : Cfg)) endEq
  refine ⟨suffix,widen (m := FixedBlockSelectTM.timeBound n j.val) ?_ (Nat.mul_le_mul_right _ j.isLt)⟩
  rw [← first, ← last]
  exact h

private theorem xor_inj : Function.Injective xorPhase.slot := by
  intro a b e; cases a <;> cases b <;> first | rfl | cases e

private theorem combine (mask random shift : List Bool) (rows : Rows)
    (output : (rows .shift).stk .output = shift) (same : random.length = shift.length) :
    ∃ c, RunsIn (done .yes mask random rows) c (1 + 2 * (random.length + 1) + 1) ∧
      c.l = none ∧ c.stk (.inr (some .output)) = List.zipWith xor random shift ∧
      c.stk (.inl (.trace,.output)) = (rows .trace).stk .output ∧
      c.stk (.inl (.yes,.output)) = (rows .yes).stk .output := by
  let t := bank mask random rows
  let a := AdaptiveTapeXorTM.config (some .xorBits) random shift [] []
  let b := AdaptiveTapeXorTM.config none [] [] [] (List.zipWith xor random shift)
  let out := StackPhaseLink.place xorPhase t b.stk
  have sameBank : StackPhaseLink.place xorPhase t a.stk = t := by
    apply StackPhaseLink.place_agrees _ xor_inj
    · intro k; cases k <;> first | rfl | exact output
    · exact fun _ _ => rfl
  have enterX : machine.step (done .yes mask random rows) = some (StackPhaseLink.image xorPhase t a) :=
    congrArg (fun s => some (⟨some (.inr (.inr (.inl .xorBits))),.inr (.inr {}),s⟩ : Cfg)) sameBank.symm
  have h := StackPhaseLink.embed_run xorPhase xor_inj (fun _ => rfl) t AdaptiveTapeXorTM.instructions
    instructions (fun _ => rfl) (AdaptiveTapeXorTM.run_xor random shift same)
  let c : Cfg := ⟨none,.inl none,out⟩
  have finish : machine.step (StackPhaseLink.image xorPhase t b) = some c := rfl
  refine ⟨c,follow (follow (one enterX) h) (one finish),rfl,?_,?_,?_⟩
  · exact StackPhaseLink.place_here xorPhase xor_inj t b.stk .output
  · exact StackPhaseLink.place_other xorPhase t b.stk (.inl (.trace,.output)) (by rintro ⟨k,e⟩; cases k <;> cases e)
  · exact StackPhaseLink.place_other xorPhase t b.stk (.inl (.yes,.output)) (by rintro ⟨k,e⟩; cases k <;> cases e)

/-- The same mask drives all three tables. No row index or selected word is
supplied to the controller. Only the dimensions and the original fields are loaded. -/
theorem run_bundle (s : Layout) (choice : Transcript s.shifts) (first : Transcript s.firstSize)
    (random : Transcript s.tapeSize) (traces : Transcript (s.shifts * s.slots))
    (witnesses : Transcript (s.shifts * (s.slots * s.witness))) :
    let j := (selected choice).getD ⟨0, Nat.zero_lt_succ _⟩
    let t : Tables := ⟨List.ofFn first,List.ofFn traces,List.ofFn witnesses,s.tapeSize,s.slots,s.slots * s.witness⟩
    ∃ c, Nonempty (EvalsToInTime machine.step (start (List.ofFn choice) (List.ofFn random) t)
      (some c) (timeBound s)) ∧ c.l = none ∧
      c.stk (.inr (some .output)) = AdaptiveSATShiftTM.packed s (readTapes s random * readShifts s first j) ∧
      c.stk (.inl (.trace,.output)) = List.ofFn (readTable traces j) ∧
      c.stk (.inl (.yes,.output)) = List.ofFn (readTable witnesses j) := by
  let j := (selected choice).getD ⟨0, Nat.zero_lt_succ _⟩
  let t : Tables := ⟨List.ofFn first,List.ofFn traces,List.ofFn witnesses,s.tapeSize,s.slots,s.slots * s.witness⟩
  let bits := List.ofFn random
  obtain ⟨rest,index⟩ := run_index bits t choice
  let r₀ := initial t j.val
  obtain ⟨u,h₁⟩ := read_row .shift rest bits r₀ first j rfl
  let shift := List.ofFn (readTable first j)
  let r₁ := Function.update r₀ Part.shift (FixedBlockSelectTM.finish shift u)
  obtain ⟨v,h₂⟩ := read_row .trace rest bits r₁ traces j rfl
  let r₂ := Function.update r₁ Part.trace (FixedBlockSelectTM.finish (List.ofFn (readTable traces j)) v)
  obtain ⟨w,h₃⟩ := read_row .yes rest bits r₂ witnesses j rfl
  let r₃ := Function.update r₂ Part.yes (FixedBlockSelectTM.finish (List.ofFn (readTable witnesses j)) w)
  have next₁ : machine.step (done .shift rest bits r₁) = some (ready .trace rest bits r₁) := rfl
  have next₂ : machine.step (done .trace rest bits r₂) = some (ready .yes rest bits r₂) := rfl
  have len : bits.length = shift.length := by simp [bits, shift]
  obtain ⟨c,h₄,halt,x,y,z⟩ := combine rest bits shift r₃ rfl len
  have run := follow (follow (follow (follow (follow (follow index h₁) (one next₁)) h₂) (one next₂)) h₃) h₄
  have size : bits.length = s.tapeSize := List.length_ofFn
  rw [size] at run
  refine ⟨c,?_,halt,?_,y,z⟩
  · rw [timeBound]
    simpa only [Nat.add_assoc] using run
  · rw [x, AdaptiveSATShiftTM.packed_product]
    simp only [readShifts, AdaptiveSATShiftTM.packed_read]
    rfl

end

end NPOracle.SATSelectBundleTM
