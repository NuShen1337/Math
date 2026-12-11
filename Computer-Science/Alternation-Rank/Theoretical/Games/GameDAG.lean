import Theoretical.Games.GameDAGModel
import Theoretical.Machines.Core.ClockedLayout
import Theoretical.Games.GameRank
import Paper.CompleteNegative

namespace NPOracle

open TwoProverGame ClockedLayout

namespace GameDAG

variable {r q₁ q₂ a₁ a₂ : Nat}
variable (game : Game r q₁ q₂ a₁ a₂)

theorem query_count (r q₁ q₂ a₁ a₂ : Nat) :
    queryCount r q₁ q₂ a₁ a₂ = r + 2 + q₁ + q₂ + 2 * (a₁ + a₂) := by
  simp only [queryCount, Feature, Reply, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit, Fintype.card_bool]
  omega

private theorem clock_value (t : Fin (2 ^ r)) (p : Bool) :
    binaryValue (clockCode t p) = 2 * t.val + if p then 1 else 0 := by
  unfold clockCode
  rw [binaryValue_encode, Nat.mod_eq_of_lt]
  have ht := t.isLt
  rw [Nat.pow_succ]
  cases p <;> simp <;> omega

private theorem encode_phase (rec : GameRecord r a₁ a₂) :
    clock (encode game rec) (Fin.last r) = false := by
  simp [encode, clockCode, binaryTranscript_last]

private theorem separator_phase (tape : Fin (2 ^ r)) :
    clock (separator (q₁ := q₁) (q₂ := q₂) (a₁ := a₁) (a₂ := a₂) tape) (Fin.last r) = true := by
  simp [separator, clockCode, binaryTranscript_last, Nat.add_mod]

private theorem features_encode (rec : GameRecord r a₁ a₂) (i : Feature q₁ q₂) :
    features (encode game rec) (featureIndex i) = featureBits game rec.tape i := by
  simp [encode]

private theorem replies_encode (rec : GameRecord r a₁ a₂) (i : Reply a₁ a₂) :
    replies (encode game rec) (replyIndex i) = replyBits rec i := by simp [encode]

private theorem guards_index (i : Reply a₁ a₂) (j : Feature q₁ q₂) :
    guardIndex (replyIndex i) (featureIndex j) ↔ guards i j := by simp [guardIndex]

private theorem accepted_of_output {x : GameTrace r q₁ q₂ a₁ a₂} (h : output game x = true) :
    Accepting game x := @of_decide_eq_true _ (Classical.propDecidable _) h

private theorem output_of_accepted {x : GameTrace r q₁ q₂ a₁ a₂} (h : Accepting game x) :
    output game x = true := @decide_eq_true _ (Classical.propDecidable _) h

/-- Read the tape and the primary rails of a putative real record. -/
noncomputable def parse (x : GameTrace r q₁ q₂ a₁ a₂) : GameRecord r a₁ a₂ where
  tape := ⟨binaryValue (clock x) / 2, by
    have h := binary_bound (clock x)
    rw [Nat.pow_succ] at h
    omega⟩
  reply₁ i := replies x (replyIndex (.inl (i, false)))
  reply₂ i := replies x (replyIndex (.inr (i, false)))

theorem parse_encode (rec : GameRecord r a₁ a₂) : parse (encode game rec) = rec := by
  have ht : (parse (encode game rec)).tape = rec.tape := by
    apply Fin.ext
    simp [parse, encode, clock_value]
  have h₁ : (parse (encode game rec)).reply₁ = rec.reply₁ := by
    funext i
    change replies (encode game rec) (replyIndex (.inl (i, false))) = _
    simp [replies_encode, replyBits, dualRail]
  have h₂ : (parse (encode game rec)).reply₂ = rec.reply₂ := by
    funext i
    change replies (encode game rec) (replyIndex (.inr (i, false))) = _
    simp [replies_encode, replyBits, dualRail]
  cases rec
  exact congrArg₂ (fun t p => Record.mk t p _) ht h₁ |>.trans
    (congrArg (fun q => Record.mk _ _ q) h₂)

/-- The verifier reads a single candidate from the input bits and then checks
its acceptance and the full clock, feature, and dual-rail encoding. -/
theorem output_parse_iff (x : GameTrace r q₁ q₂ a₁ a₂) :
    output game x = true ↔ game.AcceptedRecord (parse x) ∧ x = encode game (parse x) := by
  constructor
  · intro h
    obtain ⟨rec, ha, rfl⟩ := accepted_of_output game h
    rw [parse_encode]
    exact ⟨ha, rfl⟩
  · intro h
    exact output_of_accepted game ⟨parse x, h⟩

private theorem bottom_zero : output game (zeroTranscript _) = false := by
  cases h : output game (zeroTranscript _)
  · rfl
  · obtain ⟨rec, _, he⟩ := accepted_of_output game h
    have flag := congrArg (fun x => features x (featureIndex (.inl ()))) he
    rw [features_encode] at flag
    cases flag

private theorem top_zero : output game (run (topSystem _)) = false := by
  cases h : output game (run (topSystem _))
  · rfl
  · obtain ⟨rec, _, he⟩ := accepted_of_output game h
    have hphase := congrArg (fun x => clock x (Fin.last r)) he
    rw [encode_phase] at hphase
    have hone : clock (run (topSystem _) : GameTrace r q₁ q₂ a₁ a₂) (Fin.last r) = true :=
      (run_spec (topSystem _) _).mpr trivial
    rw [hone] at hphase
    cases hphase

private theorem separator_zero (tape : Fin (2 ^ r)) : output game (separator tape) = false := by
  cases h : output game (separator tape)
  · rfl
  · obtain ⟨rec, _, he⟩ := accepted_of_output game h
    have hphase := congrArg (fun x => clock x (Fin.last r)) he
    rw [separator_phase, encode_phase] at hphase
    cases hphase

private theorem compatible_encodes (x y : GameRecord r a₁ a₂)
    (h : Compatible (graph r q₁ q₂ a₁ a₂) (encode game x) (encode game y)) :
    x.tape ≤ y.tape ∧ game.ReplyConsistent x y := by
  obtain ⟨hc, _, hr⟩ := (ClockedLayout.compatible_iff _ _ _).mp h
  simp only [encode, clock_assemble, clock_value, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc
  refine ⟨by change x.tape.val ≤ y.tape.val; omega, ?_, ?_⟩
  · intro hkey
    apply (dualRail_no_drop_iff _ _).mp
    intro i hi
    have hkeep := hr (replyIndex (.inl i))
    rw [replies_encode, replies_encode] at hkeep
    apply hkeep _ hi
    intro j hj
    obtain ⟨j, rfl⟩ := (Fintype.equivFin (Feature q₁ q₂)).surjective j
    rw [features_encode, features_encode, guards_index] at *
    rcases j with _ | (j | j)
    · rfl
    · exact congrFun hkey j
    · exact hj.elim
  · intro hkey
    apply (dualRail_no_drop_iff _ _).mp
    intro i hi
    have hkeep := hr (replyIndex (.inr i))
    rw [replies_encode, replies_encode] at hkeep
    apply hkeep _ hi
    intro j hj
    obtain ⟨j, rfl⟩ := (Fintype.equivFin (Feature q₁ q₂)).surjective j
    rw [features_encode, features_encode, guards_index] at *
    rcases j with _ | (j | j)
    · rfl
    · exact hj.elim
    · exact congrFun hkey j

private theorem tape_eq_of_replies {x y : GameRecord r a₁ a₂} (ht : x.tape = y.tape)
    (hreply : game.ReplyConsistent x y) : x = y := by
  have h₁ := hreply.1 (congrArg game.question₁ ht)
  have h₂ := hreply.2 (congrArg game.question₂ ht)
  cases x
  cases y
  congr

private noncomputable def paired (rec : GameRecord r a₁ a₂) (phase : Bool) : GameTrace r q₁ q₂ a₁ a₂ :=
  if phase then separator rec.tape else encode game rec

private theorem phase_clock_value (rec : GameRecord r a₁ a₂) (phase : Bool) :
    binaryValue (clock (paired game rec phase)) = 2 * rec.tape.val + if phase then 1 else 0 := by
  cases phase <;> simp [paired, separator, encode, clock_value]

private theorem compatible_paired (x y : GameRecord r a₁ a₂) (p q : Bool)
    (ht : binaryValue (clock (paired game x p)) < binaryValue (clock (paired game y q)))
    (hr : p = false → q = false → game.ReplyConsistent x y) :
    Compatible (graph r q₁ q₂ a₁ a₂) (paired game x p) (paired game y q) := by
  apply (ClockedLayout.compatible_iff _ _ _).mpr
  refine ⟨Nat.le_of_lt ht, fun he => (Nat.ne_of_lt ht (congrArg binaryValue he)).elim, ?_⟩
  intro i hguard hi
  cases p
  case true => simp [paired, separator] at hi
  cases q
  case true =>
    have hb := hguard (featureIndex (.inl ())) (by simp [guardIndex, guards])
    simp [paired, separator, features_encode, featureBits] at hb
  case false =>
    have hc := hr rfl rfl
    obtain ⟨i, rfl⟩ := (Fintype.equivFin (Reply a₁ a₂)).surjective i
    simp only [paired, Bool.false_eq_true, ↓reduceIte, replies_encode] at hi ⊢
    cases i with
    | inl i =>
      have hkey : game.question₁ x.tape = game.question₁ y.tape := by
        funext j
        have hj := hguard (featureIndex (.inr (.inl j))) ((guards_index _ _).mpr trivial)
        simpa [paired, features_encode, featureBits] using hj
      simpa [replyBits, hc.1 hkey] using hi
    | inr i =>
      have hkey : game.question₂ x.tape = game.question₂ y.tape := by
        funext j
        have hj := hguard (featureIndex (.inr (.inr j))) ((guards_index _ _).mpr trivial)
        simpa [paired, features_encode, featureBits] using hj
      simpa [replyBits, hc.2 hkey] using hi

private theorem paired_different (x y : GameRecord r a₁ a₂) (p q : Bool)
    (ht : binaryValue (clock (paired game x p)) < binaryValue (clock (paired game y q))) :
    paired game x p ≠ paired game y q :=
  fun h => Nat.ne_of_lt ht (congrArg (binaryValue ∘ clock) h)

private noncomputable def encoding :
    GameRankEncoding (graph r q₁ q₂ a₁ a₂) (output game) game where
  bottom_zero := bottom_zero game
  top_zero := top_zero game
  readRecord := parse
  recordAccepted x hx := ((output_parse_iff game x).mp hx).1
  recordsOrdered := by
    intro x y hx hy hc hne
    have hx' := ((output_parse_iff game x).mp hx).2
    have hy' := ((output_parse_iff game y).mp hy).2
    rw [hx', hy'] at hc
    obtain ⟨hle, hrep⟩ := compatible_encodes game _ _ hc
    refine ⟨lt_of_le_of_ne hle ?_, hrep⟩
    intro he
    have h := tape_eq_of_replies game he hrep
    exact hne (hx'.trans ((congrArg (encode game) h).trans hy'.symm))
  block := paired game
  blockLegal := by
    intro rec ha
    have hlt : binaryValue (clock (paired game rec false)) <
        binaryValue (clock (paired game rec true)) := by simp [phase_clock_value]
    have hc := compatible_paired game rec rec false true hlt (by intro _ h; cases h)
    have hyes : output game (paired game rec false) = true :=
      output_of_accepted game ⟨rec, ha, rfl⟩
    have hno : output game (paired game rec true) = false := separator_zero game rec.tape
    exact ⟨compatible_binary_lt hc (paired_different game _ _ _ _ hlt), hc,
      by simp [hyes, bottom_zero], by simp [hno, bottom_zero], fun _ _ _ _ => trivial⟩
  blocksOrdered := by
    intro x y _ _ hlt hr
    have hclock (p q : Bool) : binaryValue (clock (paired game x p)) <
        binaryValue (clock (paired game y q)) := by
      change x.tape.val < y.tape.val at hlt
      rw [phase_clock_value, phase_clock_value]
      cases p <;> cases q <;> simp <;> omega
    have hpair (p q : Bool) := compatible_paired game x y p q (hclock p q) (fun _ _ => hr)
    exact ⟨compatible_binary_lt (hpair true false) (paired_different game _ _ _ _ (hclock true false)), hpair⟩

/-- G1 for every finite two-prover game with binary strings for question and
answer fields and one uniformly drawn random tape. -/
theorem game_rank_exact {k : Nat} (h : game.OptimalCount k) :
    IsRank (graph r q₁ q₂ a₁ a₂) (output game) (topSystem _) (2 * k) := by
  let : Nonempty (Transcript a₁) := ⟨zeroTranscript a₁⟩
  let : Nonempty (Transcript a₂) := ⟨zeroTranscript a₂⟩
  exact (encoding game).rank_eq_twice_optimum h

end GameDAG

end NPOracle
