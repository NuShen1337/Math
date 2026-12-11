import Theoretical.Machines.Core.Blocks
import Theoretical.Games.TwoProverGame

namespace NPOracle

open TwoProverGame

variable {n N : Nat} {Q₁ Q₂ A₁ A₂ : Type}

/-- The interface between compatible chronological records and the signed
transcript construction. The two traces in a block are an accepting record
and its separator. -/
structure GameRankEncoding (G : SignedDAG n) (g : Transcript n → Bool)
    (game : TwoProverGame (Fin N) Q₁ Q₂ A₁ A₂) where
  bottom_zero : g (zeroTranscript n) = false
  top_zero : g (run (topSystem n)) = false
  readRecord : Transcript n → Record (Fin N) A₁ A₂
  recordAccepted : ∀ x, g x = true → game.AcceptedRecord (readRecord x)
  recordsOrdered : ∀ x y, g x = true → g y = true →
    Compatible G x y → x ≠ y →
      (readRecord x).tape < (readRecord y).tape ∧ game.ReplyConsistent (readRecord x) (readRecord y)
  block : Record (Fin N) A₁ A₂ → Block n
  blockLegal : ∀ r, game.AcceptedRecord r → LegalBlock G g (topSystem n) (block r)
  blocksOrdered : ∀ r t, game.AcceptedRecord r → game.AcceptedRecord t → r.tape < t.tape →
    game.ReplyConsistent r t → BlocksBefore G (block r) (block t)

namespace GameRankEncoding

variable {G : SignedDAG n} {g : Transcript n → Bool}
variable {game : TwoProverGame (Fin N) Q₁ Q₂ A₁ A₂}

theorem compatible_blocks_iff (enc : GameRankEncoding G g game) (m : Nat) :
    IndependentBlocks G g (topSystem n) m ↔ game.CompatibleRecords m := by
  constructor
  · rintro ⟨b, hb, horder⟩
    have opened (i : Fin m) : g (b i false) = true := by
      have hne := (hb i).2.2.1
      rw [enc.bottom_zero] at hne
      cases h : g (b i false) <;> simp_all
    refine ⟨fun i => enc.readRecord (b i false),
      fun i => enc.recordAccepted _ (opened i), fun i j hij => ?_⟩
    have ho := horder i j hij
    have hlt := ((hb i).1).trans ho.1
    exact enc.recordsOrdered _ _ (opened i) (opened j) (ho.2 false false)
      (fun h => (Nat.ne_of_lt hlt) (congrArg binaryValue h))
  · rintro ⟨r, ha, ho⟩
    exact ⟨fun i => enc.block (r i), fun i => enc.blockLegal _ (ha i),
      fun i j hij => enc.blocksOrdered _ _ (ha i) (ha j) (ho i j hij).1 (ho i j hij).2⟩

theorem rank_eq_twice_optimum [Nonempty A₁] [Nonempty A₂]
    (enc : GameRankEncoding G g game) {k : Nat} (h : game.OptimalCount k) :
    IsRank G g (topSystem n) (2 * k) := by
  have htop : Respects G (topSystem n) := fun _ _ _ _ _ => trivial
  obtain ⟨m, hm⟩ := rank_exists G g (topSystem n) htop
  obtain ⟨s, hs, he⟩ := block_number_exact htop hm
  obtain ⟨ha, hup⟩ := game.optimal_records h
  have hsk : s ≤ k := hup _ ((enc.compatible_blocks_iff s).mp hs.1)
  have hks : k ≤ s := hs.2 _ ((enc.compatible_blocks_iff k).mpr ha)
  have hsame : s = k := Nat.le_antisymm hsk hks
  have hvalue : m = 2 * k := by simpa [enc.bottom_zero, enc.top_zero, hsame] using he
  exact hvalue ▸ hm

end GameRankEncoding

end NPOracle
