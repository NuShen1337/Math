import Theoretical.Hierarchy.Toda.TodaPrefixCoinsModel
import Theoretical.Hierarchy.Toda.TodaQuantifierPrefix
import Theoretical.Hierarchy.Advice.ParityIsolationCoins

namespace NPOracle.TodaExistential.Quantifiers

open ParityIsolation

private theorem encode_decode (qs : Quantifiers) (bits : CoinPosition qs → Bool) :
    encodeSeed qs (decodeSeed qs bits) = bits := by
  induction qs with
  | done => exact funext fun i => i.elim
  | existsBits n rest ih | forallBits n rest ih =>
    funext i
    rcases i with ⟨i, j⟩ | ⟨b, j⟩
    · exact congrFun (ih _) j
    · cases b <;> exact congrFun ((fairCoinEquiv n).left_inv _) j

private theorem decode_encode (qs : Quantifiers) (tape : Seed qs) : decodeSeed qs (encodeSeed qs tape) = tape := by
  induction qs with
  | done => cases tape; rfl
  | existsBits n rest ih | forallBits n rest ih =>
    apply Prod.ext
    · funext i
      exact ih (tape.1 i)
    · exact Prod.ext ((fairCoinEquiv n).right_inv tape.2.1) ((fairCoinEquiv n).right_inv tape.2.2)

/-- The recursive construction consumes precisely independent fair Boolean
coins. Assignments share the same inner seed as prescribed by the model. -/
def fairPrefixEquiv (qs : Quantifiers) : (CoinPosition qs → Bool) ≃ Seed qs where
  toFun := decodeSeed qs
  invFun := encodeSeed qs
  left_inv := encode_decode qs
  right_inv := decode_encode qs

theorem randomized_fair_parity_prefix (qs : Quantifiers) (body : Assignments qs → Bool) :
    3 * eventCount (CoinPosition qs → Bool)
      (fun tape => StaticParity.parity (compile qs body (decodeSeed qs tape)) ≠ trueFor qs body) ≤
        2 ^ Fintype.card (CoinPosition qs) := by
  let e := fairPrefixEquiv qs
  let p (tape : Seed qs) := StaticParity.parity (compile qs body tape) ≠ trueFor qs body
  let f : {bits : CoinPosition qs → Bool // p (decodeSeed qs bits)} ≃ {tape : Seed qs // p tape} :=
    { toFun := fun b => ⟨e b.val, b.property⟩
      invFun := fun t => ⟨e.symm t.val, by change p (e (e.symm t.val)); rw [e.apply_symm_apply]; exact t.property⟩
      left_inv := fun b => Subtype.ext (e.symm_apply_apply b.val)
      right_inv := fun t => Subtype.ext (e.apply_symm_apply t.val) }
  have he : eventCount (CoinPosition qs → Bool) (fun bits => p (decodeSeed qs bits)) = eventCount (Seed qs) p := by
    rw [eventCount_card, eventCount_card, Nat.card_congr f]
  have hc : Fintype.card (Seed qs) = 2 ^ Fintype.card (CoinPosition qs) := by
    rw [← Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
  change 3 * eventCount (CoinPosition qs → Bool) (fun bits => p (decodeSeed qs bits)) ≤ _
  rw [he, ← hc]
  exact randomized_parity_prefix qs body

end NPOracle.TodaExistential.Quantifiers
