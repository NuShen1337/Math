import Theoretical.Hierarchy.Toda.TodaPrefixQueryModel
import Theoretical.Hierarchy.Toda.TodaPrefixNetwork
import Theoretical.Hierarchy.Toda.TodaPrefixCoins
import Theoretical.Hierarchy.Advice.RawParityCircuitChecker
import Theoretical.Machines.Circuits.BooleanCircuit

namespace NPOracle.TodaExistential

open BinaryResidue

namespace Network

variable {β : Type} {n : Nat}

private def pack (a : Numbering β) :
    Transcript n × (β → Bool) ≃ Transcript (n + a.width) :=
  (Equiv.sumArrowEquivProdArrow (Fin n) β Bool).symm.trans
    (Equiv.arrowCongr ((Numbering.fin n).join a).index (Equiv.refl Bool))

private theorem circuit_pack (C : Network (Fin n) β) (a : Numbering β)
    (x : Transcript n) (u : β → Bool) :
    (C.circuit a).eval (pack a (x, u)) = true ↔
      C.check.eval (Sum.elim x u) = true ∧ C.output.eval (Sum.elim x u) = true := by
  have he : (fun i => pack a (x, u) (((Numbering.fin n).join a).index i)) = Sum.elim x u := by
    funext i
    change Sum.elim x u (((Numbering.fin n).join a).index.symm (((Numbering.fin n).join a).index i)) = _
    rw [Equiv.symm_apply_apply]
  rw [circuit, BooleanCircuit.eval_ofFormula, formula]
  erw [UnboundedFormula.rename_inputs_eval, he, UnboundedFormula.eval_both, Bool.and_eq_true]

/-- A bijection on accepting assignments, before reducing the count modulo two. -/
theorem circuit_count (C : Network (Fin n) β) (a : Numbering β) (f : Transcript n → Bool)
    (h : ∀ x, C.Computes x (f x)) :
    eventCount (Transcript (n + a.width)) (fun v => (C.circuit a).eval v = true) =
      eventCount (Transcript n) (fun x => f x = true) := by
  choose t ht he using h
  let P (p : Transcript n × (β → Bool)) := p.2 = t p.1 ∧ f p.1 = true
  have hp (p : Transcript n × (β → Bool)) : P p ↔ (C.circuit a).eval (pack a p) = true := by
    rcases p with ⟨x, u⟩
    rw [circuit_pack, ht]
    exact and_congr_right fun hu => by change u = t x at hu; subst u; rw [he]
  let e : {p // P p} ≃ {x : Transcript n // f x = true} :=
    { toFun := fun p => ⟨p.val.1, p.property.2⟩
      invFun := fun x => ⟨(x.val, t x.val), rfl, x.property⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl p.property.1.symm)
      right_inv := fun _ => rfl }
  let g : {p // P p} ≃ {v // (C.circuit a).eval v = true} := (pack a).subtypeEquiv hp
  rw [eventCount_card, eventCount_card]
  exact Nat.card_congr (g.symm.trans e)

theorem query_parity (C : Network (Fin n) β) (a : Numbering β) (f : Transcript n → Bool)
    (h : ∀ x, C.Computes x (f x)) :
    wordCircuitParity (C.query a) = StaticParity.parity f := by
  rw [query, wordCircuitParity, read_parity_circuit_encode]
  change circuitParity (C.circuit a) = _
  have hs : (∑ v : Transcript (n + a.width), indicator ((C.circuit a).eval v = true) (1 : Nat)) =
      eventCount (Transcript (n + a.width)) (fun v => (C.circuit a).eval v = true) := by
    classical
    unfold eventCount indicator
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [circuitParity, hs, circuit_count C a f h]
  rfl

end Network

namespace Quantifiers

theorem prefix_circuit_count (qs : Quantifiers) (p : UnboundedFormula (Inputs qs)) (s : Seed qs) :
    eventCount (Transcript (witnessWidth qs + (auxOrder qs).width))
        (fun v => (prefixCircuit qs p s).eval v = true) =
      eventCount (Transcript (witnessWidth qs)) (fun v => compile qs (matrix qs p) s v = true) :=
  Network.circuit_count _ _ _ (matrix_network_correct qs p s)

theorem prefix_query_exact (qs : Quantifiers) (p : UnboundedFormula (Inputs qs))
    (coins : Transcript (coinOrder qs).width) :
    wordCircuitParity (prefixQuery qs p coins) =
      StaticParity.parity (compile qs (matrix qs p) (readSeed qs coins)) :=
  Network.query_parity _ _ _ (matrix_network_correct qs p (readSeed qs coins))

theorem coin_order_card (qs : Quantifiers) : Fintype.card (CoinPosition qs) = (coinOrder qs).width :=
  (Fintype.card_congr (coinOrder qs).index).trans (Fintype.card_fin _)

/-- One raw parity query on a flat fair tape, for each Boolean matrix and
arbitrary finite quantifier prefix. -/
theorem prefix_query_error (qs : Quantifiers) (p : UnboundedFormula (Inputs qs)) :
    3 * eventCount (Transcript (coinOrder qs).width)
      (fun coins => wordCircuitParity (prefixQuery qs p coins) ≠ trueFor qs (matrix qs p)) ≤
        Fintype.card (Transcript (coinOrder qs).width) := by
  let e := Equiv.arrowCongr (coinOrder qs).index.symm (Equiv.refl Bool)
  let P (coins : Transcript (coinOrder qs).width) :=
    wordCircuitParity (prefixQuery qs p coins) ≠ trueFor qs (matrix qs p)
  let Q (t : CoinPosition qs → Bool) :=
    StaticParity.parity (compile qs (matrix qs p) (decodeSeed qs t)) ≠ trueFor qs (matrix qs p)
  have eq : eventCount _ P = eventCount _ Q := by
    rw [eventCount_card, eventCount_card]
    apply Nat.card_congr
    refine e.subtypeEquiv fun coins => ?_
    unfold P
    rw [prefix_query_exact]
    rfl
  have h := randomized_fair_parity_prefix qs (matrix qs p)
  change 3 * eventCount _ P ≤ _
  rw [eq, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← coin_order_card]
  exact h

end Quantifiers
end NPOracle.TodaExistential
