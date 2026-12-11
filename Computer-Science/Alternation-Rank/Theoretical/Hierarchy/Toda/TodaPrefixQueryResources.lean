import Theoretical.Hierarchy.Toda.TodaNetworkResources
import Theoretical.Hierarchy.Advice.RandomQueryError

namespace NPOracle.TodaExistential.Quantifiers

open Network Polynomial

private theorem extra_mono {n m a b : Nat} (hn : n ≤ m) (ha : a ≤ b) : exExtra n a ≤ exExtra m b := by
  simp only [exExtra]
  gcongr

private theorem ex_mono {n m w u a b : Nat} (hn : n ≤ m) (hw : w ≤ u) (ha : a ≤ b) :
    exCost n w a ≤ exCost m u b := by
  simp only [exCost, voteCost, hashCost, staticCost, widthCost]
  gcongr

private theorem all_mono {n m w u a b : Nat} (hn : n ≤ m) (hw : w ≤ u) (ha : a ≤ b) :
    allCost n w a ≤ allCost m u b := by
  simp only [allCost, exCost, voteCost, hashCost, negCost, exWidth, staticCost, widthCost]
  gcongr

private theorem neg_width {α : Type} (a : Numbering α) : a.neg.width = a.width := by
  simp [Numbering.neg, Numbering.batch, Numbering.join, Numbering.pair, Numbering.fin, Numbering.empty]

private theorem ex_width {α : Type} (n : Nat) (a : Numbering α) : (Numbering.ex n a).width = exExtra n a.width :=
  rfl

private theorem Fits.mono {α β : Type} {C : Network α β} {a b : Nat} (h : C.Fits a) (hab : a ≤ b) :
    C.Fits b := ⟨h.1.trans hab, h.2.trans hab⟩

private def Limits (qs : Quantifiers) (N a b : Nat) : Prop :=
  (auxOrder qs).width ≤ a ∧
  ∀ (α : Type) (p : (Inputs qs → α) → UnboundedFormula α), (∀ v, (p v).size ≤ N) →
    ∀ s, Bounded (network qs p s) b

private theorem limits_succ (qs : Quantifiers) (d N u a b : Nat)
    (hd : depth qs = d + 1) (hn : maxWidth qs ≤ N)
    (hw : ∀ t, depth t = d → maxWidth t ≤ N → witnessWidth t ≤ u)
    (ih : ∀ t, depth t = d → maxWidth t ≤ N → Limits t N a b) :
    Limits qs N (exExtra N a) (exCost N u b + allCost N u b) := by
  cases qs with
  | done => simp [depth] at hd
  | existsBits n rest | forallBits n rest =>
    have dn : depth rest = d := by change 1 + depth rest = _ at hd; omega
    have h₁ : n ≤ N := (le_max_left _ _).trans hn
    have h₂ : maxWidth rest ≤ N := (le_max_right _ _).trans hn
    have hr := hw rest dn h₂
    obtain ⟨ha, hb⟩ := ih rest dn h₂
    constructor
    · simp only [auxOrder, neg_width, ex_width]
      exact extra_mono h₁ ha
    · intro α p hp s v
      have h (seed : Seed rest) (x : Wires α n) :=
        hb α (fun y => p (Sum.elim x y)) (fun y => hp (Sum.elim x y)) seed
      first
      | exact Fits.mono (existential_bounded _ h s v) ((ex_mono h₁ hr le_rfl).trans (Nat.le_add_right _ _))
      | exact Fits.mono (universal_bounded _ h s v) ((all_mono h₁ hr le_rfl).trans (Nat.le_add_left _ _))

private theorem fixed_limits (d : Nat) :
    ∃ a b : Polynomial Nat, ∀ qs N, depth qs = d → maxWidth qs ≤ N → Limits qs N (a.eval N) (b.eval N) := by
  induction d with
  | zero =>
    refine ⟨0, 1 + X, fun qs N hd _ => ?_⟩
    cases qs with
    | done =>
      simp only [eval_zero, eval_add, eval_one, eval_X]
      exact ⟨le_rfl, fun α p hp _ _ => direct_fits _ (hp Empty.elim)⟩
    | existsBits _ _ | forallBits _ _ => simp [depth] at hd
  | succ d ih =>
    obtain ⟨a, b, ih⟩ := ih
    obtain ⟨w, _, hw⟩ := fixed_depth_resource_polynomials d
    refine ⟨exExtra X a, exCost X w b + allCost X w b, fun qs N hd hn => ?_⟩
    have h := limits_succ qs d N (w.eval N) (a.eval N) (b.eval N) hd hn
      (fun t ht he => (hw t N ht he).1) (fun t => ih t N)
    simpa only [exExtra, allCost, exCost, negCost, voteCost, hashCost, exWidth, staticCost, widthCost,
      eval_add, eval_mul, eval_zero, eval_one, eval_ofNat, eval_X] using h

/-- Uniform bounds over every prefix of the given depth. The same length
polynomial works on every tape and every matrix with at most N nodes. -/
theorem prefix_query_resources (d : Nat) :
    ∃ coins arity length : Polynomial Nat, ∀ (qs : Quantifiers) (p : UnboundedFormula (Inputs qs)) (N : Nat),
      depth qs = d → maxWidth qs ≤ N → p.size ≤ N →
        (coinOrder qs).width ≤ coins.eval N ∧
        witnessWidth qs + (auxOrder qs).width ≤ arity.eval N ∧
        ∀ t, (prefixQuery qs p t).length ≤ length.eval N := by
  obtain ⟨w, c, hw⟩ := fixed_depth_resource_polynomials d
  obtain ⟨a, b, hb⟩ := fixed_limits d
  refine ⟨c, w + a, 2 * (w + a) + 4 + (5 + (w + a)) * (1 + (b + b)), fun qs p N hd hn hp => ?_⟩
  obtain ⟨hw, hc⟩ := hw qs N hd hn
  obtain ⟨ha, hs⟩ := hb qs N hd hn
  rw [coin_order_card] at hc
  simp only [eval_add, eval_mul, eval_ofNat, eval_one]
  refine ⟨hc, Nat.add_le_add hw ha, fun t => ?_⟩
  have h := hs _ p.renameInputs (fun v => by rw [UnboundedFormula.rename_inputs_size]; exact hp)
    (readSeed qs t) id
  refine (Network.query_length (matrixNetwork qs p (readSeed qs t)) (auxOrder qs) h).trans ?_
  gcongr

end NPOracle.TodaExistential.Quantifiers
