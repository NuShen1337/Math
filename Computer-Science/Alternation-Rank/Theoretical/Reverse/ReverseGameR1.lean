import Theoretical.Reverse.ReverseGameR1Model
import Theoretical.Reverse.ReverseGameUtil
import Theoretical.Reverse.BlockConflict
import Theoretical.Rank.GlobalRankEncoding
import Theoretical.Rank.ActualRankEncoding

namespace NPOracle.ReverseGame

open ThresholdEncoding ActualRankEncoding SATQueryCertificate

/-! ### Encoding round-trips and basic `alpha` properties -/

theorem splitPair_joinPair {b : Nat} (u v : Transcript b) :
    splitPair (joinPair u v) = (u, v) := by
  ext i <;> simp [splitPair, joinPair]

theorem joinPair_splitPair {b : Nat} (xy : Transcript (2 * b)) :
    joinPair (splitPair xy).1 (splitPair xy).2 = xy := by
  funext i; dsimp [joinPair, splitPair]
  split
  · rfl
  · congr 1; ext; dsimp; omega

theorem readGraph_encode (G : SuccinctGraph) : readGraph (encodeGraph G) = some G := by
  cases G with
  | mk b v e =>
    simp only [readGraph, encodeGraph, readUnary_encode, readFrame_encode, bind, Option.bind_some]
    rw [← List.append_nil (encodeCircuit v), readCircuit_encode,
        ← List.append_nil (encodeCircuit e), readCircuit_encode]
    rfl

theorem readTotalGraph_encode (G : TotalSuccinctGraph) :
    readTotalGraph (encodeTotalGraph G) = some G := by
  cases G with
  | mk b e =>
    simp only [readTotalGraph, encodeTotalGraph, readUnary_encode, bind, Option.bind_some]
    rw [← List.append_nil (encodeCircuit e), readCircuit_encode]
    rfl

namespace SuccinctGraph

theorem adj_symm (G : SuccinctGraph) (u v : Transcript G.addrBits) : G.adj u v = G.adj v u :=
  Bool.or_comm _ _

theorem alpha_exists (G : SuccinctGraph) : ∃ α, G.IsAlpha α := by
  classical
  have hne : (Set.image Finset.card {S : Finset (Transcript G.addrBits) | G.IsIndepSet S}).Nonempty :=
    ⟨0, ∅, ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩, rfl⟩
  have hfin : (Set.image Finset.card {S : Finset (Transcript G.addrBits) | G.IsIndepSet S}).Finite :=
    (Set.toFinite _).image _
  obtain ⟨α, hα, hmax⟩ := hfin.exists_maximal hne
  refine ⟨α, hα, fun S hS => ?_⟩
  by_contra hlt
  have hge : α ≤ S.card := Nat.le_of_not_le hlt
  exact hlt (hmax ⟨S, hS, rfl⟩ hge)

theorem alpha_spec (G : SuccinctGraph) : G.IsAlpha G.alpha := by
  unfold alpha; rw [dite_eq_left G.alpha_exists]; exact Classical.choose_spec G.alpha_exists

theorem alpha_unique (G : SuccinctGraph) {α β : Nat} (hα : G.IsAlpha α) (hβ : G.IsAlpha β) : α = β := by
  obtain ⟨⟨S, hS, rfl⟩, hu1⟩ := hα
  obtain ⟨⟨T, hT, rfl⟩, hu2⟩ := hβ
  exact Nat.le_antisymm (hu2 S hS) (hu1 T hT)

theorem alpha_le_two_pow (G : SuccinctGraph) {α : Nat} (hα : G.IsAlpha α) : α ≤ 2 ^ G.addrBits := by
  obtain ⟨⟨S, _, rfl⟩, _⟩ := hα
  simpa [Fintype.card_fun] using Finset.card_le_univ S

end SuccinctGraph

namespace TotalSuccinctGraph

theorem adj_symm (G : TotalSuccinctGraph) (u v : Transcript G.addrBits) : G.adj u v = G.adj v u :=
  Bool.or_comm _ _

theorem toSuccinct_indep_iff (G : TotalSuccinctGraph) (S : Finset (Transcript G.addrBits)) :
    G.toSuccinct.IsIndepSet S ↔ G.IsIndepSet S := by
  simp only [toSuccinct, SuccinctGraph.IsIndepSet, SuccinctGraph.isValid, SuccinctGraph.adj,
    IsIndepSet, adj, BooleanCircuit.eval_constant, implies_true, true_and]
  exact Iff.rfl

theorem toSuccinct_alpha_iff (G : TotalSuccinctGraph) (α : Nat) :
    G.toSuccinct.IsAlpha α ↔ G.IsAlpha α :=
  and_congr
    (exists_congr fun S => and_congr_left fun _ => G.toSuccinct_indep_iff S)
    (forall_congr' fun S => imp_congr_left (G.toSuccinct_indep_iff S))

theorem alpha_exists (G : TotalSuccinctGraph) : ∃ α, G.IsAlpha α := by
  obtain ⟨α, hα⟩ := G.toSuccinct.alpha_exists
  exact ⟨α, (G.toSuccinct_alpha_iff α).mp hα⟩

theorem alpha_spec (G : TotalSuccinctGraph) : G.IsAlpha G.alpha := by
  unfold alpha; rw [dite_eq_left G.alpha_exists]; exact Classical.choose_spec G.alpha_exists

theorem alpha_unique (G : TotalSuccinctGraph) {α β : Nat} (hα : G.IsAlpha α) (hβ : G.IsAlpha β) : α = β :=
  G.toSuccinct.alpha_unique ((G.toSuccinct_alpha_iff α).mpr hα) ((G.toSuccinct_alpha_iff β).mpr hβ)

theorem alpha_le_two_pow (G : TotalSuccinctGraph) {α : Nat} (hα : G.IsAlpha α) : α ≤ 2 ^ G.addrBits :=
  G.toSuccinct.alpha_le_two_pow ((G.toSuccinct_alpha_iff α).mpr hα)

end TotalSuccinctGraph

/-! ### Dummy-vertex totalization (`α ↦ α + 1`) -/

def dummyVertex (b : Nat) : Transcript (b + 1) :=
  fun i => i.val == 0

def liftVertex {b : Nat} (u : Transcript b) : Transcript (b + 1) :=
  fun i => if h : i.val = 0 then false else u ⟨i.val - 1, by omega⟩

def lowerVertex {b : Nat} (x : Transcript (b + 1)) : Transcript b :=
  fun i => x ⟨i.val + 1, by omega⟩

private def isGoodTotal (G : SuccinctGraph) (x : Transcript (G.addrBits + 1)) : Bool :=
  (!x ⟨0, Nat.succ_pos _⟩ && G.isValid (lowerVertex x)) ||
    (x ⟨0, Nat.succ_pos _⟩ && (List.finRange G.addrBits).all fun i => !x ⟨i.val + 1, by omega⟩)

private theorem totalizeFormula_eval (G : SuccinctGraph) (tot vx vy exy eyx : Nat)
    (hb : 2 * (G.addrBits + 1) ≤ tot) (hvx : vx < tot) (hvy : vy < tot)
    (hexy : exy < tot) (heyx : eyx < tot) (val : Transcript tot)
    (x y : Transcript (G.addrBits + 1))
    (hx0 : val ⟨0, by omega⟩ = x ⟨0, Nat.succ_pos _⟩)
    (hy0 : val ⟨G.addrBits + 1, by omega⟩ = y ⟨0, Nat.succ_pos _⟩)
    (hxi : ∀ i : Fin G.addrBits, val ⟨i.val + 1, by omega⟩ = x ⟨i.val + 1, by omega⟩)
    (hyi : ∀ i : Fin G.addrBits, val ⟨G.addrBits + 2 + i.val, by omega⟩ = y ⟨i.val + 1, by omega⟩)
    (hv1 : val ⟨vx, hvx⟩ = G.isValid (lowerVertex x))
    (hv2 : val ⟨vy, hvy⟩ = G.isValid (lowerVertex y))
    (he1 : val ⟨exy, hexy⟩ = G.edge.eval (joinPair (lowerVertex x) (lowerVertex y)))
    (he2 : val ⟨eyx, heyx⟩ = G.edge.eval (joinPair (lowerVertex y) (lowerVertex x))) :
    (totalizeFormula G.addrBits tot vx vy exy eyx hb hvx hvy hexy heyx).eval val =
      if isGoodTotal G x && isGoodTotal G y then
        if !x ⟨0, Nat.succ_pos _⟩ && !y ⟨0, Nat.succ_pos _⟩ then G.adj (lowerVertex x) (lowerVertex y) else false
      else true := by
  simp only [totalizeFormula, UnboundedFormula.eval_select, UnboundedFormula.eval_both,
    UnboundedFormula.eval_either, UnboundedFormula.eval_neg, UnboundedFormula.eval_input,
    UnboundedFormula.eval_literal, hx0, hy0, hv1, hv2, he1, he2, SuccinctGraph.adj]
  have hdx : (UnboundedFormula.all fun i : Fin G.addrBits => UnboundedFormula.neg (.input (⟨i.val + 1, by omega⟩ : Fin _))).eval val =
      (List.finRange G.addrBits).all fun i => !x ⟨i.val + 1, by omega⟩ := by
    apply Bool.eq_iff_iff.mpr; simp [List.all_eq_true, hxi]
  have hdy : (UnboundedFormula.all fun i : Fin G.addrBits => UnboundedFormula.neg (.input (⟨G.addrBits + 2 + i.val, by omega⟩ : Fin _))).eval val =
      (List.finRange G.addrBits).all fun i => !y ⟨i.val + 1, by omega⟩ := by
    apply Bool.eq_iff_iff.mpr; simp [List.all_eq_true, hyi]
  rw [hdx, hdy]; rfl

private theorem totalize_edge_eval (G : SuccinctGraph) (x y : Transcript (G.addrBits + 1)) :
    (totalize G).edge.eval (joinPair x y) =
      if isGoodTotal G x && isGoodTotal G y then
        if !x ⟨0, Nat.succ_pos _⟩ && !y ⟨0, Nat.succ_pos _⟩ then
          G.adj (lowerVertex x) (lowerVertex y)
        else false
      else true := by
  let b := G.addrBits
  let n := 2 * (b + 1)
  let inp := joinPair x y
  let B0 := CircuitBody.empty n
  let argVx : Fin b → Fin (n + B0.gateCount) := fun i => ⟨i.val + 1, by simp [B0, n]; omega⟩
  let B1 := B0.embed G.valid argVx
  let vx := B0.embedOut G.valid argVx
  let argVy : Fin b → Fin (n + B1.gateCount) := fun i => ⟨b + 2 + i.val, by simp [B1, B0, n]; omega⟩
  let B2 := B1.embed G.valid argVy
  let vy := B1.embedOut G.valid argVy
  let argExy : Fin (2 * b) → Fin (n + B2.gateCount) := fun i =>
    ⟨if i.val < b then i.val + 1 else b + 2 + (i.val - b), by simp [B2, B1, B0, n]; split <;> omega⟩
  let B3 := B2.embed G.edge argExy
  let exy := B2.embedOut G.edge argExy
  let argEyx : Fin (2 * b) → Fin (n + B3.gateCount) := fun i =>
    ⟨if i.val < b then b + 2 + i.val else i.val - b + 1, by simp [B3, B2, B1, B0, n]; split <;> omega⟩
  let B4 := B3.embed G.edge argEyx
  let eyx := B3.embedOut G.edge argEyx
  have h1o : ∀ k hk hk0, B1.evalAll inp ⟨k, hk⟩ = inp ⟨k, hk0⟩ := fun k _ hk0 => B0.embed_eval_old G.valid argVx inp ⟨k, hk0⟩
  have h2o : ∀ k hk hk1, B2.evalAll inp ⟨k, hk⟩ = B1.evalAll inp ⟨k, hk1⟩ := fun k _ hk1 => B1.embed_eval_old G.valid argVy inp ⟨k, hk1⟩
  have h3o : ∀ k hk hk2, B3.evalAll inp ⟨k, hk⟩ = B2.evalAll inp ⟨k, hk2⟩ := fun k _ hk2 => B2.embed_eval_old G.edge argExy inp ⟨k, hk2⟩
  have h4o : ∀ k hk hk3, B4.evalAll inp ⟨k, hk⟩ = B3.evalAll inp ⟨k, hk3⟩ := fun k _ hk3 => B3.embed_eval_old G.edge argEyx inp ⟨k, hk3⟩
  have hin : ∀ k hk hkn, B4.evalAll inp ⟨k, hk⟩ = inp ⟨k, hkn⟩ := fun k hk hkn => by
    rw [h4o k hk (by dsimp [B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty]; omega),
        h3o k _ (by dsimp [B2, B1, B0, CircuitBody.embed, CircuitBody.empty]; omega),
        h2o k _ (by dsimp [B1, B0, CircuitBody.embed, CircuitBody.empty]; omega), h1o k _ hkn]
  have hx' : ∀ i : Fin b, inp ⟨i.val + 1, by omega⟩ = x ⟨i.val + 1, by omega⟩ := fun i => by
    simp only [inp, joinPair, show i.val + 1 < G.addrBits + 1 from Nat.succ_lt_succ i.isLt, dite_true]
  have hy' : ∀ i : Fin b, inp ⟨b + 2 + i.val, by omega⟩ = y ⟨i.val + 1, by omega⟩ := fun i => by
    simp only [inp, joinPair, show ¬ b + 2 + i.val < G.addrBits + 1 by dsimp [b]; omega, dite_false]
    exact congrArg y (Fin.ext (by dsimp [b]; omega))
  unfold totalize; dsimp only
  rw [CircuitBody.finish_eval, CircuitBody.push_eval_last]
  refine totalizeFormula_eval G _ _ _ _ _ _ _ _ _ _ (B4.evalAll inp) x y
    (by rw [hin 0 _ (by omega)]; simp only [inp, joinPair, Nat.succ_pos, dite_true])
    (by rw [hin (b + 1) _ (by omega)]
        simp only [inp, joinPair, show ¬ b + 1 < G.addrBits + 1 by dsimp [b]; omega, dite_false]
        exact congrArg y (Fin.ext (by dsimp [b]; omega)))
    (fun i => (hin _ _ (by omega)).trans (hx' i))
    (fun i => (hin _ _ (by omega)).trans (hy' i))
    ?_ ?_ ?_ ?_
  · rw [h4o vx.val _ (by have := vx.isLt; dsimp [B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty] at this ⊢; omega),
        h3o vx.val _ (by have := vx.isLt; dsimp [B2, B1, B0, CircuitBody.embed, CircuitBody.empty] at this ⊢; omega),
        h2o vx.val _ vx.isLt, B0.embed_eval_out G.valid argVx inp]
    congr 1; funext i; exact hx' i
  · rw [h4o vy.val _ (by have := vy.isLt; dsimp [B3, B2, B1, B0, CircuitBody.embed, CircuitBody.empty] at this ⊢; omega),
        h3o vy.val _ vy.isLt, B1.embed_eval_out G.valid argVy inp]
    congr 1; funext i; rw [h1o _ _ (by omega)]; exact hy' i
  · rw [h4o exy.val _ exy.isLt, B2.embed_eval_out G.edge argExy inp]
    congr 1; funext i
    rw [h2o _ _ (by dsimp [argExy, B1, B0, CircuitBody.embed, CircuitBody.empty]; split <;> omega),
        h1o _ _ (by split <;> omega)]
    by_cases hi : i.val < b
    · have hg : (⟨(argExy i).val, by dsimp [argExy]; split <;> omega⟩ : Fin (2 * (G.addrBits + 1))) =
          ⟨i.val + 1, by omega⟩ := Fin.ext (by simp [argExy, hi])
      rw [hg, hx' ⟨i.val, hi⟩]; simp [joinPair, show i.val < G.addrBits from hi]; rfl
    · have hg : (⟨(argExy i).val, by dsimp [argExy]; split <;> omega⟩ : Fin (2 * (G.addrBits + 1))) =
          ⟨b + 2 + (i.val - b), by omega⟩ := Fin.ext (by simp [argExy, hi])
      rw [hg, hy' ⟨i.val - b, by omega⟩]; simp [joinPair, show ¬ i.val < G.addrBits from hi]; rfl
  · rw [B3.embed_eval_out G.edge argEyx inp]
    congr 1; funext i
    rw [h3o _ _ (by dsimp [argEyx, B2, B1, B0, CircuitBody.embed, CircuitBody.empty]; split <;> omega),
        h2o _ _ (by dsimp [argEyx, B1, B0, CircuitBody.embed, CircuitBody.empty]; split <;> omega),
        h1o _ _ (by split <;> omega)]
    by_cases hi : i.val < b
    · have hg : (⟨(argEyx i).val, by dsimp [argEyx]; split <;> omega⟩ : Fin (2 * (G.addrBits + 1))) =
          ⟨b + 2 + i.val, by omega⟩ := Fin.ext (by simp [argEyx, hi])
      rw [hg, hy' ⟨i.val, hi⟩]; simp [joinPair, show i.val < G.addrBits from hi]; rfl
    · have hg : (⟨(argEyx i).val, by dsimp [argEyx]; split <;> omega⟩ : Fin (2 * (G.addrBits + 1))) =
          ⟨i.val - b + 1, by omega⟩ := Fin.ext (by simp [argEyx, hi])
      rw [hg, hx' ⟨i.val - b, by omega⟩]; simp [joinPair, show ¬ i.val < G.addrBits from hi]; rfl

theorem totalize_adj (G : SuccinctGraph) (x y : Transcript (G.addrBits + 1)) :
    (totalize G).adj x y =
      if isGoodTotal G x && isGoodTotal G y then
        if !x ⟨0, Nat.succ_pos _⟩ && !y ⟨0, Nat.succ_pos _⟩ then
          G.adj (lowerVertex x) (lowerVertex y)
        else false
      else true := by
  unfold TotalSuccinctGraph.adj
  rw [totalize_edge_eval, totalize_edge_eval]
  cases isGoodTotal G x <;> cases isGoodTotal G y <;>
    cases x ⟨0, Nat.succ_pos _⟩ <;> cases y ⟨0, Nat.succ_pos _⟩ <;>
    simp [SuccinctGraph.adj_symm]

private theorem isGoodTotal_dummy (G : SuccinctGraph) :
    isGoodTotal G (dummyVertex G.addrBits) = true := by
  simp [isGoodTotal, dummyVertex, List.all_eq_true]

private theorem isGoodTotal_lift (G : SuccinctGraph) (u : Transcript G.addrBits) :
    isGoodTotal G (liftVertex u) = G.isValid u := by
  have hlo : lowerVertex (liftVertex u) = u := funext fun _ => rfl
  simp [isGoodTotal, liftVertex, hlo]

private theorem isGoodTotal_true_eq_dummy (G : SuccinctGraph) (x : Transcript (G.addrBits + 1))
    (hx : x ⟨0, Nat.succ_pos _⟩ = true) (hg : isGoodTotal G x = true) :
    x = dummyVertex G.addrBits := by
  simp only [isGoodTotal, hx, Bool.not_true, Bool.false_and, Bool.false_or, Bool.true_and,
    List.all_eq_true, List.mem_finRange, forall_const, Bool.not_eq_true'] at hg
  funext i; dsimp [dummyVertex]
  cases hi : i.val with
  | zero => rw [show i = ⟨0, Nat.succ_pos _⟩ from Fin.ext hi, hx]; rfl
  | succ k => rw [show i = ⟨k + 1, by omega⟩ from Fin.ext hi, hg ⟨k, by omega⟩]; rfl

theorem totalize_alpha_iff (G : SuccinctGraph) (α : Nat) :
    G.IsAlpha α ↔ (totalize G).IsAlpha (α + 1) := by
  classical
  have hinj : Function.Injective (@liftVertex G.addrBits) := by
    intro u v h; funext i
    have := congrFun h ⟨i.val + 1, by omega⟩
    simpa [liftVertex] using this
  have hlift_ne_dum : ∀ u, liftVertex u ≠ dummyVertex G.addrBits := by
    intro u h; have := congrFun h ⟨0, Nat.succ_pos _⟩; simp [liftVertex, dummyVertex] at this
  have hlift_ind : ∀ S, G.IsIndepSet S →
      (totalize G).IsIndepSet (insert (dummyVertex G.addrBits) (S.image liftVertex)) ∧
        (insert (dummyVertex G.addrBits) (S.image liftVertex)).card = S.card + 1 := by
    intro S ⟨hv, ha⟩
    have hnot : dummyVertex G.addrBits ∉ S.image liftVertex := by
      simp only [Finset.mem_image, not_exists, not_and]; intro u _; exact hlift_ne_dum u
    refine ⟨fun x hx y hy hne => ?_, by rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj]⟩
    have hadj : TotalSuccinctGraph.adj (totalize G) (x : Transcript (G.addrBits + 1)) (y : Transcript (G.addrBits + 1)) =
        if isGoodTotal G x && isGoodTotal G y then
          if !x ⟨0, Nat.succ_pos _⟩ && !y ⟨0, Nat.succ_pos _⟩ then G.adj (lowerVertex x) (lowerVertex y) else false
        else true := totalize_adj G x y
    change TotalSuccinctGraph.adj (totalize G) x y = false
    rw [hadj]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact (hne rfl).elim
      · obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hy'
        simp [isGoodTotal_dummy, isGoodTotal_lift, hv v hvS, dummyVertex]
    · obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hx'
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · simp [isGoodTotal_dummy, isGoodTotal_lift, hv u huS, dummyVertex]
      · obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hy'
        have huv : u ≠ v := fun h => hne (congrArg liftVertex h)
        have hlo : ∀ w : Transcript G.addrBits, lowerVertex (liftVertex w) = w := fun _ => funext fun _ => rfl
        simp [isGoodTotal_lift, hv u huS, hv v hvS, liftVertex, hlo, ha u huS v hvS huv]
  have hdown : ∀ T : Finset (Transcript (G.addrBits + 1)), (totalize G).IsIndepSet T → T.card ≤ G.alpha + 1 := by
    intro T hT
    obtain ⟨_, hGmax⟩ := G.alpha_spec
    by_cases hbad : ∃ x ∈ T, isGoodTotal G x = false
    · obtain ⟨x, hxT, hxb⟩ := hbad
      have hle1 : T.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
        by_contra hab
        by_cases hax : a = x
        · subst hax
          have hadj : TotalSuccinctGraph.adj (totalize G) a b = false := hT a hxT b hb hab
          rw [totalize_adj G a b, hxb] at hadj; cases hadj
        · have hadj : TotalSuccinctGraph.adj (totalize G) x a = false := hT x hxT a ha (Ne.symm hax)
          rw [totalize_adj G x a, hxb] at hadj; cases hadj
      omega
    · push Not at hbad
      have hgood : ∀ x ∈ T, isGoodTotal G x = true := fun x hx => Bool.eq_true_of_not_eq_false (hbad x hx)
      let T0 : Finset (Transcript (G.addrBits + 1)) := T.filter fun x => !x ⟨0, Nat.succ_pos _⟩
      let S := T0.image lowerVertex
      have hSind : G.IsIndepSet S := by
        refine ⟨?_, ?_⟩
        · intro u hu; obtain ⟨x, hx0, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨hxT, hxf⟩ := Finset.mem_filter.mp hx0
          have hg := hgood x hxT
          have hxf' : x ⟨0, Nat.succ_pos _⟩ = false := Bool.not_eq_true' _ |>.mp hxf
          unfold isGoodTotal at hg; rw [hxf'] at hg; simpa using hg
        · intro u hu v hv huv
          obtain ⟨x, hx0, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨y, hy0, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨hxT, hxf⟩ := Finset.mem_filter.mp hx0
          obtain ⟨hyT, hyf⟩ := Finset.mem_filter.mp hy0
          have hxy : x ≠ y := fun h => huv (congrArg lowerVertex h)
          have hxf' : (!x ⟨0, Nat.succ_pos _⟩) = true := hxf
          have hyf' : (!y ⟨0, Nat.succ_pos _⟩) = true := hyf
          have hadj : TotalSuccinctGraph.adj (totalize G) x y = false := hT x hxT y hyT hxy
          rw [totalize_adj G x y, hgood x hxT, hgood y hyT, hxf', hyf'] at hadj
          exact hadj
      have hS_inj : Set.InjOn lowerVertex (T0 : Set (Transcript (G.addrBits + 1))) := by
        intro x hx y hy hxy
        have hxf : x ⟨0, Nat.succ_pos _⟩ = false := by simpa [T0] using (Finset.mem_filter.mp hx).2
        have hyf : y ⟨0, Nat.succ_pos _⟩ = false := by simpa [T0] using (Finset.mem_filter.mp hy).2
        funext i
        cases hi : i.val with
        | zero =>
          have : i = ⟨0, Nat.succ_pos _⟩ := Fin.ext hi; rw [this, hxf, hyf]
        | succ k =>
          have : i = ⟨k + 1, by omega⟩ := Fin.ext hi
          rw [this]; exact congrFun hxy ⟨k, by omega⟩
      have hsub : T ⊆ insert (dummyVertex G.addrBits) T0 := by
        intro x hxT
        cases h0 : x ⟨0, Nat.succ_pos _⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxT, by rw [h0]; rfl⟩)
        · exact Finset.mem_insert.mpr (Or.inl (isGoodTotal_true_eq_dummy G x h0 (hgood x hxT)))
      have hc1 : T.card ≤ T0.card + 1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hc2 : T0.card = S.card := (Finset.card_image_of_injOn hS_inj).symm
      have hc3 : S.card ≤ G.alpha := hGmax S hSind
      omega
  have hmain : (totalize G).IsAlpha (G.alpha + 1) := by
    obtain ⟨S, hS, hSc⟩ := G.alpha_spec.1
    obtain ⟨hTi, hTc⟩ := hlift_ind S hS
    exact ⟨⟨insert (dummyVertex G.addrBits) (S.image liftVertex), hTi, hTc.trans (congrArg (· + 1) hSc)⟩, hdown⟩
  constructor
  · intro hα; rw [G.alpha_unique hα G.alpha_spec]; exact hmain
  · intro hα
    have heq := (totalize G).alpha_unique hα hmain
    have : α = G.alpha := by omega
    rw [this]; exact G.alpha_spec

theorem totalize_alpha_zero (G : SuccinctGraph) :
    G.IsAlpha 0 ↔ (totalize G).IsAlpha 1 :=
  totalize_alpha_iff G 0

private theorem totalizeFormula_size (b tot vx vy exy eyx : Nat)
    (hb : 2 * (b + 1) ≤ tot) (hvx : vx < tot) (hvy : vy < tot) (hexy : exy < tot) (heyx : eyx < tot) :
    (totalizeFormula b tot vx vy exy eyx hb hvx hvy hexy heyx).size ≤ 16 * b + 120 := by
  unfold totalizeFormula; dsimp only
  simp only [UnboundedFormula.size_select, UnboundedFormula.size_both, UnboundedFormula.size_either,
    UnboundedFormula.size_neg, UnboundedFormula.size_input, UnboundedFormula.size_literal]
  have hd1 := UnboundedFormula.size_all_le (α := Fin tot) (n := b)
    (fun i => UnboundedFormula.neg (.input ⟨i.val + 1, by omega⟩)) 2 (fun _ => by simp)
  have hd2 := UnboundedFormula.size_all_le (α := Fin tot) (n := b)
    (fun i => UnboundedFormula.neg (.input ⟨b + 2 + i.val, by omega⟩)) 2 (fun _ => by simp)
  omega

theorem totalize_size (G : SuccinctGraph) :
    (totalize G).addrBits = G.addrBits + 1 ∧
    (totalize G).edge.gateCount = 2 * G.valid.gateCount + 2 * G.edge.gateCount + 1 ∧
    (totalize G).edge.formulaNodes ≤
      2 * G.valid.formulaNodes + 2 * G.edge.formulaNodes + 16 * G.addrBits + 120 := by
  refine ⟨rfl, ?_, ?_⟩
  · change 0 + G.valid.gateCount + G.valid.gateCount + G.edge.gateCount + G.edge.gateCount + 1 = _; omega
  · unfold totalize; dsimp only
    change (CircuitBody.push _ _).formulaNodes ≤ _
    rw [CircuitBody.push_formulaNodes, CircuitBody.embed_formulaNodes, CircuitBody.embed_formulaNodes,
        CircuitBody.embed_formulaNodes, CircuitBody.embed_formulaNodes]
    have hempty : (CircuitBody.empty (2 * (G.addrBits + 1))).formulaNodes = 0 := rfl
    rw [hempty]
    exact Nat.le_trans (Nat.add_le_add_left (totalizeFormula_size _ _ _ _ _ _ _ _ _ _ _) _) (by omega)

/-! ### Flip-block conflict graph semantics and R1 -/

theorem localLEFormula_eval {α : Type} {q : Nat} (G : CertificateVerifier.Signs q) (i : Fin q)
    (x y : Fin q → UnboundedFormula α) (v : α → Bool) :
    (localLEFormula G i x y).eval v = true ↔
      LocalLE G.graph i (history (fun k => (x k).eval v) i) (history (fun k => (y k).eval v) i) := by
  simp only [localLEFormula, UnboundedFormula.eval_all, UnboundedFormula.eval_both, Bool.and_eq_true,
    LocalLE, CertificateVerifier.Signs.graph, history]
  refine forall_congr' fun j => ?_
  constructor
  · rintro ⟨hp, hn⟩
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · simp only [h1, ite_true, formulaImplies, UnboundedFormula.eval_either, UnboundedFormula.eval_neg,
        h2, Bool.not_true, Bool.false_or] at hp; exact hp
    · simp only [h1, ite_true, formulaImplies, UnboundedFormula.eval_either, UnboundedFormula.eval_neg,
        h2, Bool.not_true, Bool.false_or] at hn; exact hn
  · rintro ⟨hp, hn⟩
    constructor
    · cases h1 : G.positive i j
      · simp
      · simp only [ite_true, formulaImplies, UnboundedFormula.eval_either, UnboundedFormula.eval_neg,
          Bool.or_eq_true, Bool.not_eq_true']
        cases h2 : (x ⟨j.val, j.isLt.trans i.isLt⟩).eval v
        · exact Or.inl rfl
        · exact Or.inr (hp h1 h2)
    · cases h1 : G.negative i j
      · simp
      · simp only [ite_true, formulaImplies, UnboundedFormula.eval_either, UnboundedFormula.eval_neg,
          Bool.or_eq_true, Bool.not_eq_true']
        cases h2 : (y ⟨j.val, j.isLt.trans i.isLt⟩).eval v
        · exact Or.inl rfl
        · exact Or.inr (hn h1 h2)

theorem compatFormula_eval {α : Type} {q : Nat} (G : CertificateVerifier.Signs q)
    (x y : Fin q → UnboundedFormula α) (v : α → Bool) :
    (compatFormula G x y).eval v = true ↔
      Compatible G.graph (fun k => (x k).eval v) (fun k => (y k).eval v) := by
  simp only [compatFormula, UnboundedFormula.eval_all, formulaImplies, UnboundedFormula.eval_either,
    UnboundedFormula.eval_neg, Bool.or_eq_true, Bool.not_eq_true', Compatible, ← localLEFormula_eval]
  refine forall_congr' fun i => ?_
  cases (x i).eval v <;> cases (localLEFormula G i x y).eval v <;> simp

theorem blocksBeforeFormula_eval {α : Type} {q : Nat} (G : CertificateVerifier.Signs q)
    (u v u' v' : Fin q → UnboundedFormula α) (val : α → Bool) :
    (blocksBeforeFormula G u v u' v').eval val = true ↔
      BlocksBefore G.graph
        (fun t => if t then (fun k => (v k).eval val) else (fun k => (u k).eval val))
        (fun t => if t then (fun k => (v' k).eval val) else (fun k => (u' k).eval val)) := by
  simp only [blocksBeforeFormula, UnboundedFormula.eval_both, Bool.and_eq_true,
    formulaWordLt_eval, compatFormula_eval, BlocksBefore]
  constructor
  · rintro ⟨hlt, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨hlt, fun a b => by cases a <;> cases b <;> assumption⟩
  · rintro ⟨hlt, hc⟩
    exact ⟨hlt, ⟨hc false false, hc false true⟩, ⟨hc true false, hc true true⟩⟩

theorem blockEdgeCircuit_eval {q : Nat} (G : CertificateVerifier.Signs q)
    (x y : Transcript (2 * q)) :
    (blockEdgeCircuit G).eval (joinPair x y) = true ↔
      blockConflict G.graph (transcriptToBlock x) (transcriptToBlock y) := by
  unfold blockEdgeCircuit blockConflict
  rw [BooleanCircuit.eval_ofFormula]
  simp only [UnboundedFormula.eval_neg, UnboundedFormula.eval_either]
  have hu : (fun k : Fin q => joinPair x y ⟨k.val, by omega⟩) = (splitPair x).1 := by
    funext k; simp [joinPair, splitPair, show k.val < 2 * q by omega]
  have hv : (fun k : Fin q => joinPair x y ⟨q + k.val, by omega⟩) = (splitPair x).2 := by
    funext k; simp [joinPair, splitPair, show q + k.val < 2 * q by omega]
  have hu' : (fun k : Fin q => joinPair x y ⟨2 * q + k.val, by omega⟩) = (splitPair y).1 := by
    funext k; simp only [joinPair, splitPair, show ¬ 2 * q + k.val < 2 * q by omega, dite_false]
    congr 1; ext; dsimp; omega
  have hv' : (fun k : Fin q => joinPair x y ⟨3 * q + k.val, by omega⟩) = (splitPair y).2 := by
    funext k; simp only [joinPair, splitPair, show ¬ 3 * q + k.val < 2 * q by omega, dite_false]
    congr 1; ext; dsimp; omega
  have h1 := blocksBeforeFormula_eval G
    (fun i => (.input ⟨i.val, by omega⟩ : UnboundedFormula (Fin (2 * (2 * q)))))
    (fun i => .input ⟨q + i.val, by omega⟩)
    (fun i => .input ⟨2 * q + i.val, by omega⟩)
    (fun i => .input ⟨3 * q + i.val, by omega⟩)
    (joinPair x y)
  have h2 := blocksBeforeFormula_eval G
    (fun i => (.input ⟨2 * q + i.val, by omega⟩ : UnboundedFormula (Fin (2 * (2 * q)))))
    (fun i => .input ⟨3 * q + i.val, by omega⟩)
    (fun i => .input ⟨i.val, by omega⟩)
    (fun i => .input ⟨q + i.val, by omega⟩)
    (joinPair x y)
  simp only [UnboundedFormula.eval_input, hu, hv, hu', hv'] at h1 h2
  rw [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff, ne_eq, ne_eq, h1, h2]
  unfold transcriptToBlock; tauto

theorem localLEFormula_size {α : Type} {q : Nat} (G : CertificateVerifier.Signs q) (i : Fin q)
    (x y : Fin q → UnboundedFormula α) (hx : ∀ k, (x k).size = 1) (hy : ∀ k, (y k).size = 1) :
    (localLEFormula G i x y).size ≤ 1 + 9 * q := by
  apply (UnboundedFormula.size_all_le _ 9 ?_).trans (by have := i.isLt; nlinarith)
  intro j
  simp only [UnboundedFormula.size_both]
  cases G.positive i j <;> cases G.negative i j <;> simp [formulaImplies, hx, hy]

theorem compatFormula_size {α : Type} {q : Nat} (G : CertificateVerifier.Signs q)
    (x y : Fin q → UnboundedFormula α) (hx : ∀ k, (x k).size = 1) (hy : ∀ k, (y k).size = 1) :
    (compatFormula G x y).size ≤ 1 + q * (7 + 9 * q) := by
  apply UnboundedFormula.size_all_le
  intro i
  have hl := localLEFormula_size G i x y hx hy
  simp only [formulaImplies, UnboundedFormula.size_either, UnboundedFormula.size_neg, hx, hy]
  omega

theorem blocksBeforeFormula_size {α : Type} {q : Nat} (G : CertificateVerifier.Signs q)
    (u v u' v' : Fin q → UnboundedFormula α)
    (hu : ∀ k, (u k).size = 1) (hv : ∀ k, (v k).size = 1)
    (hu' : ∀ k, (u' k).size = 1) (hv' : ∀ k, (v' k).size = 1) :
    (blocksBeforeFormula G u v u' v').size ≤ 10 + 34 * q + 45 * q * q := by
  have hlt := formulaWordLt_size v u' 1 (fun k => (hv k).le) (fun k => (hu' k).le)
  have h1 := compatFormula_size G u u' hu hu'
  have h2 := compatFormula_size G u v' hu hv'
  have h3 := compatFormula_size G v u' hv hu'
  have h4 := compatFormula_size G v v' hv hv'
  simp only [blocksBeforeFormula, UnboundedFormula.size_both]
  nlinarith

theorem blockEdgeCircuit_size {q : Nat} (G : CertificateVerifier.Signs q) :
    (blockEdgeCircuit G).gateCount = 1 ∧
    (blockEdgeCircuit G).formulaNodes ≤ 25 + 68 * q + 90 * q * q := by
  refine ⟨rfl, ?_⟩
  unfold blockEdgeCircuit
  have hfn : ∀ p : UnboundedFormula (Fin (2 * (2 * q))), (BooleanCircuit.ofFormula p).formulaNodes = p.size := by
    intro p; simp [BooleanCircuit.ofFormula, BooleanCircuit.formulaNodes, List.finRange_succ]
  rw [hfn]
  have h1 := blocksBeforeFormula_size G
    (fun i => (.input ⟨i.val, by omega⟩ : UnboundedFormula (Fin (2 * (2 * q)))))
    (fun i => .input ⟨q + i.val, by omega⟩)
    (fun i => .input ⟨2 * q + i.val, by omega⟩)
    (fun i => .input ⟨3 * q + i.val, by omega⟩)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have h2 := blocksBeforeFormula_size G
    (fun i => (.input ⟨2 * q + i.val, by omega⟩ : UnboundedFormula (Fin (2 * (2 * q)))))
    (fun i => .input ⟨3 * q + i.val, by omega⟩)
    (fun i => .input ⟨i.val, by omega⟩)
    (fun i => .input ⟨q + i.val, by omega⟩)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  simp only [UnboundedFormula.size_neg, UnboundedFormula.size_either]
  have h1' : (blocksBeforeFormula G
      (fun i : Fin q => (.input ⟨i.val, by omega⟩ : UnboundedFormula (Fin (2 * (2 * q)))))
      (fun i => .input ⟨q + i.val, by omega⟩)
      (fun i => .input ⟨2 * q + i.val, by omega⟩)
      (fun i => .input ⟨3 * q + i.val, by omega⟩)).size ≤ 10 + 34 * q + 45 * q * q := h1
  linarith

theorem blockEquiv_left {q : Nat} (xy : Transcript (2 * q)) :
    blockToTranscript (transcriptToBlock xy) = xy := joinPair_splitPair xy

theorem blockEquiv_right {q : Nat} (B : Block q) :
    transcriptToBlock (blockToTranscript B) = B := by
  funext t; cases t <;> simp [transcriptToBlock, blockToTranscript, splitPair_joinPair]

private theorem globalBlockValidFormula_eval {q tot : Nat} (G : CertificateVerifier.Signs q)
    (g : Transcript q → Bool) (h gu gv : Fin tot) (hq : 2 * q ≤ tot) (val : Transcript tot)
    (u v : Transcript q)
    (hu : ∀ i : Fin q, val ⟨i.val, by omega⟩ = u i)
    (hv : ∀ i : Fin q, val ⟨q + i.val, by omega⟩ = v i)
    (hh : val h = g (zeroTranscript q))
    (hgu : val gu = g u) (hgv : val gv = g v) :
    (globalBlockValidFormula G h gu gv hq).eval val = true ↔
      binaryValue u < binaryValue v ∧ Compatible G.graph u v ∧
      g u ≠ g (zeroTranscript q) ∧ g v = g (zeroTranscript q) := by
  simp only [globalBlockValidFormula, UnboundedFormula.eval_both, Bool.and_eq_true,
    formulaWordLt_eval, compatFormula_eval, UnboundedFormula.eval_xor, UnboundedFormula.eval_agree,
    UnboundedFormula.eval_input, hh, hgu, hgv, show (fun i : Fin q => val ⟨i.val, by omega⟩) = u from funext hu,
    show (fun i : Fin q => val ⟨q + i.val, by omega⟩) = v from funext hv]
  cases g u <;> cases g (zeroTranscript q) <;> cases g v <;> simp

private theorem eval_block_prefix {q : Nat} (_G : CertificateVerifier.Signs q) (out : BooleanCircuit q)
    (xy : Transcript (2 * q)) :
    let B0 := CircuitBody.empty (2 * q)
    let B1 := B0.push (.literal false)
    let z0 := B0.lastWire (.literal false)
    let B2 := B1.embed out (fun _ => z0)
    let hw := B1.embedOut out (fun _ => z0)
    let B3 := B2.embed out (fun i => ⟨i.val, by simp [B2, B1, B0]; omega⟩)
    let gu := B2.embedOut out (fun i => ⟨i.val, by simp [B2, B1, B0]; omega⟩)
    let B4 := B3.embed out (fun i => ⟨q + i.val, by simp [B3, B2, B1, B0]; omega⟩)
    let gv := B3.embedOut out (fun i => ⟨q + i.val, by simp [B3, B2, B1, B0]; omega⟩)
    (∀ i : Fin q, B4.evalAll xy ⟨i.val, by omega⟩ = (splitPair xy).1 i) ∧
    (∀ i : Fin q, B4.evalAll xy ⟨q + i.val, by omega⟩ = (splitPair xy).2 i) ∧
    B4.evalAll xy ⟨hw.val, by have := hw.isLt; dsimp [B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.push, CircuitBody.empty] at this ⊢; omega⟩ =
      out.eval (zeroTranscript q) ∧
    B4.evalAll xy ⟨gu.val, by have := gu.isLt; dsimp [B4, B3, B2, B1, B0, CircuitBody.embed, CircuitBody.push, CircuitBody.empty] at this ⊢; omega⟩ =
      out.eval (splitPair xy).1 ∧
    B4.evalAll xy gv = out.eval (splitPair xy).2 := by
  intro B0 B1 z0 B2 hw B3 gu B4 gv
  have h1o := B0.push_eval_old (.literal false) xy
  have h2o := B1.embed_eval_old out (fun _ => z0) xy
  have h3o := B2.embed_eval_old out (fun i => ⟨i.val, by simp [B2, B1, B0]; omega⟩) xy
  have h4o := B3.embed_eval_old out (fun i => ⟨q + i.val, by simp [B3, B2, B1, B0]; omega⟩) xy
  have h1o' : ∀ (k : Nat) (hk : k < 2 * q + B1.gateCount) (hk0 : k < 2 * q), B1.evalAll xy ⟨k, hk⟩ = xy ⟨k, hk0⟩ :=
    fun k _ hk0 => h1o ⟨k, hk0⟩
  have h2o' : ∀ (k : Nat) (hk : k < 2 * q + B2.gateCount) (hk1 : k < 2 * q + B1.gateCount), B2.evalAll xy ⟨k, hk⟩ = B1.evalAll xy ⟨k, hk1⟩ :=
    fun k _ hk1 => h2o ⟨k, hk1⟩
  have h3o' : ∀ (k : Nat) (hk : k < 2 * q + B3.gateCount) (hk2 : k < 2 * q + B2.gateCount), B3.evalAll xy ⟨k, hk⟩ = B2.evalAll xy ⟨k, hk2⟩ :=
    fun k _ hk2 => h3o ⟨k, hk2⟩
  have h4o' : ∀ (k : Nat) (hk : k < 2 * q + B4.gateCount) (hk3 : k < 2 * q + B3.gateCount), B4.evalAll xy ⟨k, hk⟩ = B3.evalAll xy ⟨k, hk3⟩ :=
    fun k _ hk3 => h4o ⟨k, hk3⟩
  have hin : ∀ (k : Nat) (hk : k < 2 * q + B4.gateCount) (hkq : k < 2 * q), B4.evalAll xy ⟨k, hk⟩ = xy ⟨k, hkq⟩ := by
    intro k hk hkq
    rw [h4o' k hk (by dsimp [B3, B2, B1, B0, CircuitBody.embed, CircuitBody.push, CircuitBody.empty]; omega),
        h3o' k _ (by dsimp [B2, B1, B0, CircuitBody.embed, CircuitBody.push, CircuitBody.empty]; omega),
        h2o' k _ (by dsimp [B1, B0, CircuitBody.push, CircuitBody.empty]; omega),
        h1o' k _ hkq]
  refine ⟨fun i => hin _ _ _, fun i => hin _ _ _, ?_, ?_, ?_⟩
  · rw [h4o' hw.val _ (by have := hw.isLt; dsimp [B3, B2, CircuitBody.embed] at this ⊢; omega),
        h3o' hw.val _ hw.isLt, B1.embed_eval_out out (fun _ => z0) xy]
    congr 1; funext _; exact B0.push_eval_last (.literal false) xy
  · rw [h4o' gu.val _ gu.isLt, B2.embed_eval_out out _ xy]
    congr 1; funext i
    rw [h2o' i.val _ (by dsimp [B1, B0, CircuitBody.push, CircuitBody.empty]; omega), h1o' i.val _ (by omega)]; rfl
  · rw [B3.embed_eval_out out _ xy]
    congr 1; funext i
    rw [h3o' (q + i.val) _ (by dsimp [B2, B1, B0, CircuitBody.embed, CircuitBody.push, CircuitBody.empty]; omega),
        h2o' (q + i.val) _ (by dsimp [B1, B0, CircuitBody.push, CircuitBody.empty]; omega),
        h1o' (q + i.val) _ (by omega)]; rfl

theorem compileGlobalBlockGraph_valid_iff (I : GlobalRankEncoding.Instance) (xy : Transcript (2 * I.queries)) :
    (compileGlobalBlockGraph I).isValid xy = true ↔
      LegalBlock I.signs.graph I.outputCircuit.eval (topSystem I.queries) (transcriptToBlock xy) := by
  obtain ⟨hu, hv, hh, hgu, hgv⟩ := eval_block_prefix I.signs I.outputCircuit xy
  unfold SuccinctGraph.isValid compileGlobalBlockGraph; dsimp only
  rw [CircuitBody.finish_eval, CircuitBody.push_eval_last]
  refine (globalBlockValidFormula_eval I.signs I.outputCircuit.eval _ _ _ (Nat.le_add_right _ _) _
    (splitPair xy).1 (splitPair xy).2 hu hv hh hgu hgv).trans ?_
  simp [LegalBlock, transcriptToBlock, Certified, CertifiedBefore, topSystem]

theorem compileActualBlockGraph_valid_iff (I : ActualRankEncoding.Instance) (xy : Transcript (2 * I.queries)) :
    (compileActualBlockGraph I).isValid xy = true ↔
      LegalBlock I.signs.graph I.outputCircuit.eval I.system (transcriptToBlock xy) := by
  obtain ⟨hu, hv, hh, hgu, hgv⟩ := eval_block_prefix I.signs I.outputCircuit xy
  unfold SuccinctGraph.isValid compileActualBlockGraph; dsimp only
  let q := I.queries
  let B0 := CircuitBody.empty (2 * q)
  let B1 := B0.push (.literal false)
  let z0 := B0.lastWire (.literal false)
  let B2 := B1.embed I.outputCircuit (fun _ => z0)
  let hw := B1.embedOut I.outputCircuit (fun _ => z0)
  let B3 := B2.embed I.outputCircuit (fun i => ⟨i.val, by simp [B2, B1, B0]; omega⟩)
  let gu := B2.embedOut I.outputCircuit (fun i => ⟨i.val, by simp [B2, B1, B0]; omega⟩)
  let B4 := B3.embed I.outputCircuit (fun i => ⟨q + i.val, by simp [B3, B2, B1, B0]; omega⟩)
  let gv := B3.embedOut I.outputCircuit (fun i => ⟨q + i.val, by simp [B3, B2, B1, B0]; omega⟩)
  let argLu : (i : Fin q) → Fin i.val → Fin (2 * q + B4.gateCount) := fun i j => ⟨j.val, by have := j.isLt; have := i.isLt; omega⟩
  let B5 := B4.embedFamily I.localCircuit argLu
  let lu := B4.embedFamilyOut I.localCircuit argLu
  let argLv : (i : Fin q) → Fin i.val → Fin (2 * q + B5.gateCount) := fun i j => ⟨q + j.val, by have := j.isLt; have := i.isLt; omega⟩
  let B6 := B5.embedFamily I.localCircuit argLv
  let lv := B5.embedFamilyOut I.localCircuit argLv
  have h5o := B4.embedFamily_eval_old I.localCircuit argLu xy
  have h6o := B5.embedFamily_eval_old I.localCircuit argLv xy
  have h5le : B4.gateCount ≤ B5.gateCount := by
    have h := CircuitBody.embedFamily_gateCount B4 I.localCircuit argLu
    exact Nat.le.intro h.symm
  have h6le : B5.gateCount ≤ B6.gateCount := by
    have h := CircuitBody.embedFamily_gateCount B5 I.localCircuit argLv
    exact Nat.le.intro h.symm
  have h46 : ∀ (k : Nat) (hk : k < 2 * q + B6.gateCount) (hk4 : k < 2 * q + B4.gateCount),
      B6.evalAll xy ⟨k, hk⟩ = B4.evalAll xy ⟨k, hk4⟩ := fun k _ hk4 =>
    (h6o ⟨k, by omega⟩).trans (h5o ⟨k, hk4⟩)
  have hlu : ∀ (i : Fin q) (hk : (lu i).val < 2 * q + B6.gateCount), B6.evalAll xy ⟨(lu i).val, hk⟩ =
      (I.localCircuit i).eval (history (splitPair xy).1 i) := by
    intro i _
    rw [h6o (lu i), B4.embedFamily_eval_out I.localCircuit argLu xy i]
    congr 1; funext j; exact hu ⟨j.val, j.isLt.trans i.isLt⟩
  have hlv : ∀ i : Fin q, B6.evalAll xy (lv i) = (I.localCircuit i).eval (history (splitPair xy).2 i) := by
    intro i; rw [B5.embedFamily_eval_out I.localCircuit argLv xy i]
    congr 1; funext j; rw [h5o ⟨q + j.val, by omega⟩]; exact hv ⟨j.val, j.isLt.trans i.isLt⟩
  rw [CircuitBody.finish_eval, CircuitBody.push_eval_last, UnboundedFormula.eval_both, Bool.and_eq_true]
  refine (and_congr (globalBlockValidFormula_eval I.signs I.outputCircuit.eval _ _ _ (Nat.le_add_right _ _)
    (B6.evalAll xy) (splitPair xy).1 (splitPair xy).2
    (fun i => (h46 i.val _ (by omega)).trans (hu i))
    (fun i => (h46 (q + i.val) _ (by omega)).trans (hv i))
    ((h46 hw.val _ (by have := hw.isLt; dsimp [B4, B3, B2, CircuitBody.embed] at this ⊢; omega)).trans hh)
    ((h46 gu.val _ (by have := gu.isLt; dsimp [B4, B3, CircuitBody.embed] at this ⊢; omega)).trans hgu)
    ((h46 gv.val _ gv.isLt).trans hgv)) Iff.rfl).trans ?_
  have hcert_eval : ∀ i : Fin q,
      B6.evalAll xy ⟨i.val, by omega⟩ = (splitPair xy).1 i ∧
      B6.evalAll xy ⟨q + i.val, by omega⟩ = (splitPair xy).2 i :=
    fun i => ⟨(h46 i.val _ (by omega)).trans (hu i), (h46 (q + i.val) _ (by omega)).trans (hv i)⟩
  simp only [UnboundedFormula.eval_all, UnboundedFormula.eval_both, formulaImplies,
    UnboundedFormula.eval_either, UnboundedFormula.eval_neg, UnboundedFormula.eval_input,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    LegalBlock, transcriptToBlock, Certified, CertifiedBefore, ActualRankEncoding.Instance.system]
  refine ⟨fun ⟨⟨a1, a2, a3, a4⟩, hall⟩ => ⟨a1, a2, a3, a4, fun t i _ => ?_⟩,
          fun ⟨a1, a2, a3, a4, hall⟩ => ⟨⟨a1, a2, a3, a4⟩, fun i => ?_⟩⟩
  · obtain ⟨h1i, h2i⟩ := hcert_eval i
    obtain ⟨hl, hr⟩ := hall i
    have hlu_lt : (lu i).val < 2 * q + B6.gateCount :=
      Nat.lt_of_lt_of_le (show (lu i).val < 2 * q + B5.gateCount from (lu i).isLt) (by omega)
    have hlu' : B6.evalAll xy ⟨(lu i).val, hlu_lt⟩ = (I.localCircuit i).eval (history (splitPair xy).1 i) :=
      hlu i hlu_lt
    have hlv' : B6.evalAll xy (lv i) = (I.localCircuit i).eval (history (splitPair xy).2 i) := hlv i
    rw [h1i, hlu'] at hl; rw [h2i, hlv'] at hr
    cases t
    · intro hx; change (splitPair xy).1 i = true at hx; rw [hx] at hl; exact hl.resolve_left (by simp)
    · intro hx; change (splitPair xy).2 i = true at hx; rw [hx] at hr; exact hr.resolve_left (by simp)
  · obtain ⟨h1i, h2i⟩ := hcert_eval i
    rw [h1i, h2i, hlu i _, hlv i]
    constructor
    · cases hx : (splitPair xy).1 i
      · exact Or.inl rfl
      · exact Or.inr (hall false i i.isLt hx)
    · cases hx : (splitPair xy).2 i
      · exact Or.inl rfl
      · exact Or.inr (hall true i i.isLt hx)

private theorem blockGraph_alpha_iff {q : Nat} (G : CertificateVerifier.Signs q) (g : Transcript q → Bool)
    (H : System q) (vCirc : BooleanCircuit (2 * q))
    (hv : ∀ xy, vCirc.eval xy = true ↔ LegalBlock G.graph g H (transcriptToBlock xy)) (α : Nat) :
    SuccinctGraph.IsAlpha ⟨2 * q, vCirc, blockEdgeCircuit G⟩ α ↔ IsBlockConflictNumber G.graph g H α := by
  classical
  have hinj1 : Function.Injective (@transcriptToBlock q) := Function.LeftInverse.injective blockEquiv_left
  have hinj2 : Function.Injective (@blockToTranscript q) := Function.LeftInverse.injective blockEquiv_right
  have hadj : ∀ x y : Transcript (2 * q), SuccinctGraph.adj ⟨2 * q, vCirc, blockEdgeCircuit G⟩ x y = false ↔
      ¬ blockConflict G.graph (transcriptToBlock x) (transcriptToBlock y) := by
    intro x y
    change ((blockEdgeCircuit G).eval (joinPair x y) || (blockEdgeCircuit G).eval (joinPair y x)) = false ↔ _
    rw [Bool.or_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff, ne_eq, ne_eq,
        blockEdgeCircuit_eval G x y, blockEdgeCircuit_eval G y x]
    unfold blockConflict; tauto
  constructor
  · rintro ⟨⟨S, ⟨hSv, hSa⟩, hSc⟩, hmax⟩
    refine ⟨⟨S.image transcriptToBlock, ⟨?_, ?_⟩, (Finset.card_image_of_injective _ hinj1).trans hSc⟩, ?_⟩
    · intro B hB; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hB; exact (hv x).mp (hSv x hx)
    · intro A hA B hB hne
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB
      exact (hadj x y).mp (hSa x hx y hy fun h => hne (congrArg _ h))
    · intro T ⟨hTv, hTa⟩
      rw [← Finset.card_image_of_injective T hinj2]
      apply hmax
      refine ⟨?_, ?_⟩
      · intro x hx; obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hx
        exact (hv _).mpr (by rw [blockEquiv_right]; exact hTv B hB)
      · intro x hx y hy hne
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hy
        rw [hadj, blockEquiv_right, blockEquiv_right]
        exact hTa A hA B hB fun h => hne (congrArg _ h)
  · rintro ⟨⟨T, ⟨hTv, hTa⟩, hTc⟩, hmax⟩
    refine ⟨⟨T.image blockToTranscript, ⟨?_, ?_⟩, (Finset.card_image_of_injective _ hinj2).trans hTc⟩, ?_⟩
    · intro x hx; obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hx
      exact (hv _).mpr (by rw [blockEquiv_right]; exact hTv B hB)
    · intro x hx y hy hne
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hy
      rw [hadj, blockEquiv_right, blockEquiv_right]
      exact hTa A hA B hB fun h => hne (congrArg _ h)
    · intro S ⟨hSv, hSa⟩
      rw [← Finset.card_image_of_injective S hinj1]
      apply hmax
      refine ⟨?_, ?_⟩
      · intro B hB; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hB; exact (hv x).mp (hSv x hx)
      · intro A hA B hB hne
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB
        exact (hadj x y).mp (hSa x hx y hy fun h => hne (congrArg _ h))

theorem run_topSystem (q : Nat) : run (topSystem q) = fun _ => true := by
  funext i; rw [run]; exact @decide_eq_true _ (Classical.propDecidable _) trivial

theorem compileGlobalBlockGraph_rank (I : GlobalRankEncoding.Instance) {k : Nat}
    (hr : IsRank I.signs.graph I.outputCircuit.eval (topSystem I.queries) k) :
    ∃ α, (compileGlobalBlockGraph I).IsAlpha α ∧
      k = 2 * α + (if I.outputCircuit.eval (zeroTranscript I.queries) =
        I.outputCircuit.eval (fun _ => true) then 0 else 1) := by
  obtain ⟨α, hα, hk⟩ := rank_eq_twice_block_conflict_number (fun _ _ _ _ _ => trivial) hr
  have hrt : run (fun (_ : Fin I.queries) _ => True) = fun _ => true := run_topSystem I.queries
  rw [hrt] at hk
  refine ⟨α, ?_, hk⟩
  exact (blockGraph_alpha_iff I.signs I.outputCircuit.eval (topSystem I.queries)
    (compileGlobalBlockGraph I).valid (compileGlobalBlockGraph_valid_iff I) α).mpr hα

theorem compileActualBlockGraph_rank (I : ActualRankEncoding.Instance)
    (hres : Respects I.signs.graph I.system) {k : Nat}
    (hr : IsRank I.signs.graph I.outputCircuit.eval I.system k) :
    ∃ α, (compileActualBlockGraph I).IsAlpha α ∧
      k = 2 * α + (if I.outputCircuit.eval (zeroTranscript I.queries) =
        I.outputCircuit.eval (run I.system) then 0 else 1) := by
  obtain ⟨α, hα, hk⟩ := rank_eq_twice_block_conflict_number hres hr
  refine ⟨α, ?_, hk⟩
  exact (blockGraph_alpha_iff I.signs I.outputCircuit.eval I.system
    (compileActualBlockGraph I).valid (compileActualBlockGraph_valid_iff I) α).mpr hα

private theorem size_xor_formula {α : Type} (p q : UnboundedFormula α) :
    (UnboundedFormula.xor p q).size = 5 + 2 * p.size + 2 * q.size := by
  simp only [UnboundedFormula.xor, UnboundedFormula.size_either, UnboundedFormula.size_both,
    UnboundedFormula.size_neg]; omega

private theorem globalBlockValidFormula_size {q tot : Nat} (G : CertificateVerifier.Signs q)
    (h gu gv : Fin tot) (hq : 2 * q ≤ tot) :
    (globalBlockValidFormula G h gu gv hq).size ≤ 27 + 13 * q + 18 * q * q := by
  unfold globalBlockValidFormula; dsimp only
  have hlt := formulaWordLt_size (α := Fin tot) (n := q)
    (fun i => .input ⟨i.val, by omega⟩) (fun i => .input ⟨q + i.val, by omega⟩) 1
    (fun _ => le_rfl) (fun _ => le_rfl)
  have hc := compatFormula_size (α := Fin tot) G
    (fun i => .input ⟨i.val, by omega⟩) (fun i => .input ⟨q + i.val, by omega⟩)
    (fun _ => rfl) (fun _ => rfl)
  simp only [UnboundedFormula.size_both, size_xor_formula, UnboundedFormula.size_agree,
    UnboundedFormula.size_input]
  nlinarith

theorem compileGlobalBlockGraph_size (I : GlobalRankEncoding.Instance) :
    (compileGlobalBlockGraph I).addrBits = 2 * I.queries ∧
    (compileGlobalBlockGraph I).valid.gateCount = 3 * I.outputCircuit.gateCount + 2 ∧
    (compileGlobalBlockGraph I).valid.formulaNodes ≤
      3 * I.outputCircuit.formulaNodes + 28 + 13 * I.queries + 18 * I.queries * I.queries ∧
    (compileGlobalBlockGraph I).edge.gateCount = 1 ∧
    (compileGlobalBlockGraph I).edge.formulaNodes ≤
      25 + 68 * I.queries + 90 * I.queries * I.queries := by
  refine ⟨rfl, ?_, ?_, (blockEdgeCircuit_size I.signs).1, (blockEdgeCircuit_size I.signs).2⟩
  · change 0 + 1 + I.outputCircuit.gateCount + I.outputCircuit.gateCount + I.outputCircuit.gateCount + 1 = _; omega
  · unfold compileGlobalBlockGraph; dsimp only
    change (CircuitBody.push _ _).formulaNodes ≤ _
    rw [CircuitBody.push_formulaNodes, CircuitBody.embed_formulaNodes, CircuitBody.embed_formulaNodes,
        CircuitBody.embed_formulaNodes, CircuitBody.push_formulaNodes]
    have h0 : (CircuitBody.empty (2 * I.queries)).formulaNodes = 0 := rfl
    rw [h0, UnboundedFormula.size_literal]
    refine Nat.le_trans (Nat.add_le_add_left (globalBlockValidFormula_size I.signs _ _ _ _) _) ?_
    omega

theorem compileActualBlockGraph_size (I : ActualRankEncoding.Instance) :
    (compileActualBlockGraph I).addrBits = 2 * I.queries ∧
    (compileActualBlockGraph I).valid.gateCount =
      3 * I.outputCircuit.gateCount +
        2 * ((List.finRange I.queries).map fun i => (I.localCircuit i).gateCount).sum + 2 ∧
    (compileActualBlockGraph I).valid.formulaNodes ≤
      3 * I.outputCircuit.formulaNodes +
        2 * ((List.finRange I.queries).map fun i => (I.localCircuit i).formulaNodes).sum +
        30 + 28 * I.queries + 18 * I.queries * I.queries ∧
    (compileActualBlockGraph I).edge.gateCount = 1 ∧
    (compileActualBlockGraph I).edge.formulaNodes ≤
      25 + 68 * I.queries + 90 * I.queries * I.queries := by
  refine ⟨rfl, ?_, ?_, (blockEdgeCircuit_size I.signs).1, (blockEdgeCircuit_size I.signs).2⟩
  · unfold compileActualBlockGraph; dsimp only
    change _ + 1 = _
    rw [CircuitBody.embedFamily_gateCount, CircuitBody.embedFamily_gateCount]
    simp [CircuitBody.embed, CircuitBody.push, CircuitBody.empty]; omega
  · unfold compileActualBlockGraph; dsimp only
    change (CircuitBody.push _ _).formulaNodes ≤ _
    rw [CircuitBody.push_formulaNodes, CircuitBody.embedFamily_formulaNodes, CircuitBody.embedFamily_formulaNodes,
        CircuitBody.embed_formulaNodes, CircuitBody.embed_formulaNodes, CircuitBody.embed_formulaNodes,
        CircuitBody.push_formulaNodes]
    have h0 : (CircuitBody.empty (2 * I.queries)).formulaNodes = 0 := rfl
    rw [h0]
    simp only [UnboundedFormula.size_both, UnboundedFormula.size_literal]
    refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add
      (globalBlockValidFormula_size I.signs _ _ _ _)
      (UnboundedFormula.size_all_le _ 9 (fun _ => by simp [formulaImplies]))) 1) _) ?_
    omega

end NPOracle.ReverseGame
