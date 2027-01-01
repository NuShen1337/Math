import Paper.FiniteBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! ## Executable finite neighborhoods for the graph certificate -/

namespace TreeRank.Script

variable {X I : Type}

theorem peers_spec (v w : Event X I) : v ∈ peers w ↔ label v = label w := by
  rcases v with ⟨x,b⟩ | (⟨i,t,u⟩ | b) <;> rcases w with ⟨y,c⟩ | (⟨j,d⟩ | c) <;>
    simp [peers, label, var, row, last]
  all_goals first | (cases b <;> simp) | (cases t <;> cases u <;> simp)

theorem incompatible_spec (S : Script X I) (v w : Event X I) :
    v ∈ S.incompatible w ↔ S.Conflict v w := by
  constructor
  · intro h
    rcases w with ⟨y,c⟩ | (⟨j,d⟩ | c)
    · simp [incompatible] at h
    · simp only [incompatible, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact .first j d
      · exact .second j d
      · exact .result j d
    · simp only [incompatible, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact .accept c
      · simpa only [Bool.not_not, last] using
          (show S.Conflict (var (S.branch (!c)) true) (last (!(!c))) from .reject (!c))
  · intro h
    cases h <;> simp [incompatible, row, last]

theorem candidates_spec (S : Script X I) (v w : Event X I) :
    S.board.graph.Adj v w ↔ v ≠ w ∧ (v ∈ S.candidates w ∨ w ∈ S.candidates v) := by
  simp only [candidates, List.mem_append, peers_spec, incompatible_spec]
  constructor
  · intro h
    refine ⟨h.ne, ?_⟩
    rcases h with ⟨h,_⟩ | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)
  · rintro ⟨hn,(h|h)|(h|h)⟩
    · exact .inl ⟨h,hn⟩
    · exact .inr (.inl h)
    · exact .inl ⟨h.symm,hn⟩
    · exact .inr (.inr h)

end TreeRank.Script


/-! The edge count includes the repeated incidences in pass and opposite gates.
Counting ordered pairs first lets us use the same argument for the complement. -/

noncomputable section
namespace TreeRank
open Finset
open PackingToRank (Vertex transfer transferAdj)
open scoped Classical

namespace Counts

variable {V : Type} [Fintype V]

theorem marks (p : V → Prop) (s : Finset V) (h : ∀ v, p v ↔ v ∈ s) :
    (∑ v, mark (p v)) = s.card := by
  have ht : univ.filter p = s := Finset.ext (fun v => by simpa using h v)
  simp only [mark, sum_boole, ht, Nat.cast_id]

theorem diff (v : V) : (∑ w : V, mark (v ≠ w)) = Fintype.card V - 1 := by
  rw [marks _ (univ.erase v) (fun w => by simp [ne_comm]),
    card_erase_of_mem (mem_univ _), card_univ]

theorem oriented (G : SimpleGraph V) :
    (∑ v, ∑ w, mark (G.Adj v w)) = 2 * Nat.card G.edgeSet := by
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
    ← G.sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun v _ => ?_
  rw [← G.card_neighborFinset_eq_degree]
  exact marks _ _ (fun w => by simp)

theorem complement (G : SimpleGraph V) :
    2 * Nat.card Gᶜ.edgeSet + 2 * Nat.card G.edgeSet =
      Fintype.card V * (Fintype.card V - 1) := by
  have h (v w : V) : mark (Gᶜ.Adj v w) + mark (G.Adj v w) = mark (v ≠ w) := by
    by_cases he : G.Adj v w
    · simp [mark, SimpleGraph.compl_adj, he, he.ne]
    · simp [mark, SimpleGraph.compl_adj, he]
  rw [← oriented, ← oriented, ← sum_add_distrib]
  simp_rw [← sum_add_distrib, h, diff]
  simp

theorem transfer_pairs (G : SimpleGraph V) :
    2 * Nat.card (transfer G).edgeSet =
      3 * (Fintype.card V * (Fintype.card V - 1)) + 2 * Fintype.card V +
        2 * Nat.card G.edgeSet := by
  rw [← oriented, ← oriented]
  unfold Vertex
  simp only [Fintype.sum_option, Fintype.sum_sum_type, transfer, transferAdj]
  have hf : mark False = 0 := by simp [mark]
  have ht : mark True = 1 := by simp [mark]
  simp only [hf, ht, diff, sum_add_distrib, sum_const, nsmul_eq_mul,
    card_univ, mul_zero, mul_one, Nat.cast_id]
  ring

theorem graph_size (G : SimpleGraph V) (hv : Fintype.card V = 3244)
    (he : Nat.card G.edgeSet = 9584) : Nat.card (transfer G)ᶜ.edgeSet = 5257050 := by
  have h := complement (transfer G)
  have hn : Fintype.card (Vertex V) = 6489 := by
    rw [Fintype.card_option, Fintype.card_sum, hv]
  rw [transfer_pairs, he, hv, hn] at h
  omega

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
open Script

theorem same_block (w : Event X I) :
    (∑ v, mark (within v w)) = (peers w).toFinset.card - 1 := by
  rw [marks _ ((peers w).toFinset.erase w) ?_, card_erase_of_mem]
  · simp [peers_spec]
  · intro v
    simp [within, peers_spec, and_comm]

theorem internal :
    (∑ w : Event X I, ∑ v, mark (within v w)) =
      Fintype.card X * 2 + Fintype.card I * 12 + 2 := by
  simp_rw [same_block]
  have hp (w : Event X I) : (peers w).Nodup := by
    rcases w with (⟨x,b⟩ | (⟨i,t⟩ | b)) <;> simp [peers, var, row, last]
  simp_rw [fun w => List.toFinset_card_of_nodup (hp w)]
  simp [Event, Fintype.sum_sum_type, peers]
  ring

variable (S : Script X I)

omit [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I] in
theorem contributions (v w : Event X I) :
    mark (S.board.graph.Adj v w) =
    mark (within v w) + mark (S.Conflict v w) + mark (S.Conflict w v) := by
  change mark (within v w ∨ S.Conflict v w ∨ S.Conflict w v) = _
  have split {a b : Event X I} (h : S.Conflict a b) :
      label a ≠ label b ∧ ¬ S.Conflict b a := by
    cases h <;> constructor <;> intro h <;> cases h
  by_cases he : S.Conflict v w
  · have hi := split he
    simp [mark, within, he, hi.1, hi.2]
  by_cases hf : S.Conflict w v
  · have hi := split hf
    simp [mark, within, he, hf, Ne.symm hi.1]
  simp [mark, he, hf]

theorem incidences :
    (∑ w, ∑ v, mark (S.Conflict v w)) = (∑ i, rows S i) + 4 := by
  have hin (w : Event X I) :
      (∑ v, mark (S.Conflict v w)) = (S.incompatible w).toFinset.card :=
    marks _ _ (fun v => by simp only [List.mem_toFinset, incompatible_spec])
  have hl (b : Bool) : (S.incompatible (last b)).toFinset.card = 2 := by
    rw [List.toFinset_card_of_nodup]
    · simp [incompatible, last]
    · simp [incompatible, last, var]
  have hv (x : X) (b : Bool) : (S.incompatible (var x b)).toFinset.card = 0 := rfl
  simp_rw [hin]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  change (∑ x : X, ∑ b : Bool, (S.incompatible (var x b)).toFinset.card) +
    ((∑ i, rows S i) + (∑ b : Bool, (S.incompatible (last b)).toFinset.card)) = _
  simp [hv, hl]

theorem tally :
    2 * Nat.card S.board.graph.edgeSet =
      Fintype.card X * 2 + Fintype.card I * 12 + 2 +
      2 * ((∑ i, rows S i) + 4) := by
  rw [← oriented]
  simp only [contributions, sum_add_distrib]
  have h₁ : (∑ v, ∑ w, mark (within (X := X) (I := I) v w)) =
      Fintype.card X * 2 + Fintype.card I * 12 + 2 := by
    rw [sum_comm, internal]
  have h₂ : (∑ v, ∑ w, mark (S.Conflict v w)) = (∑ i, rows S i) + 4 := by
    rw [sum_comm, incidences]
  rw [h₁, h₂, incidences]
  omega

end Counts
end TreeRank
end

noncomputable section
namespace TreeRank
open Finset Script Counts
open PackingToRank (Vertex)

namespace Counts

variable {X I : Type} [DecidableEq X] [DecidableEq I]
variable (S : Script X I) (i : I)

/-- Three different sign names give three incidences per row. -/
theorem three (h : (S.gate i).x ≠ (S.gate i).y)
    (h' : (S.gate i).x ≠ (S.gate i).z) (h'' : (S.gate i).y ≠ (S.gate i).z) :
    rows S i = 12 := by
  have hn (t : Bool × Bool) : (S.incompatible (row i t)).Nodup := by
    simp [incompatible, row, var, h, h', h'']
  unfold rows
  simp_rw [fun t => List.toFinset_card_of_nodup (hn t)]
  simp [incompatible, row]

theorem pass (hr : (S.gate i).rule = .pass)
    (h : (S.gate i).x ≠ (S.gate i).y) (he : (S.gate i).z = (S.gate i).x) :
    rows S i = 8 := by
  have hn (t : Bool × Bool) :
      (S.incompatible (row i t)).toFinset.card = 2 := by
    simp [incompatible, row, var, he, hr, Rule.truth, card_insert_of_notMem, Ne.symm h, h]
  unfold rows
  simp_rw [hn]
  simp

theorem opposite (hr : (S.gate i).rule = .opp)
    (h : (S.gate i).x ≠ (S.gate i).z) (he : (S.gate i).y = (S.gate i).x) :
    rows S i = 10 := by
  simp [rows, Fintype.sum_prod_type, incompatible, row, var, he,
    hr, Rule.truth, card_insert_of_notMem, h]

end Counts

namespace Binary

theorem initial_incidences (i : Law) :
    rows script (.inl (.inl i)) = lawIncidences i := by
  cases i with
  | intersection => change _ = 12; apply three <;> intro h <;> cases h
  | preserve b k => change _ = 8; apply pass <;> first | rfl | intro h; cases h
  | commute k x =>
    change _ = 8
    cases k <;> apply pass <;> first | rfl | intro h; cases h
  | opposite => change _ = 10; apply opposite <;> first | rfl | intro h; cases h
  | control l => change _ = 12; apply three <;> intro h <;> cases h
  | compare b k =>
    change _ = 12
    cases k <;> apply three <;> intro h <;> cases h

theorem split_incidences (x : Name × Bool) :
    rows script (.inl (.inr x)) = 12 := by
  rcases x with ⟨x,_|_⟩ <;> apply three <;> intro h <;> cases h

theorem six_incidences (x : (Name ⊕ Rel) × Fin 6) :
    rows script (.inr x) = 12 := by
  obtain ⟨i,k⟩ := x
  fin_cases k <;> apply three <;> intro h <;> cases h

theorem gate_incidences :
    (∑ i, rows script i) = 5942 := by
  have ho : (∑ i : Law, lawIncidences i) = 350 := by decide
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [initial_incidences, split_incidences, six_incidences, ho, sum_const,
    card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_bool, name_count, rel_count, Nat.cast_id]
  decide

/-- Edges of the graph of events, counting each repeated incidence only once. -/
theorem conflict_edges : Nat.card board.graph.edgeSet = 9584 := by
  have h := tally script
  rw [signal_count, gate_count, gate_incidences] at h
  unfold board
  omega

/-- Edges in the Haemers convention, including the private vertices and the extra vertex. -/
theorem graph_edges : Nat.card graph.edgeSet = 5257050 :=
  graph_size board.graph vertex_count conflict_edges

end Binary
end TreeRank
end
