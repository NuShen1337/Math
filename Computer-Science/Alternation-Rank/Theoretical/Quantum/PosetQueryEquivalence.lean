import Theoretical.Quantum.PosetQueryEquivalenceModel
import Theoretical.Machines.Core.QueryEquivalence

namespace NPOracle.QuantumQuery

variable {P : Type} [PartialOrder P] [OrderBot P] [Fintype P]

omit [Fintype P] in
private theorem alternating_prefix_zero (g : P → Bool) (x : P) :
    HasAlternatingPrefix g x 0 :=
  ⟨fun _ => ⊥, rfl, fun _ _ h => (by omega : False).elim, Fin.elim0, bot_le⟩

private theorem alternating_prefix_bound {g : P → Bool} {x : P} {k : Nat}
    (h : HasAlternatingPrefix g x k) : k ≤ Fintype.card P := by
  obtain ⟨v, _, hm, _, _⟩ := h
  have hc := Fintype.card_le_of_injective v hm.injective
  rw [Fintype.card_fin] at hc
  omega

theorem poset_rank_spec (g : P → Bool) (x : P) :
    HasAlternatingPrefix g x (posetAlternationRank g x) ∧
      ∀ k, HasAlternatingPrefix g x k → k ≤ posetAlternationRank g x := by
  classical
  unfold posetAlternationRank
  refine ⟨Nat.findGreatest_spec (Nat.zero_le _) (alternating_prefix_zero g x), ?_⟩
  intro k hk
  exact le_of_not_gt (fun h => Nat.findGreatest_is_greatest h (alternating_prefix_bound hk) hk)

private theorem poset_degree_spec (g : P → Bool) :
    (∃ x, HasAlternatingPrefix g x (posetAlternationDegree g)) ∧
      ∀ x k, HasAlternatingPrefix g x k → k ≤ posetAlternationDegree g := by
  classical
  unfold posetAlternationDegree
  have hz : ∃ x, HasAlternatingPrefix g x 0 := ⟨⊥, alternating_prefix_zero g ⊥⟩
  refine ⟨Nat.findGreatest_spec (P := fun k => ∃ x, HasAlternatingPrefix g x k)
    (Nat.zero_le _) hz, ?_⟩
  intro x k hk
  exact le_of_not_gt
    (fun h => Nat.findGreatest_is_greatest h (alternating_prefix_bound hk) ⟨x, hk⟩)

theorem poset_rank_mono (g : P → Bool) : Monotone (posetAlternationRank g) := by
  intro x y hxy
  obtain ⟨v, h0, hm, ha, he⟩ := (poset_rank_spec g x).1
  exact (poset_rank_spec g y).2 _ ⟨v, h0, hm, ha, he.trans hxy⟩

theorem poset_rank_le_degree (g : P → Bool) (x : P) :
    posetAlternationRank g x ≤ posetAlternationDegree g :=
  (poset_degree_spec g).2 x _ (poset_rank_spec g x).1

omit [PartialOrder P] [OrderBot P] [Fintype P] in
private theorem parity_of_alternating {g : P → Bool} {k : Nat} {v : Fin (k + 1) → P}
    (ha : ∀ j : Fin k, g (v j.castSucc) ≠ g (v j.succ)) (j : Fin (k + 1)) :
    g (v j) = Bool.xor (g (v 0)) (j.val % 2 == 1) := by
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hstep := ha j
    rw [ih] at hstep
    have hp : (j.succ.val % 2 == 1) = !(j.castSucc.val % 2 == 1) := by
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    rw [hp]
    generalize g (v 0) = b at hstep ⊢
    generalize (j.castSucc.val % 2 == 1) = c at hstep ⊢
    generalize g (v j.succ) = d at hstep ⊢
    cases b <;> cases c <;> cases d <;> simp_all

omit [Fintype P] in
private theorem alternating_prefix_append {g : P → Bool} {x : P} {k : Nat}
    (v : Fin (k + 1) → P) (h0 : v 0 = ⊥) (hm : StrictMono v)
    (ha : ∀ j : Fin k, g (v j.castSucc) ≠ g (v j.succ))
    (hle : v (Fin.last k) ≤ x) (hne : g (v (Fin.last k)) ≠ g x) :
    HasAlternatingPrefix g x (k + 1) := by
  let w : Fin (k + 2) → P := Fin.lastCases x v
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · change w ((0 : Fin (k + 1)).castSucc) = ⊥
    simpa only [w, Fin.lastCases_castSucc] using h0
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    induction j using Fin.lastCases with
    | last =>
      have hlt : v (Fin.last k) < x := lt_of_le_of_ne hle (fun h => hne (congrArg g h))
      simpa [w] using hlt
    | cast j =>
      change w j.castSucc.castSucc < w j.succ.castSucc
      simpa only [w, Fin.lastCases_castSucc] using hm (Fin.castSucc_lt_succ (i := j))
  · intro j
    induction j using Fin.lastCases with
    | last =>
      simpa [w] using hne
    | cast j =>
      change g (w j.castSucc.castSucc) ≠ g (w j.succ.castSucc)
      simpa only [w, Fin.lastCases_castSucc] using ha j
  · simp [w]

theorem poset_rank_last_output (g : P → Bool) (x : P)
    {v : Fin (posetAlternationRank g x + 1) → P}
    (h0 : v 0 = ⊥) (hm : StrictMono v)
    (ha : ∀ j : Fin (posetAlternationRank g x), g (v j.castSucc) ≠ g (v j.succ))
    (hle : v (Fin.last _) ≤ x) :
    g (v (Fin.last _)) = g x := by
  by_contra hne
  have h := (poset_rank_spec g x).2 _ (alternating_prefix_append v h0 hm ha hle hne)
  omega

theorem poset_rank_parity (g : P → Bool) (x : P) :
    g x = Bool.xor (g ⊥) (posetAlternationRank g x % 2 == 1) := by
  obtain ⟨v, h0, hm, ha, he⟩ := (poset_rank_spec g x).1
  have hp := parity_of_alternating ha (Fin.last _)
  rw [h0, poset_rank_last_output g x h0 hm ha he] at hp
  exact hp

/-- A maximal alternating chain exists even when the finite poset has no top element. -/
theorem poset_maximal_alternating_chain (g : P → Bool) :
    ∃ v : Fin (posetAlternationDegree g + 1) → P, v 0 = ⊥ ∧ StrictMono v ∧
      ∀ j, g (v j) = Bool.xor (g ⊥) (j.val % 2 == 1) := by
  obtain ⟨x, v, h0, hm, ha, _⟩ := (poset_degree_spec g).1
  exact ⟨v, h0, hm, fun j => by rw [parity_of_alternating ha, h0]⟩

/-- UQ1 on any finite poset with a least element, at every fixed bit-query schedule.
Both reductions relabel each batch without changing its width or the circuit state. -/
theorem poset_ordered_quantum_equivalence (g : P → Bool) (width : Nat → Nat) (stages : Nat) (p : ℝ) :
    Achieves (fun (s : P) (q : PosetMonotoneQuestion P) => q.val s) g width stages p ↔
    Achieves (thresholdAnswer (a := posetAlternationDegree g))
      (fun i => i.val % 2 == 1) width stages p := by
  classical
  obtain ⟨states, _, hm, hlabel⟩ := poset_maximal_alternating_chain g
  constructor
  · intro h
    have hcuts (q : PosetMonotoneQuestion P) :
        ∃ cut ≤ posetAlternationDegree g + 1, ∀ i, q.val (states i) = decide (cut ≤ i.val) :=
      monotone_chain_cut (fun i => q.val (states i))
        (fun i j hij => q.property (hm.monotone hij))
    let key (q : PosetMonotoneQuestion P) : Fin (posetAlternationDegree g + 2) :=
      ⟨(hcuts q).choose, Nat.lt_succ_of_le (hcuts q).choose_spec.1⟩
    apply achieves_of_rekey states key (g ⊥) _ _ h
    · exact fun i q => ((hcuts q).choose_spec.2 i).symm
    · intro i
      rw [hlabel i]
      cases g ⊥ <;> cases (i.val % 2 == 1) <;> rfl
  · intro h
    let input (s : P) : Fin (posetAlternationDegree g + 1) :=
      ⟨posetAlternationRank g s, Nat.lt_succ_of_le (poset_rank_le_degree g s)⟩
    let key (cut : Fin (posetAlternationDegree g + 2)) : PosetMonotoneQuestion P :=
      ⟨fun s => decide (cut.val ≤ posetAlternationRank g s),
        fun _ _ hxy hx => decide_eq_true ((of_decide_eq_true hx).trans (poset_rank_mono g hxy))⟩
    exact achieves_of_rekey input key (g ⊥) (fun _ _ => rfl) (poset_rank_parity g) h

end NPOracle.QuantumQuery
