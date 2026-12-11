import Theoretical.Hierarchy.Toda.TodaHierarchy

namespace NPOracle.TodaExistential.Timed

open Turing Polynomial BoundedTM2
attribute [local instance] Verifier.stackEnum Verifier.labelEnum Verifier.regEnum Verifier.symbolEnum
  Verifier.labelEq Verifier.regEq Verifier.symbolEq

theorem map_address {A B : Type} [BEq A] [LawfulBEq A] [BEq B] [LawfulBEq B]
    (f : A → B) (hf : Function.Injective f) (x : A) (xs : List A) :
    (xs.map f).idxOf (f x) = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons]
    by_cases h : a = x
    · subst a; simp
    · rw [List.idxOf_cons_ne _ (hf.ne h), List.idxOf_cons_ne _ h, ih]

namespace Verifier

variable (V : Verifier)

private abbrev Bit (n : Nat) := ConfigurationBit V.tm.Γ V.tm.Λ V.tm.σ n

private def slot {n : Nat} (k : V.tm.K) (j : Fin n) (z : Option (V.tm.Γ k)) : V.Bit n :=
  .inr (.inr ⟨k, j, z⟩)

private def positions (n : Nat) (k : V.tm.K) : List (V.Bit n) :=
  (List.finRange n).flatMap (fun j => Enumeration.entries.map (V.slot k j))

private theorem positions_length (n : Nat) (k : V.tm.K) :
    (V.positions n k).length = n * (Enumeration.entries (A := Option (V.tm.Γ k))).length := by
  simp [positions, List.length_flatMap]

private theorem positions_exclude (n : Nat) (j : Fin n) (k s : V.tm.K) (z : Option (V.tm.Γ k))
    (h : s ≠ k) : V.slot k j z ∉ V.positions n s := by
  intro hit
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hit
  obtain ⟨u, _, hu⟩ := List.mem_map.mp hi
  exact h (congrArg Sigma.fst (Sum.inr.inj (Sum.inr.inj hu)))

private theorem address_cell (k : V.tm.K) (z : Option (V.tm.Γ k)) {n : Nat}
    (j : Fin n) (js : List (Fin n)) (hj : j ∈ js) :
    (js.flatMap fun t => Enumeration.entries.map (V.slot k t)).idxOf (V.slot k j z) =
      Enumeration.entries.idxOf z + js.idxOf j * (Enumeration.entries (A := Option (V.tm.Γ k))).length := by
  induction js with
  | nil => cases hj
  | cons t js ih =>
    rw [List.flatMap_cons]
    by_cases h : t = j
    · subst t
      have inj : Function.Injective (V.slot k j) := by
        intro v w he
        have hp := Sum.inr.inj (Sum.inr.inj he)
        exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj hp).2)
      have first : V.slot k j z ∈ Enumeration.entries.map (V.slot k j) :=
        List.mem_map.mpr ⟨z, Enumeration.complete z, rfl⟩
      rw [List.idxOf_append_of_mem first, map_address _ inj]
      simp
    · have miss : V.slot k j z ∉ Enumeration.entries.map (V.slot k t) := by
        intro hit
        obtain ⟨v,_,he⟩ := List.mem_map.mp hit
        exact h (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj he))).2))
      rw [List.idxOf_append_of_notMem miss, List.length_map, List.idxOf_cons_ne _ h,
        ih ((List.mem_cons.mp hj).resolve_left (Ne.symm h)), Nat.succ_mul]
      omega

private theorem address_stack (k : V.tm.K) (z : Option (V.tm.Γ k)) (ks : List V.tm.K)
    (hk : k ∈ ks) : ∃ a b c : Nat, ∀ (n : Nat) (i : Fin n),
      (ks.flatMap (V.positions n)).idxOf (V.slot k i z) = a + n*b + i.val*c := by
  induction ks with
  | nil => cases hk
  | cons s ks ih =>
    by_cases h : s = k
    · subst s
      refine ⟨Enumeration.entries.idxOf z, 0, (Enumeration.entries (A := Option (V.tm.Γ k))).length,
        fun n i => ?_⟩
      have hit : V.slot k i z ∈ V.positions n k :=
        List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_map.mpr ⟨z, Enumeration.complete _, rfl⟩⟩
      rw [List.flatMap_cons, List.idxOf_append_of_mem hit, positions,
        address_cell _ _ _ _ _ (List.mem_finRange _), List.idxOf_finRange, Nat.mul_zero, Nat.add_zero]
    · obtain ⟨a, b, c, hb⟩ := ih ((List.mem_cons.mp hk).resolve_left (Ne.symm h))
      refine ⟨a, (Enumeration.entries (A := Option (V.tm.Γ s))).length + b, c, fun n i => ?_⟩
      rw [List.flatMap_cons, List.idxOf_append_of_notMem (V.positions_exclude n _ k s z h),
        positions_length, hb n i, Nat.mul_add]
      omega

/-- A stack occupies a consecutive block. Repeated entries in a finite
enumeration always name their first occurrence at the given cell. -/
theorem cell_address (k : V.tm.K) (z : Option (V.tm.Γ k)) :
    ∃ a b c : Nat, ∀ (n : Nat) (i : Fin n),
      (bitAddress (Γ := V.tm.Γ) (Λ := V.tm.Λ) (σ := V.tm.σ)
        (.inr (.inr ⟨k, i, z⟩))).val = a + n*b + i.val*c := by
  obtain ⟨a, b, c, h⟩ := V.address_stack k z Enumeration.entries (Enumeration.complete _)
  refine ⟨V.cellBase + a, b, c, fun cap i => ?_⟩
  let front : List (V.Bit cap) :=
    (Enumeration.entries (A := Option V.tm.Λ)).map Sum.inl ++
    (Enumeration.entries (A := V.tm.σ)).map (Sum.inr ∘ Sum.inl)
  have miss : V.slot k i z ∉ front := by simp [front, slot]
  change (front ++ Enumeration.entries.flatMap (V.positions cap)).idxOf (V.slot k i z) = _
  have len : front.length = V.cellBase := by simp [front, cellBase]
  rw [List.idxOf_append_of_notMem miss, len, h]
  omega

theorem readout_address :
    ∃ a b : Nat, ∀ (fixed : List Bool) (n ticks : Nat),
      (bitAddress (V.readout fixed n ticks)).val = a + V.capacity fixed n ticks * b := by
  obtain ⟨a,b,c,h⟩ := V.cell_address V.tm.k₁ (some (V.output.symm true))
  refine ⟨a,b, fun fixed n ticks => ?_⟩
  simp only [readout, h, Nat.zero_mul, Nat.add_zero]

theorem output_port :
    ∃ a b : Nat, ∀ (fixed : List Bool) (n ticks : Nat),
      (V.circuit fixed n ticks).output.val = n +
        (a + V.capacity fixed n ticks * b + (V.cellBase + V.capacity fixed n ticks * V.cellFactor) * ticks) := by
  obtain ⟨a, b, h⟩ := V.readout_address
  refine ⟨a, b, fun fixed n ticks => ?_⟩
  change n + ((bitAddress (V.readout fixed n ticks)).val +
    (enumerateBits V.tm.Γ V.tm.Λ V.tm.σ (V.capacity fixed n ticks)).length * ticks) = _
  rw [h, enumerate_bits_length]
  rfl

end Verifier

theorem Description.output_polynomial (D : Description) :
    ∃ p : Polynomial Nat, ∀ w : List Bool, (D.matrixAt w).output.val = p.eval w.length := by
  obtain ⟨a, b, h⟩ := D.verifier.output_port
  refine ⟨D.blocks.inputSize + (C a + D.space * C b +
    (C D.verifier.cellBase + D.space * C D.verifier.cellFactor) * D.clock), fun w => ?_⟩
  rw [Description.matrixAt, h]
  simp only [eval_add, eval_mul, eval_C, eval_one, eval_X, Description.space, Description.width,
    Description.prefixAt, Blocks.input_eq, Verifier.capacity, fixedInput, List.length_append, ThresholdEncoding.unary_length]

end NPOracle.TodaExistential.Timed
