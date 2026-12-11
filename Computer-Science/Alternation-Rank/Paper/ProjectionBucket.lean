import Paper.ProjectionBucketModel

namespace NPOracle.ProjectionBucket

variable {n k m : Nat} {W : Type}

theorem card_power (S : Finset (Transcript n)) (k : Nat) :
    (power S k).card = S.card ^ k := by
  rw [power, Finset.card_map]
  exact Fintype.card_piFinset_const S k

theorem zeroBucket_nonempty_iff (R : Transcript n → W → Prop)
    (hash : Transcript (k * n) → Transcript m) :
    ((power (projected R) k).filter fun x => hash x = fun _ => false).Nonempty ↔
      ∃ (rows : Fin k → Transcript n) (w : Fin k → W),
        (∀ i, R (rows i) (w i)) ∧ hash ((blocks k n).symm rows) = fun _ => false := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hmem, hz⟩ := Finset.mem_filter.mp hx
    obtain ⟨rows, hr, rfl⟩ := Finset.mem_map.mp hmem
    have hw : ∀ i, ∃ w, R (rows i) w := by
      intro i
      exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hr i)).2
    exact ⟨rows, fun i => Classical.choose (hw i), fun i => Classical.choose_spec (hw i), hz⟩
  · rintro ⟨rows, w, hw, hz⟩
    refine ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨rows, ?_, rfl⟩, hz⟩⟩
    exact Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, w i, hw i⟩

end NPOracle.ProjectionBucket
