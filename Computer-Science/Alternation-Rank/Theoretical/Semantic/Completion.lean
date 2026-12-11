import Paper.Transcript

namespace NPOracle

variable {n : Nat} {G : SignedDAG n} {F H : System n}

theorem completion_respects : Respects G (Completion G F) := by
  rintro i p q hpq ⟨x, hc, hf, hp⟩
  exact ⟨x, hc, hf, localLE_trans hp hpq⟩

theorem completion_agrees (h : RelativeValid G F) : AgreesOnCertified F (Completion G F) := by
  intro i x hx
  constructor
  · intro hf
    exact ⟨x, hx, hf, localLE_refl _ _⟩
  · rintro ⟨y, hy, hf, hp⟩
    exact h i y x hy hx hp hf

theorem completion_minimal (hH : Respects G H) (h : AgreesOnCertified F H) :
    Below (Completion G F) H := by
  rintro i p ⟨x, hx, hf, hp⟩
  exact hH i _ p hp ((h i x hx).mp hf)

theorem agreement_preserves_prefixes (h : AgreesOnCertified F H) (x : Transcript n) (k : Nat) :
    CertifiedBefore F x k ↔ CertifiedBefore H x k := by
  induction k with
  | zero => constructor <;> intro _ _ hi <;> omega
  | succ k ih =>
    have restrict {S : System n} (hs : CertifiedBefore S x (k + 1)) :
        CertifiedBefore S x k := fun i hi => hs i (by omega)
    constructor
    · intro hF i hi hx
      by_cases hk : i.val < k
      · exact (ih.mp (restrict hF)) i hk hx
      · have he : i.val = k := by omega
        exact (h i x (by simpa [he] using restrict hF)).mp (hF i hi hx)
    · intro hH i hi hx
      have hF := ih.mpr (restrict hH)
      by_cases hk : i.val < k
      · exact hF i hk hx
      · have he : i.val = k := by omega
        exact (h i x (by simpa [he] using hF)).mpr (hH i hi hx)

private theorem extend_yes {x : Transcript n} {i : Fin n}
    (hx : CertifiedBefore F x i.val) (hi : F i (history x i)) :
    ∃ y, Certified F y ∧ history y i = history x i ∧ y i = true := by
  let y : Transcript n := fun j => if j.val < i.val then x j else decide (j = i)
  have hprev : ∀ j : Fin n, j.val < i.val → y j = x j := by
    intro j hj
    simp [y, hj]
  have hy : y i = true := by simp [y]
  have hp : history y i = history x i := prefix_congr hprev
  refine ⟨y, ?_, hp, hy⟩
  intro j _ hj
  by_cases hjlt : j.val < i.val
  · have hpj : history y j = history x j := prefix_congr fun k hk => hprev k (by omega)
    rw [hpj]
    exact hx j hjlt ((hprev j hjlt).symm.trans hj)
  · simp [y, hjlt] at hj
    subst j
    rwa [hp]

theorem same_certificates_agree (h : SameCertificates F H) : AgreesOnCertified F H := by
  intro i x hx
  constructor
  · intro hi
    obtain ⟨y, hy, hp, hv⟩ := extend_yes hx hi
    simpa [hp] using (h y).mp hy i i.isLt hv
  · intro hi
    have hh : CertifiedBefore H x i.val := by
      let y : Transcript n := fun j => if j.val < i.val then x j else false
      have hprev : ∀ j : Fin n, j.val < i.val → y j = x j := by
        intro j hj
        simp [y, hj]
      have hy : Certified F y := by
        intro j _ hj
        by_cases hjlt : j.val < i.val
        · have hpj : history y j = history x j := prefix_congr fun k hk => hprev k (by omega)
          rw [hpj]
          exact hx j hjlt ((hprev j hjlt).symm.trans hj)
        · simp [y, hjlt] at hj
      intro j hj hv
      have hpj : history y j = history x j := prefix_congr fun k hk => hprev k (by omega)
      rw [← hpj]
      exact (h y).mp hy j j.isLt ((hprev j hj).trans hv)
    obtain ⟨y, hy, hp, hv⟩ := extend_yes hh hi
    simpa [hp] using (h y).mpr hy i i.isLt hv

theorem completion_iff (G : SignedDAG n) (F : System n) :
    (RelativeValid G F ↔ ∃ H, Respects G H ∧ AgreesOnCertified F H) ∧
    (RelativeValid G F ↔ ∃ H, Respects G H ∧ SameCertificates F H) := by
  have forward : RelativeValid G F → ∃ H, Respects G H ∧ AgreesOnCertified F H :=
    fun h => ⟨Completion G F, completion_respects, completion_agrees h⟩
  have backward : (∃ H, Respects G H ∧ AgreesOnCertified F H) → RelativeValid G F := by
    rintro ⟨H, hH, ha⟩ i x y hx hy hp hf
    exact (ha i y hy).mpr (hH i _ _ hp ((ha i x hx).mp hf))
  exact ⟨⟨forward, backward⟩,
    ⟨fun h => ⟨Completion G F, completion_respects,
        fun x => agreement_preserves_prefixes (completion_agrees h) x n⟩,
      fun ⟨H, hH, he⟩ => backward ⟨H, hH, same_certificates_agree he⟩⟩⟩

theorem blocks_iff_not_le {i : Fin n} {p q : History i} :
    BlocksComparison G i p q ↔ ¬ LocalLE G i p q := by
  constructor
  · rintro ⟨j, ⟨h, hp, hq⟩ | ⟨h, hp, hq⟩⟩ hl
    · exact Bool.noConfusion (hq.symm.trans ((hl j).1 h hp))
    · exact Bool.noConfusion (hp.symm.trans ((hl j).2 h hq))
  · intro hn
    apply Classical.byContradiction
    intro ha
    apply hn
    intro j
    constructor
    · intro h hp
      cases hq : q j
      · exact False.elim (ha ⟨j, Or.inl ⟨h, hp, hq⟩⟩)
      · rfl
    · intro h hq
      cases hp : p j
      · exact False.elim (ha ⟨j, Or.inr ⟨h, hp, hq⟩⟩)
      · rfl

theorem certificate_conflicts_iff : RelativeValid G F ↔ HitsCertificateConflicts G F := by
  constructor
  · intro hr i x y hx hy hyes hno
    exact blocks_iff_not_le.mpr fun hle => hno (hr i x y hx hy hle hyes)
  · intro hr i x y hx hy hle hyes
    apply Classical.byContradiction
    intro hno
    exact (blocks_iff_not_le.mp (hr i x y hx hy hyes hno)) hle

end NPOracle
