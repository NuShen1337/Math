import Statement

namespace NPOracle

variable {n m : Nat}
variable {G : SignedDAG n} {F H : System n}

theorem localLE_refl (i : Fin n) (p : History i) : LocalLE G i p p :=
  fun _ => ⟨fun _ h => h, fun _ h => h⟩

theorem localLE_trans {i : Fin n} {p q r : History i}
    (hpq : LocalLE G i p q) (hqr : LocalLE G i q r) : LocalLE G i p r :=
  fun j => ⟨fun h hp => (hqr j).1 h ((hpq j).1 h hp),
            fun h hr => (hpq j).2 h ((hqr j).2 h hr)⟩

theorem runs_certified {x : Transcript n} (hx : Runs F x) : Certified F x :=
  fun i _ hi => (hx i).mp hi

theorem prefix_congr {x y : Transcript n} {i : Fin n}
    (h : ∀ j : Fin n, j.val < i.val → x j = y j) : history x i = history y i :=
  funext fun j => h _ j.isLt

theorem runs_unique {x y : Transcript n} (hx : Runs F x) (hy : Runs F y) : x = y := by
  suffices h : ∀ k (i : Fin n), i.val = k → x i = y i from funext fun i => h i.val i rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i hi
    have hp : history x i = history y i :=
      prefix_congr fun j hj => ih j.val (by omega) j rfl
    have he : (x i = true) ↔ (y i = true) := by rw [hx i, hy i, hp]
    exact Bool.eq_iff_iff.mpr he

theorem run_spec (F : System n) : Runs F (run F) := by
  classical
  intro i
  rw [run.eq_1 F i]
  change decide (F i (history (run F) i)) = true ↔ F i (history (run F) i)
  simp

theorem enable_respects (x : Transcript n) : Respects G (Enable G x) :=
  fun _ _ _ hpq hx => ⟨hx.1, localLE_trans hx.2 hpq⟩

theorem enable_runs (x : Transcript n) : Runs (Enable G x) x :=
  fun _ => ⟨fun h => ⟨h, localLE_refl _ _⟩, And.left⟩

theorem enable_le_iff {x : Transcript n} (hF : Respects G F) :
    Below (Enable G x) F ↔ Certified F x := by
  constructor
  · intro h i _ hi
    exact h i _ ⟨hi, localLE_refl _ _⟩
  · intro h i p hp
    exact hF i _ p hp.2 (h i i.isLt hp.1)

theorem chain_iff {v : Fin m → Transcript n} (G : SignedDAG n) (H : System n)
    (hH : Respects G H) :
    (∃ F : Fin m → System n,
      SystemChain F ∧ ∀ a, Respects G (F a) ∧ Below (F a) H ∧ Runs (F a) (v a)) ↔
    TranscriptChain G v ∧ ∀ a, Certified H (v a) := by
  constructor
  · rintro ⟨F, hchain, hf⟩
    refine ⟨?_, fun a i hi hv => (hf a).2.1 i _ (runs_certified (hf a).2.2 i hi hv)⟩
    intro a b hab i hi hp
    apply ((hf b).2.2 i).mpr
    exact (hf b).1 i _ _ hp (hchain a b (Nat.le_of_lt hab) i _ (((hf a).2.2 i).mp hi))
  · rintro ⟨hchain, hcert⟩
    let F : Fin m → System n := fun b i p => ∃ a, a ≤ b ∧ Enable G (v a) i p
    refine ⟨F, ?_, ?_⟩
    · rintro a b hab i p ⟨c, hca, hc⟩
      exact ⟨c, Nat.le_trans hca hab, hc⟩
    · intro b
      refine ⟨?_, ?_, ?_⟩
      · rintro i p q hpq ⟨a, hab, ha⟩
        exact ⟨a, hab, enable_respects (v a) i p q hpq ha⟩
      · rintro i p ⟨a, _, ha⟩
        exact (enable_le_iff hH).mpr (hcert a) i p ha
      · intro i
        constructor
        · intro hi
          exact ⟨b, Nat.le_refl _, (enable_runs (G := G) (v b) i).mp hi⟩
        · rintro ⟨a, hab, ha⟩
          by_cases he : a = b
          · simpa [he] using ha.1
          · exact hchain a b (by omega) i ha.1 ha.2

end NPOracle
