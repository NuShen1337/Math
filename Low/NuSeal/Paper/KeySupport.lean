module

public import Paper.Reduction

@[expose] public section

namespace Paper

open NuSeal

theorem clipped_legal {m : Nat} (B : Nat) (x : Fin m → ℤ) :
    coeffNormSq (clipColumn B x) ≤ (B : ℤ)^2 := by
  unfold clipColumn
  split
  · assumption
  · simp [coeffNormSq]

private theorem box_preimage {m k B : Nat} (wide : 2*B+1 ≤ 2^k) (x : Fin m → ℤ)
    (legal : coeffNormSq x ≤ (B : ℤ)^2) :
    ∃ a : Fin m → Fin (2^k), ∀ i, boxValue B (a i) = x i := by
  have cells (i : Fin m) : 0 ≤ x i + B ∧ x i + B < (2*B+1 : Nat) := by
    obtain ⟨lo, hi⟩ := abs_le.mp (coordinate_abs_le x B (by positivity) legal i)
    push_cast
    omega
  have small (i : Fin m) : (x i + B).toNat < 2*B+1 := by
    have ⟨_, hi⟩ := cells i
    omega
  refine ⟨fun i => ⟨(x i + B).toNat, (small i).trans_le wide⟩, ?_⟩
  intro i
  simp [boxValue, Nat.mod_eq_of_lt (small i), Int.toNat_of_nonneg (cells i).1]

theorem _root_.Solution.finite_key_support : FiniteKeySupport := by
  classical
  intro n m t q B l k w M _ main hq A U matrixWidth boxWidth
  constructor
  · rintro ⟨a, sel, v, box, _, equations⟩
    exact ⟨fun j => sampleColumn B (sel j) (main (v j)) (box j),
      fun _ => clipped_legal _ _, equations⟩
  · rintro ⟨X, legal, equations⟩
    choose box hbox using (fun j => box_preimage boxWidth (X j) (legal j))
    let zeroWord : Fin (2^w) := ⟨0, Nat.two_pow_pos _⟩
    refine ⟨fun i j => ⟨(A i j).val, (A i j).isLt.trans_le matrixWidth⟩,
      fun _ => zeroWord, fun _ => Classical.ofNonempty, box, ?_, ?_⟩
    · intro i j
      apply Fin.ext
      exact Nat.mod_eq_of_lt (A i j).isLt
    · intro i j
      have same : (fun a => boxValue B (box j a)) = X j := funext (hbox j)
      simpa [sampleColumn, zeroWord, same, clipColumn, legal] using equations i j

theorem zero_padded_batch_support_iff {n m t q B : Nat}
    (A : Fin n → Fin m → Fin q) (u : Fin n → ZMod q) :
    (∃ X : Fin (t + 1) → Fin m → ℤ,
        (∀ j, coeffNormSq (X j) ≤ (B : ℤ)^2) ∧
        ∀ i j, syndrome A (X j) i = Fin.cases (u i) (fun _ => 0) j) ↔
      ∃ x : Fin m → ℤ, coeffNormSq x ≤ (B : ℤ)^2 ∧ ∀ i, syndrome A x i = u i := by
  constructor
  · rintro ⟨X, legal, h⟩
    exact ⟨X 0, legal 0, fun i => h i 0⟩
  · rintro ⟨x, legal, h⟩
    refine ⟨Fin.cases x (fun _ _ => 0), ?_, ?_⟩
    · intro j
      refine Fin.cases legal (fun j => ?_) j
      simp [coeffNormSq]
    · intro i j
      refine Fin.cases (h i) (fun j => ?_) j
      simp [syndrome]

end Paper
