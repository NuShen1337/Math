import Theoretical.Bounds.Density.CompactSO

/-! # Recurrence of distinct powers in a compact orthogonal group -/

noncomputable section
namespace BoundaryDomains.Bounds.Congruence

open Matrix Finset Filter Topology
open scoped Classical Matrix

variable {s p m k : ℕ} {A B : Matrix (Fin s) (Fin s) ℝ}
  {e w x y : Fin s → ℝ} {a b t : ℝ}

theorem recurring_power (hk : 0 < k) (ha : A^k ∈ level p m s) :
    ∃ n : ℕ → ℕ, (∀ j, 0 < n j) ∧ (∀ j, A^(n j) ∈ level p m s) ∧
      Tendsto (fun j => A^(n j)) atTop (𝓝 1) := by
  have h (j : ℕ) : (A^k)^j ∈ closure (level p m s) := subset_closure (level_pow ha j)
  let _ : FirstCountableTopology (Mat s) := inferInstanceAs (FirstCountableTopology (Fin s → Fin s → ℝ))
  obtain ⟨B,hB,φ,hφ,ht⟩ := (compact_level p m s).tendsto_subseq h
  let n := fun j => φ (j+1)-φ j
  have hn (j) : 0 < n j := Nat.sub_pos_of_lt (hφ (Nat.lt_succ_self j))
  refine ⟨fun j => k*n j,fun j => Nat.mul_pos hk (hn j),?_,?_⟩
  · intro j
    rw [pow_mul]
    exact level_pow ha _
  have ht' := ((continuous_id.matrix_transpose (m:=Fin s) (n:=Fin s) (R:=ℝ)).tendsto B).comp ht
  have hlim := (continuous_fst.matrix_mul continuous_snd).tendsto (Bᵀ,B)
  have hh := hlim.comp (ht'.prodMk_nhds (ht.comp (tendsto_add_atTop_nat 1)))
  change Tendsto (fun j => ((A^k)^(φ j))ᵀ*(A^k)^(φ (j+1))) atTop (𝓝 (Bᵀ*B)) at hh
  rw [(closed_rotation hB).1] at hh
  refine hh.congr (fun j => ?_)
  have he : φ (j+1) = φ j+n j := (Nat.add_sub_of_le (hφ.monotone (Nat.le_succ j))).symm
  rw [he,pow_add,← Matrix.mul_assoc,(level_pow ha _).1.1,one_mul,pow_mul]

end BoundaryDomains.Bounds.Congruence
