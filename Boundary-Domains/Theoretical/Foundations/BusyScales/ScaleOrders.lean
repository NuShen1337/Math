import Theoretical.Foundations.BusyScales.ScaleRuns
import Theoretical.Foundations.Busy.BinarySize

/-! # Order laws for the two dimension scales -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {u : ℕ → ℕ} {i j k n e : ℕ}

theorem before_padding (u : ℕ → ℕ) (k : ℕ) : k < paddingScale u k := by
  unfold paddingScale
  omega

theorem padding_bounds (h : length e ≤ k) : u e ≤ paddingScale u k := by
  exact le_trans (Finset.le_sup (f:=u) (Finset.mem_range.mpr (length_le.mp h)))
    (Nat.le_add_left _ _)

theorem padding_mono (u : ℕ → ℕ) : Monotone (paddingScale u) := by
  intro i j h
  apply Nat.add_le_add (by omega)
  exact Finset.sup_mono (Finset.range_mono (Nat.pow_le_pow_right (by decide) h))

theorem inverse_upper (h : paddingScale u 0 ≤ n) (hz : k ≤ inverseScale u n) :
    paddingScale u k ≤ n := by
  by_cases he : k = 0
  · exact he ▸ h
  by_contra h'
  have hs : inverseScale u n ≤ k-1 := by
    apply Finset.sup_le
    intro i hi
    split
    · rename_i hq
      have hil : i < k := lt_of_not_ge (fun hki => h' ((padding_mono u hki).trans hq))
      omega
    · exact Nat.zero_le _
  omega

theorem inverse_at (h : paddingScale u k ≤ n) : k ≤ inverseScale u n := by
  have hn : k < n := (before_padding u k).trans_le h
  have hs := Finset.le_sup
    (f:=fun i => if paddingScale u i ≤ n then i else 0) (Finset.mem_range.mpr hn)
  simpa only [h,↓reduceIte,inverseScale] using! hs

theorem inverse_mono (u : ℕ → ℕ) : Monotone (inverseScale u) := by
  intro i j h
  apply Finset.sup_le
  intro k _
  split
  · rename_i e
    exact inverse_at (e.trans h)
  · exact Nat.zero_le _

theorem inverse_next (u : ℕ → ℕ) (n : ℕ) :
    n < paddingScale u (inverseScale u n + 1) := by
  exact lt_of_not_ge (fun h => Nat.not_succ_le_self _ (inverse_at h))

theorem inverse_growth (hu : Run Zero u) : GrowthScale (inverseScale u) := by
  exact ⟨inverse_run hu,inverse_mono u,fun k => ⟨paddingScale u k,inverse_at le_rfl⟩⟩

theorem padding_growth (hu : Run Zero u) : GrowthScale (paddingScale u) := by
  exact ⟨padding_run hu,padding_mono u,fun k => ⟨k,(before_padding u k).le⟩⟩

end BoundaryDomains.Effective
