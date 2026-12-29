import Theoretical.Inverse.Phases.GrassAction
import Theoretical.Inverse.Grassmann.GrassBounds

/-! # The table representations on subspaces of dimensions one, two, three and six -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

theorem all_subspaces [Fact p.Prime] (hc : Nat.Coprime p m) (hm : 0 < m)
    (hk : Nat.Coprime m k) (hk' : k ≤ 6*m) : available p m (planeOrder p m k) := by
  obtain ⟨K,hK,hf,ha,hq,w,hw⟩ := short_field hc hm
  have hd := space_size w hw hq hk'
  exact period_representation w hw hk hd (planes_positive hc hm hk')

theorem small_indices (hm : m.Prime) (hl : 5 ≤ m)
    (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 6) : Nat.Coprime m k ∧ k ≤ 6 := by
  have hh : Nat.Coprime m 6 := by
    rw [hm.coprime_iff_not_dvd]
    intro h
    rcases hm.dvd_mul.mp (show m ∣ 2*3 from h) with he|he
    · have := Nat.le_of_dvd (by decide : 0 < 2) he
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) he
      omega
  have hd : k ∣ 6 := by rcases hk with rfl|rfl|rfl|rfl <;> decide
  exact ⟨hh.of_dvd_right hd,Nat.le_of_dvd (by decide) hd⟩

theorem grass_tables [Fact p.Prime] (hm : m.Prime) (hl : 5 ≤ m) (hp : m ≠ p)
    (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 6) :
    available p m (planeOrder p m k) ∧ planeOrder p m k ≤ size p m ^ (36*m) ∧
      ∀ (K : Type) [Field K] [Fintype K], Nat.card K = size p m →
        grass K (6*m) k = planeOrder p m k := by
  have hc := (Nat.coprime_primes (Fact.out (p := p.Prime)) hm).mpr hp.symm
  obtain ⟨ha,hb⟩ := small_indices hm hl hk
  have hh : k ≤ 6*m := by omega
  refine ⟨all_subspaces hc hm.pos ha hh,planes_upper hc hm.pos hb,?_⟩
  intro K hK hf hq
  rw [grass_count K hh,hq]
  rfl

end BoundaryDomains.Phase
