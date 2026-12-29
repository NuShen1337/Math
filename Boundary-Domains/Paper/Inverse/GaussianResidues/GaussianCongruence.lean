import Theoretical.Inverse.GaussianResidues.GaussianCoefficient
import Theoretical.Inverse.GaussianResidues.GaussianExpansion

/-! # Nonvanishing for every multiple of the multiplicative order -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology
open scoped Classical ComplexOrder

open Polynomial RootTable

variable {q n k s l p m : ℕ} {K : Type} [Field K] [Fintype K]

theorem gaussian_nonvanishing [Fact l.Prime] (K : Type) [Field K] [Fintype K]
    (hK : Nat.card K = q) (ho : period q l = s) (hs : 0 < s)
    (hn : s ∣ n) (hk : s ∣ k) (hkn : k ≤ n) :
    (¬ l ∣ gaussian q n k) ↔ ¬ l ∣ (n/s).choose (k/s) := by
  have hz : IsPrimitiveRoot (q:ZMod l) s := IsPrimitiveRoot.iff_orderOf.mpr ho
  have hq : (q:ZMod l) ≠ 0 := hz.ne_zero hs.ne'
  have he := period_coefficient hz hs (n/s) (k/s)
  rw [Nat.div_mul_cancel hn,Nat.div_mul_cancel hk,gaussian_coefficient K hK hkn] at he
  rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff]
  have h₁ := (neg_ne_zero.mpr (one_ne_zero (α:=ZMod l)))
  have h₂ := pow_ne_zero ((n-k).choose 2) hq
  have ht := not_congr (iff_of_eq (congrArg (fun x : ZMod l => x = 0) he))
  simpa only [mul_eq_zero,pow_ne_zero _ h₁,h₂,false_or] using ht

theorem plane_nonvanishing [Fact p.Prime] [Fact l.Prime]
    (hc : p.Coprime m) (hm : 0 < m) (ho : period (size p m) l = s)
    (hs : 0 < s) (hd : s ∣ 6) (hk : s ∣ k) (hkn : k ≤ 6*m) :
    (¬ l ∣ planeOrder p m k) ↔ ¬ l ∣ ((6*m)/s).choose (k/s) := by
  obtain ⟨K,hK,hf,_,hq,_⟩ := short_field hc hm
  exact gaussian_nonvanishing K hq ho hs (dvd_mul_of_dvd_left hd m) hk hkn

end BoundaryDomains.Phase
