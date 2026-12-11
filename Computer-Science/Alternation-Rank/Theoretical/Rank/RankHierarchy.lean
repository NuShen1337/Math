import Theoretical.Rank.RankUniversal
import Theoretical.Rank.RankDominates
import Theoretical.Rank.RankBranchCompile

namespace NPOracle.NondeterministicTime

open TodaExistential.Timed

namespace Diagonal

theorem eventual_machine {L : List Bool → Prop} (h : InNP L) :
    ∃ (M : Machine) (N : Nat), ∀ x : List Bool, N ≤ x.length →
      (L x ↔ M.acceptsWithin x (2^x.length)) := by
  obtain ⟨M,p,hM⟩ := Branch.polynomial_branch h
  obtain ⟨N,hN⟩ := dominates p
  exact ⟨M,N,fun x hx => hM x _ (hN _ hx)⟩

theorem opposite_not_np : ¬ InNP Opposite := by
  intro h
  obtain ⟨M,N,branch⟩ := eventual_machine h
  obtain ⟨x,hN,sim⟩ := universal M N
  have clash : ¬ Universal x ↔ Universal x := (branch x hN).trans sim.symm
  have no : ¬ Universal x := fun hx => clash.mpr hx hx
  exact no (clash.mp no)

theorem universal_global : PolyReduces Universal GlobalRankEncoding.Language :=
  uniform.trans ⟨GridTiling.reduceTilingGlobal, GridTiling.TilingCompilationCleanTM.polynomial_reduction.1,
    fun word => (GridTiling.TilingCompilationCleanTM.polynomial_reduction.2 word).symm⟩

theorem np_subset_nexp {L : List Bool → Prop} (h : InNP L) : NEXP₂ L := by
  obtain ⟨M,p,hM⟩ := Branch.polynomial_branch h
  exact ⟨p,M,fun x => hM x _ Nat.lt_two_pow_self.le⟩

/-- If the global threshold problem were in NP, then so would the
universal tiling language. Its complement would be in NEXP₂, and the
self-input argument excludes any NP verifier for that complement. -/
theorem np_strict :
    (∀ L, InNP L → NEXP₂ L) ∧ ∃ L, NEXP₂ L ∧ ¬ InNP L := by
  refine ⟨fun _ => np_subset_nexp,?_⟩
  by_cases h : InNP GlobalRankEncoding.Language
  · exact ⟨Opposite,conp_in_nexp (Certificates.np_preimage universal_global h),opposite_not_np⟩
  · exact ⟨GlobalRankEncoding.Language,global_rank_complete.1,h⟩

end Diagonal

theorem NEXP₂Hard.no_np {L : List Bool → Prop} (h : NEXP₂Hard L) : ¬ InNP L := by
  obtain ⟨K,hK,nonmem⟩ := Diagonal.np_strict.2
  exact fun member => nonmem (Certificates.np_preimage (h K hK) member)

theorem NEXP₂Hard.no_short {L : List Bool → Prop} (h : NEXP₂Hard L) :
    ¬ HasPolynomialWitnesses L :=
  fun w => h.no_np (Certificates.to_np w)

theorem rank_no_short :
    ¬ HasPolynomialWitnesses GlobalRankEncoding.Language ∧
    ¬ HasPolynomialWitnesses ActualRankEncoding.Language ∧
    ¬ HasPolynomialWitnesses CircuitSATGeneratorTM.RankLanguage :=
  ⟨global_rank_complete.2.no_short,actual_rank_complete.2.no_short,
    circuit_sat_rank_complete.2.no_short⟩

end NPOracle.NondeterministicTime
