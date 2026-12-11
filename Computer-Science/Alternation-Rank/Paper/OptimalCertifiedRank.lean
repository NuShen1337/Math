import Paper.Alternation
import Theoretical.Semantic.Completion
import Theoretical.Reverse.Metric
import Mathlib.Data.Nat.Find

namespace NPOracle

variable {n : Nat} {F H : System n} {g : Transcript n → Bool}

private def allSigns (n : Nat) : SignedDAG n where
  pos := fun _ _ => True
  neg := fun _ _ => True

private theorem all_signs_respects (F : System n) : Respects (allSigns n) F := by
  intro i p q hp h
  have he : p = q := by
    funext j
    exact Bool.eq_iff_iff.mpr ⟨(hp j).1 trivial, (hp j).2 trivial⟩
  exact he ▸ h

private theorem completion_certificates {G : SignedDAG n} (h : RelativeValid G F) :
    SameCertificates F (Completion G F) :=
  fun x => agreement_preserves_prefixes (completion_agrees h) x n

theorem optimal_certified_rank_exists (F : System n) (g : Transcript n → Bool) :
    ∃ k, IsOptimalCertifiedRank F g k := by
  classical
  let P k := ∃ G, RelativeValid G F ∧ IsRank G g (Completion G F) k
  have hvalid : RelativeValid (allSigns n) F :=
    ((completion_iff _ _).2).mpr ⟨F, all_signs_respects F, fun _ => Iff.rfl⟩
  obtain ⟨l, hl⟩ := rank_exists (allSigns n) g (Completion (allSigns n) F) completion_respects
  have hex : ∃ k, P k := ⟨l, allSigns n, hvalid, hl⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun G k hv hk => Nat.find_min' hex ⟨G, hv, hk⟩⟩

theorem optimal_certified_rank_unique {k l : Nat}
    (hk : IsOptimalCertifiedRank F g k) (hl : IsOptimalCertifiedRank F g l) : k = l := by
  obtain ⟨G, hg, hrG⟩ := hk.1
  obtain ⟨J, hj, hrJ⟩ := hl.1
  exact Nat.le_antisymm (hk.2 J l hj hrJ) (hl.2 G k hg hrG)

private theorem same_certificates_trans {A B C : System n}
    (hAB : SameCertificates A B) (hBC : SameCertificates B C) : SameCertificates A C :=
  fun x => (hAB x).trans (hBC x)

private theorem relative_valid_transport {G : SignedDAG n}
    (he : SameCertificates F H) (hf : RelativeValid G F) :
    RelativeValid G H := by
  apply (completion_iff G H).2.mpr
  exact ⟨Completion G F, completion_respects,
    same_certificates_trans (fun x => (he x).symm) (completion_certificates hf)⟩

private theorem completion_rank_transport {G : SignedDAG n} {k : Nat} (he : SameCertificates F H)
    (hf : RelativeValid G F) (hh : RelativeValid G H) (hr : IsRank G g (Completion G F) k) :
    IsRank G g (Completion G H) k := by
  have hcomp : SameCertificates (Completion G F) (Completion G H) := fun x =>
    (((completion_certificates hf x).symm).trans (he x)).trans (completion_certificates hh x)
  have hred (l : Nat) := equivalent_certificates_rank (k := l) (g := g)
    completion_respects completion_respects hcomp
  exact ⟨(hred k).mp hr.1, fun l hl => hr.2 l ((hred l).mpr hl)⟩

theorem optimal_rank_depends_on_certificates (he : SameCertificates F H) {k : Nat} :
    IsOptimalCertifiedRank F g k ↔ IsOptimalCertifiedRank H g k := by
  have transfer {A B : System n} (h : SameCertificates A B) (hk : IsOptimalCertifiedRank A g k) :
      IsOptimalCertifiedRank B g k := by
    obtain ⟨G, hv, hr⟩ := hk.1
    have hv' := relative_valid_transport h hv
    refine ⟨⟨G, hv', completion_rank_transport h hv hv' hr⟩, fun J l hj hrj => ?_⟩
    have hsym : SameCertificates B A := fun x => (h x).symm
    have hj' := relative_valid_transport hsym hj
    exact hk.2 J l hj' (completion_rank_transport hsym hj hj' hrj)
  exact ⟨transfer he, transfer (fun x => (he x).symm)⟩

theorem run_depends_on_certificates (he : SameCertificates F H) : run F = run H := by
  apply Classical.byContradiction
  intro hne
  have hf := certified_binary_lt (run_spec F) ((he _).mpr (runs_certified (run_spec H))) (Ne.symm hne)
  have hh := certified_binary_lt (run_spec H) ((he _).mp (runs_certified (run_spec F))) hne
  exact Nat.lt_asymm hf hh

theorem optimal_rank_output {k : Nat} (hk : IsOptimalCertifiedRank F g k) :
    g (run F) = Bool.xor (g (zeroTranscript n)) (k % 2 == 1) := by
  obtain ⟨G, hv, hr⟩ := hk.1
  rw [run_depends_on_certificates (completion_certificates hv)]
  exact rank_output completion_respects hr

end NPOracle
