import Theoretical.Reverse.ReverseGameR4
import Theoretical.Reverse.ReverseGameR5
import Theoretical.Games.GameComplexityG3Compile
import Theoretical.Machines.BitOracle.BitEmit

namespace NPOracle.ReverseGame

open GameComplexity BitEmit SATQueryCertificate

private theorem encodeInstance_nonempty (I : GlobalRankEncoding.Instance) :
    GlobalRankEncoding.encodeInstance I ≠ [] := by
  intro h
  unfold GlobalRankEncoding.encodeInstance ThresholdEncoding.unary at h
  simp at h

private theorem flip_parity_aux {n k : Nat} {g : Transcript n → Bool}
    {v : Fin (k + 1) → Transcript n}
    (halt : ∀ j : Fin k, g (v j.castSucc) ≠ g (v j.succ)) :
    ∀ j : Fin (k + 1), g (v j) = if j.val % 2 = 0 then g (v 0) else !g (v 0) := by
  rintro ⟨j, hj⟩
  induction j with
  | zero => simp
  | succ j ih =>
    have hprev := ih (by omega)
    have hstep := halt ⟨j, by omega⟩
    dsimp only at hstep hprev ⊢
    cases h0 : g (v 0) <;> cases hc : g (v ⟨j + 1, hj⟩) <;>
      by_cases hp : j % 2 = 0 <;> simp [h0, hp] at hprev <;>
      simp [hc, hprev, hp, Nat.add_mod] at hstep ⊢ <;> omega

private theorem probe_no_last_H0_rank {q a : Nat} (G : SignedDAG q) (g : Transcript q → Bool)
    (hg0 : g (zeroTranscript q) = false) (hg1 : g (fun _ => true) = false)
    (ha : IsRank G g (topSystem q) a) :
    IsRank (probeWitnessGraphNoLast G) (probeOuterOutput g) (probeSystemNoLast G) a := by
  let h := probeWidth q
  let H0 := probeWitnessGraphNoLast G
  let F := probeSystemNoLast G
  have hresp : Respects H0 F := probe_H0_noLast_respects G
  have hmu := probe_no_last_mu_eq_rank G g hg0 hg1 ha
  have hge : RankAtLeast H0 (probeOuterOutput g) F a := by
    have hRV0 : RelativeValid H0 F :=
      ((completion_iff H0 F).2).mpr ⟨F, hresp, fun _ => Iff.rfl⟩
    obtain ⟨r, hr⟩ := rank_exists H0 (probeOuterOutput g) F hresp
    have hsame : SameCertificates F (Completion H0 F) :=
      fun x => agreement_preserves_prefixes (completion_agrees hRV0) x (h + q)
    have hrC : IsRank H0 (probeOuterOutput g) (Completion H0 F) r := by
      refine ⟨?_, fun l hl => hr.2 l ?_⟩
      · rw [rank_certificate H0 _ _ completion_respects r]
        obtain ⟨v, hv0, halt, hch, hcert⟩ := (rank_certificate H0 _ _ hresp r).mp hr.1
        exact ⟨v, hv0, halt, hch, fun j => (hsame (v j)).mp (hcert j)⟩
      · rw [rank_certificate H0 _ _ hresp l]
        obtain ⟨v, hv0, halt, hch, hcert⟩ := (rank_certificate H0 _ _ completion_respects l).mp hl
        exact ⟨v, hv0, halt, hch, fun j => (hsame (v j)).mpr (hcert j)⟩
    exact rank_prefix (hmu.2 H0 r hRV0 hrC) hresp hr.1
  have houter0 : ∀ v : Transcript (h + q),
      probeOuterOutput g v = true ↔ (∀ t : Fin h, v ⟨t.val, by omega⟩ = false) ∧
        g (probeCoreBitsNoLast v) = true := fun v => by
    simp [probeOuterOutput, List.all_eq_true, Bool.and_eq_true, h]
  have houterEq0 : ∀ v : Transcript (h + q), (∀ t : Fin h, v ⟨t.val, by omega⟩ = false) →
      probeOuterOutput g v = g (probeCoreBitsNoLast v) := fun v hm =>
    Bool.eq_iff_iff.mpr ((houter0 v).trans (and_iff_right hm))
  have hle : ∀ l, RankAtLeast H0 (probeOuterOutput g) F l → l ≤ a := by
    intro l hl
    cases l with
    | zero => exact Nat.zero_le _
    | succ l =>
      obtain ⟨w, hw0, halt, hchain, _⟩ := (rank_certificate H0 (probeOuterOutput g) F hresp (l + 1)).mp hl
      have hz : probeOuterOutput g (w 0) = false := by
        rw [hw0, houterEq0 _ (fun _ => rfl)]; exact hg0
      have hmodeMono : ∀ (x y : Fin (l + 2)), x < y → ∀ t : Fin h,
          w x ⟨t.val, by omega⟩ = true → w y ⟨t.val, by omega⟩ = true := fun x y hxy t hxt =>
        hchain x y hxy ⟨t.val, by omega⟩ hxt fun _ => by simp [H0, probeWitnessGraphNoLast, h, t.isLt]
      have hcoreC : ∀ (x y : Fin (l + 2)), x < y →
          (∀ t : Fin h, w x ⟨t.val, by omega⟩ = w y ⟨t.val, by omega⟩) →
          Compatible G (probeCoreBitsNoLast (w x)) (probeCoreBitsNoLast (w y)) := by
        intro x y hxy hm i hxi hli
        apply hchain x y hxy ⟨h + i.val, by omega⟩ hxi
        intro u
        by_cases hu : u.val < h
        · have e := hm ⟨u.val, hu⟩
          exact ⟨fun _ b => by rw [history]; dsimp only; rwa [← e],
                 fun _ b => by rw [history]; dsimp only; rwa [e]⟩
        · have hj : u.val - h < i.val := by have := u.isLt; dsimp at this; omega
          have hi := hli ⟨u.val - h, hj⟩
          have ex : history (probeCoreBitsNoLast (w x)) i ⟨u.val - h, hj⟩ =
              history (w x) ⟨h + i.val, by omega⟩ u :=
            congrArg (w x) (Fin.ext (by simp [h]; omega))
          have ey : history (probeCoreBitsNoLast (w y)) i ⟨u.val - h, hj⟩ =
              history (w y) ⟨h + i.val, by omega⟩ u :=
            congrArg (w y) (Fin.ext (by simp [h]; omega))
          rw [ex, ey] at hi
          refine ⟨fun hp => hi.1 ?_, fun hn => hi.2 ?_⟩
          · simp only [H0, probeWitnessGraphNoLast, show ¬ h + i.val < probeWidth q by dsimp [h]; omega,
              show ¬ u.val < probeWidth q from hu, ↓reduceDIte] at hp
            have hc : ∀ (a b : Fin q) (e : a = b) (u1 : Fin a.val) (u2 : Fin b.val),
                u1.val = u2.val → G.pos a u1 → G.pos b u2 := by
              intro a b e u1 u2 eu hpx; subst e; rwa [show u2 = u1 from Fin.ext eu.symm]
            exact hc ⟨h + i.val - probeWidth q, by dsimp [h]; omega⟩ i (Fin.ext (by dsimp [h]; omega)) _ _ rfl hp
          · simp only [H0, probeWitnessGraphNoLast, show ¬ h + i.val < probeWidth q by dsimp [h]; omega,
              show ¬ u.val < probeWidth q from hu, ↓reduceDIte] at hn
            have hc : ∀ (a b : Fin q) (e : a = b) (u1 : Fin a.val) (u2 : Fin b.val),
                u1.val = u2.val → G.neg a u1 → G.neg b u2 := by
              intro a b e u1 u2 eu hnx; subst e; rwa [show u2 = u1 from Fin.ext eu.symm]
            exact hc ⟨h + i.val - probeWidth q, by dsimp [h]; omega⟩ i (Fin.ext (by dsimp [h]; omega)) _ _ rfl hn
      apply ha.2 (l + 1)
      rw [rank_certificate G g (topSystem q) (fun _ _ _ _ _ => trivial) (l + 1)]
      by_cases hpar : (l + 1) % 2 = 1
      · have hlast : probeOuterOutput g (w (Fin.last (l + 1))) = true := by
          have := flip_parity_aux halt (Fin.last (l + 1)); simpa [hz, show (l + 1) % 2 ≠ 0 by omega] using this
        have hmAll : ∀ (x : Fin (l + 2)) (t : Fin h), w x ⟨t.val, by omega⟩ = false := fun x t => by
          by_cases hx : x = Fin.last (l + 1)
          · exact hx ▸ ((houter0 _).mp hlast).1 t
          · cases hxt : w x ⟨t.val, by omega⟩ with
            | false => rfl
            | true =>
              have hxlt : x < Fin.last (l + 1) := by
                have := x.isLt; simp [Fin.ext_iff] at hx; exact show x.val < l + 1 by omega
              exact absurd (((houter0 _).mp hlast).1 t) (by rw [hmodeMono x (Fin.last (l + 1)) hxlt t hxt]; decide)
        exact ⟨fun x => probeCoreBitsNoLast (w x), funext fun i => by simp [probeCoreBitsNoLast, hw0, zeroTranscript],
          fun j => by rw [← houterEq0 _ (hmAll _), ← houterEq0 _ (hmAll _)]; exact halt j,
          fun x y hxy => hcoreC x y hxy fun t => (hmAll x t).trans (hmAll y t).symm,
          fun _ _ _ _ => trivial⟩
      · have hprev : probeOuterOutput g (w ⟨l, by omega⟩) = true := by
          have := flip_parity_aux halt ⟨l, by omega⟩; simpa [hz, show l % 2 ≠ 0 by omega] using this
        have hlastF : probeOuterOutput g (w (Fin.last (l + 1))) = false := by
          have := flip_parity_aux halt (Fin.last (l + 1)); simpa [hz, show (l + 1) % 2 = 0 by omega] using this
        have hmInit : ∀ (x : Fin (l + 2)), x.val ≤ l → ∀ t : Fin h, w x ⟨t.val, by omega⟩ = false := fun x hx t => by
          by_cases he : x = ⟨l, by omega⟩
          · exact he ▸ ((houter0 _).mp hprev).1 t
          · cases hxt : w x ⟨t.val, by omega⟩ with
            | false => rfl
            | true =>
              exact absurd (((houter0 _).mp hprev).1 t)
                (by simp [hmodeMono x ⟨l, by omega⟩ (by simp [Fin.ext_iff] at he; change x.val < l; omega) t hxt])
        let u (x : Fin (l + 2)) : Transcript q :=
          if x.val ≤ l then probeCoreBitsNoLast (w x) else fun _ => true
        have hgu : ∀ x : Fin (l + 2), g (u x) = probeOuterOutput g (w x) := fun x => by
          by_cases hx : x.val ≤ l
          · simp [u, hx, houterEq0 _ (hmInit x hx)]
          · have ex : x = Fin.last (l + 1) := Fin.ext (by have := x.isLt; simp; omega)
            simp [u, ex, hg1, hlastF]
        refine ⟨u, funext fun i => by simp [u, probeCoreBitsNoLast, hw0, zeroTranscript],
          fun j => by rw [hgu, hgu]; exact halt j, fun x y hxy => ?_, fun _ _ _ _ => trivial⟩
        have hx : x.val ≤ l := by have := y.isLt; change x.val < y.val at hxy; omega
        by_cases hy : y.val ≤ l
        · simp only [u, hx, hy, ↓reduceIte]
          exact hcoreC x y hxy fun t => (hmInit x hx t).trans (hmInit y hy t).symm
        · intro i _ _; simp [u, hy]
  exact ⟨hge, hle⟩

/-- Concrete `ProbePreservingCompiler` obtained by composing R3's
`compileGameToRank` with G3's `compileProbeNoLastActual`. -/
private def probePreservingCompiler_default : ProbePreservingCompiler where
  wrap Γ := compileProbeNoLastActual (compileGameToRank Γ 0)
  respects Γ := by
    obtain ⟨hg, hs, _⟩ := compileProbeNoLastActual_spec (compileGameToRank Γ 0)
    rw [hg, hs]
    exact probe_H0_noLast_respects _
  rank_eq Γ M hM := by
    obtain ⟨hg, hs, ho⟩ := compileProbeNoLastActual_spec (compileGameToRank Γ 0)
    rw [hg, hs, ho]
    have enc := compileGameToRank_encoding Γ 0
    have h1 : (compileGameToRank Γ 0).outputCircuit.eval (fun _ => true) = false := by
      simpa [run_topSystem] using enc.top_zero
    exact probe_no_last_H0_rank _ _ enc.bottom_zero h1 (compileGameToRank_rank Γ 0 hM)
  optRank_eq Γ M hM := by
    obtain ⟨_, hs, ho⟩ := compileProbeNoLastActual_spec (compileGameToRank Γ 0)
    rw [hs, ho]
    have enc := compileGameToRank_encoding Γ 0
    have h1 : (compileGameToRank Γ 0).outputCircuit.eval (fun _ => true) = false := by
      simpa [run_topSystem] using enc.top_zero
    exact probe_no_last_mu_eq_rank _ _ enc.bottom_zero h1 (compileGameToRank_rank Γ 0 hM)
  computes := by
    obtain ⟨G1, hG1⟩ := Computes.compileGameToRankBits
    obtain ⟨G2, hG2⟩ := compileProbeNoLastActual_polytime
    have hw1 : Writes (id : List Bool → List Bool) compileGameToRankBits := ⟨G1, congrFun hG1⟩
    have hne : Tests (id : List Bool → List Bool) (fun w => decide (compileGameToRankBits w ≠ [])) :=
      (Counts.lt (Counts.constant id 0) hw1.length).eq fun w => by
        cases h : compileGameToRankBits w <;> simp [h]
    have hw2 : Writes (id : List Bool → List Bool) (fun w => G2.generate (compileGameToRankBits w)) :=
      hw1.map ⟨G2, rfl⟩
    obtain ⟨G3, hG3⟩ := (Writes.branch hne hw2 (Writes.fixed id [])).eq
      (g := fun w => match readGame w with
        | some Γ => _root_.NPOracle.ActualRankEncoding.encodeInstance
            (compileProbeNoLastActual (compileGameToRank Γ 0))
        | none => []) fun w => by
      simp only [decide_eq_true_eq]
      by_cases hc : compileGameToRankBits w = []
      · simp only [hc, ne_eq, not_true_eq_false, ↓reduceIte]
        unfold compileGameToRankBits at hc
        cases hr : readGame w with
        | none => rfl
        | some Γ => rw [hr] at hc; exact (encodeInstance_nonempty _ hc).elim
      · simp only [ne_eq, hc, not_false_eq_true, ↓reduceIte]
        have hc' := hc
        unfold compileGameToRankBits at hc' ⊢
        cases hr : readGame w with
        | none => rw [hr] at hc'; exact (hc' rfl).elim
        | some Γ => exact hG2 _
    exact ⟨G3, funext hG3⟩

theorem probePreservingCompiler_exists : Nonempty ProbePreservingCompiler :=
  ⟨probePreservingCompiler_default⟩

/-- End-to-end `FP^{NEXP₂}` metric completeness for optimal certified rank `μ`
(discharging `ProbePreservingCompiler` via G3's probe wrapper). -/
theorem r4_metric_complete_minRank_default (hMIP : FeigeLovaszMIP₂) :
    MetricCompleteFPNEXP₂ exactMinRank ∧ MetricCompleteFPNEXP₂ exactMinRankBits :=
  r4_metric_complete_minRank hMIP probePreservingCompiler_default

/-- End-to-end `P^{NEXP₂}` completeness for `BIT-μ` (both unary and binary
indices, discharging `ProbePreservingCompiler` via G3's probe wrapper). -/
theorem r5_pnexp_complete_minRank_default (hMIP : FeigeLovaszMIP₂) :
    PNEXP₂Complete bitMu ∧ PNEXP₂Complete bitMuBinary :=
  r5_pnexp_complete_minRank hMIP probePreservingCompiler_default

end NPOracle.ReverseGame
