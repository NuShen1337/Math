import Theoretical.Transfer.SparseRoleCoverage
import Theoretical.Transfer.Classical.EncodedClassicalOriginalBackendBudget
import Theoretical.Transfer.ConstructedSourceMenu
import MathlibImports

/-! The native OT role is the identity on legal dyadic indices. Adjacent
protected parameters therefore suffice for the support-to-source reduction. -/
namespace NuSeal.NativeComplexity

def band (C d lam : ℕ) : Finset ℕ :=
  (actualRoleSourceMenu C d 1 lam).filter (· < reductionIndexBound C d (2 * lam))

theorem band_subset (C d lam : ℕ) : band C d lam ⊆ actualRoleSourceMenu C d 1 lam :=
  Finset.filter_subset _ _

theorem band_size_bound {C d lam M : ℕ} (h : M ∈ band C d lam) :
    M < C * 2^d * (lam+1)^d := by
  have hu := (Finset.mem_filter.mp h).2
  apply hu.trans_le
  unfold reductionIndexBound
  calc
    _ ≤ C * (2*(lam+1))^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [mul_pow, Nat.mul_assoc]

/-- Starting from any large enough dyadic parameter, each later source size
falls between two consecutive lower endpoints, also inside the original menu. -/
theorem covers_tail (C d cutoff : ℕ) (hC : 0 < C) (hd : 1 ≤ d) :
    ∃ M₀, ∀ M, M₀ ≤ M → (∃ e, M = 2^e) →
      ∃ lam, ActualRoleLegalIndex lam ∧ cutoff ≤ lam ∧ M ∈ band C d lam := by
  let k := max 16 (max cutoff (C * 3^d))
  let F := fun i : ℕ => reductionIndexBound C d (2^(k+i))
  refine ⟨F 0, fun M hl hdy => ?_⟩
  have ex : ∃ j, M < F (j+1) := by
    refine ⟨M, (Nat.lt_two_pow_self (n := M)).trans_le ?_⟩
    have he : 2^M ≤ 2^(k+(M+1)) := Nat.pow_le_pow_right (by decide) (by omega)
    have hp := Nat.le_self_pow (by omega : d ≠ 0) (2^(k+(M+1))+1)
    exact he.trans ((Nat.le_succ _).trans (hp.trans (Nat.le_mul_of_pos_left _ hC)))
  let j := Nat.find ex
  have hhi : M < F (j+1) := Nat.find_spec ex
  have hlo : F j ≤ M := by
    cases hj : j with
    | zero => exact hl
    | succ i =>
      have hlt : i < Nat.find ex := by change i < j; omega
      exact le_of_not_gt (Nat.find_min ex hlt)
  let lam := 2^(k+j)
  have hkl : k ≤ lam := (Nat.le_add_right k j).trans (Nat.lt_two_pow_self.le)
  have h16 : 16 ≤ lam := (le_max_left _ _).trans hkl
  have hcut : cutoff ≤ lam := (le_max_left _ _).trans ((le_max_right _ _).trans hkl)
  have hcoef : C*3^d ≤ lam := (le_max_right _ _).trans ((le_max_right _ _).trans hkl)
  have hnext : 2^(k+(j+1)) = 2*lam := by simp [lam, ← Nat.add_assoc, pow_succ, Nat.mul_comm]
  change M < reductionIndexBound C d (2^(k+(j+1))) at hhi
  rw [hnext] at hhi
  have hcap : reductionIndexBound C d (2*lam) ≤ lam^actualRoleMenuExponent d 1 := calc
    _ ≤ C * (3*lam)^d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (C*3^d)*lam^d := by rw [mul_pow, Nat.mul_assoc]
    _ ≤ lam*lam^d := Nat.mul_le_mul_right _ hcoef
    _ = lam^(d+1) := by rw [pow_succ, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold actualRoleMenuExponent; omega)
  exact ⟨lam, ⟨h16,k+j,rfl⟩,hcut, Finset.mem_filter.mpr
    ⟨(mem_actualRoleSourceMenu_iff ..).mpr ⟨hdy,hlo,hhi.le.trans hcap⟩, hhi⟩⟩

theorem infinitely_many_parameters (C d : ℕ) (hC : 0 < C) (hd : 1 ≤ d)
    (G : Set ℕ) (hG : G.Infinite) (hdy : ∀ M ∈ G, ∃ e, M = 2^e) :
    {lam | ActualRoleLegalIndex lam ∧ ∃ M ∈ G, M ∈ band C d lam}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro cutoff
  obtain ⟨M₀, hit⟩ := covers_tail C d (cutoff+1) hC hd
  obtain ⟨M, hg, hl⟩ := hG.exists_gt M₀
  obtain ⟨lam, legal, large, h⟩ := hit M hl.le (hdy M hg)
  exact ⟨lam, ⟨legal,M,hg,h⟩,large⟩

open EncodedOTSupportMenu Exploration.ConstantSeededMenu in
/-- The degree used in the exponent bound belongs to the constructed support
maps. Every retained matrix uses the existing YES and NO reductions. -/
theorem native_band_maps (ot : EncodedOriginalNativeRoles.OTFamily) :
    ∃ C d A j : ℕ, 16 ≤ C ∧ 1 ≤ d ∧ ∀ lam M, M ∈ band C d lam →
      ∃ red : NandArithmetic.Circuit (ot.keyWidth lam+1) (matrixWidth M),
        Exploration.ConstantSeededMenu.MapComplete (ot.image lam).firstCircuit red ∧
        Exploration.ConstantSeededMenu.MapSound (ot.image lam).firstCircuit red ∧
        red.gates ≤ A*(lam+1)^j := by
  obtain ⟨C,d,A,j,hC,hd,h⟩ := ConstructedSourceMenu.native_all_menu_interfaces ot
  obtain ⟨red,yes,no,gates⟩ := h 1
  refine ⟨C,d,A,j,hC,hd,fun lam M hm => ?_⟩
  obtain ⟨i,rfl⟩ := actualSize_surjective C d 1 lam M (band_subset C d lam hm)
  exact ⟨red lam i, yes lam i, no lam i, by simpa using gates lam i⟩

open EncodedOTSupportMenu Exploration SourceMapResources in
/-- If the first circuit grows with degree u, the padding degree can be
chosen as max(1,u*v) for the universal source-index degree v. -/
theorem padding_degree :
    ∃ v : ℕ, ∀ (ot : EncodedOriginalNativeRoles.OTFamily) (H u : ℕ),
      (∀ lam, let f := (ot.image lam).firstCircuit.val
        f.gates+f.wires+ot.keyWidth lam+2 ≤ H*(lam+1)^u) →
      ∃ C A j : ℕ, 16 ≤ C ∧ ∀ lam M, M ∈ band C (max 1 (u*v)) lam →
        ∃ red : NandArithmetic.Circuit (ot.keyWidth lam+1) (matrixWidth M),
          ConstantSeededMenu.MapComplete (ot.image lam).firstCircuit red ∧
          ConstantSeededMenu.MapSound (ot.image lam).firstCircuit red ∧
          red.gates ≤ A*(lam+1)^j := by
  obtain ⟨c,v,a,j,baseMap⟩ := SupportConstructedMap.exists_base_source_interface
  refine ⟨v, fun ot H u hsize => ?_⟩
  let C := max 16 (c*H^v)
  let d := max 1 (u*v)
  have hC : 16 ≤ C := le_max_left _ _
  refine ⟨C, a*H^j+3, u*j, hC, fun lam M hm => ?_⟩
  let f := (ot.image lam).firstCircuit
  obtain ⟨N,base,legal,hi,hg,hyes,hno⟩ := baseMap _ _ f.val
  have compose (A e : ℕ) :
      A*(f.val.gates+f.val.wires+ot.keyWidth lam+2)^e ≤ A*H^e*(lam+1)^(u*e) := calc
    _ ≤ A*(H*(lam+1)^u)^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hsize lam) _)
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_assoc]
  have fit : N ≤ reductionIndexBound C d lam := (hi.trans (compose c v)).trans
    (Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
  have yes : ConstantSeededMenu.MapComplete f base := by
    intro key hk
    rw [ConstructedSourceMenu.mappedMatrix_eq]
    exact hyes key false ((SeededSourceMapCompatibility.member_iff_eval f key).mp hk)
  have no : ConstantSeededMenu.MapSound f base := by
    intro key hk
    rw [ConstructedSourceMenu.mappedMatrix_eq]
    exact hno key false (fun h => hk ((SeededSourceMapCompatibility.member_iff_eval f key).mpr h))
  obtain ⟨i,rfl⟩ := actualSize_surjective C d 1 lam M (band_subset C d lam hm)
  exact ⟨menuLift C d 1 lam N hC legal fit base i,
    SeededSourceMapMenu.menu_complete C d 1 lam N hC legal fit f base yes i,
    SeededSourceMapMenu.menu_sound C d 1 lam N hC legal fit f base no i, by
      simpa using menuLift_resource_bound C d 1 lam N (a*H^j) (u*j) hC legal fit base
        (hg.trans (compose a j)) i⟩

open WrapperResources in
/-- Exact number of scheduled fresh responses at advantage 1/u. The integer
u is arbitrary at this index and can itself grow faster than a polynomial. -/
theorem extraction_calls (N ell P W u : ℕ) (hu : 0 < u) :
    FiniteMain.Algorithms.repetitionCount ell (inverseThreshold u 0 N) *
      queryCount N P W (inverseThreshold (2*u) 0 N) =
      512 * isolationMenuLength ell * (W+2) * nextPowerOfTwo P^2 *
        (N+2+probeBudgetBits (W+2)) * u^3 := by
  rw [repetitionCount_inverseThreshold _ _ _ _ hu, queryCount,
    sampleCount_inverseThreshold _ _ _ _ _ (by omega)]
  simp only [pow_zero, Nat.mul_one]
  ring

open Filter Real in
/-- A constant multiplying the log of a tester's budget is absorbed by the
strict exponent slack. The source cap contributes the factor d. -/
theorem exponent_slack (d : ℕ) {δ σ : ℝ} (h : (d : ℝ)*δ < σ) (K : ℝ) :
    ∀ᶠ x : ℝ in atTop, K * x ^ ((d : ℝ)*δ) ≤ x ^ σ := by
  have ht := tendsto_rpow_atTop (sub_pos.mpr h)
  filter_upwards [eventually_ge_atTop (1 : ℝ), ht.eventually_ge_atTop K] with x hx hk
  calc
    _ ≤ x ^ (σ - (d : ℝ)*δ) * x ^ ((d : ℝ)*δ) :=
      mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg (by linarith) _)
    _ = _ := by rw [← Real.rpow_add (by linarith : 0 < x), sub_add_cancel]

open Filter Real in
/-- Simultaneously for all actual retained coordinates, a log-resource cost
`K M^δ` fits the OT tester's log-resource cap `lam^σ` on the tail. -/
theorem band_log_budget (C d : ℕ) {δ σ K : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (h : (d : ℝ)*δ < σ) :
    ∀ᶠ lam : ℕ in atTop, ∀ M ∈ band C d lam, K * (M : ℝ)^δ ≤ (lam : ℝ)^σ := by
  let U := C * 2^d * 2^d
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (exponent_slack d h (K * (U : ℝ)^δ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), ht] with lam hl hfit
  intro M hm
  have hn : M ≤ U * lam^d := calc
    M ≤ C*2^d*(lam+1)^d := (band_size_bound hm).le
    _ ≤ C*2^d*(2*lam)^d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = U * lam^d := by rw [mul_pow, ← Nat.mul_assoc]
  have hr : (M : ℝ) ≤ (U : ℝ)*(lam : ℝ)^d := by exact_mod_cast hn
  calc
    _ ≤ K * ((U : ℝ)*(lam : ℝ)^d)^δ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hr hδ) hK
    _ = (K * (U : ℝ)^δ) * (lam : ℝ)^((d : ℝ)*δ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), mul_assoc]
    _ ≤ _ := hfit

open EncodedClassicalOriginalBackendBudget in
theorem compile_budget_quartic (V : ℕ) : compileBudget V ≤ 48079008*(V+1)^4 := by
  unfold compileBudget primitiveBudget literalBudget
  ring_nf
  omega

open EncodedOracleDAG ClassicalOracleBackend EncodedClassicalOriginalBackendBudget in
/-- Literal code, randomness, workspace and clock of the actual lowered tester. -/
theorem compiled_cost {s : Signature} (impl : Implementation s) {n m : ℕ} (c : Circuit s n m) :
    let V := n+m+c.wires+QuantumOracleBackend.flatSteps c.program+
      c.program.oracleCost (fun op => measuredResource (impl op))
    measuredResource (compiledPrimitive impl c) ≤ 48079008*(V+1)^4 :=
  (compiled_measuredResource_le_of_sum_le impl c _ le_rfl).trans (compile_budget_quartic _)

end NuSeal.NativeComplexity

#print axioms NuSeal.NativeComplexity.infinitely_many_parameters
#print axioms NuSeal.NativeComplexity.native_band_maps
#print axioms NuSeal.NativeComplexity.padding_degree
#print axioms NuSeal.NativeComplexity.extraction_calls
#print axioms NuSeal.NativeComplexity.exponent_slack
#print axioms NuSeal.NativeComplexity.band_log_budget
#print axioms NuSeal.NativeComplexity.compiled_cost
