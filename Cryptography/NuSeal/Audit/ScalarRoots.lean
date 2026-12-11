import Lean

/-! The scalar theorem lists shared by the type and axiom audits. -/

namespace Audit

open Lean

def comparedTheorems : Array Name := #[
  `Solution.block_equivalence,
  `Solution.radius_interval,
  `Solution.support_gap,
  `Solution.scalar_cancellation,
  `Solution.authenticated_roundtrip,
  `Solution.fresh_challenge_query,
  `Solution.cached_seed_unique,
  `Solution.cca_loss,
  `Solution.independent_list_count,
  `Solution.profile_comparison,
  `Solution.profile_tail,
  `Solution.scalar_family_gap,
  `Solution.finite_key_support,
  `Solution.adaptive_coupling,
  `Solution.single_batch_reduction,
  `Solution.adaptive_cca2,
  `Solution.original_cca2_profile
]

def profileTheorems : Array Name := #[
  `NuSeal.OriginalScalar.keygen_legal,
  `NuSeal.OriginalScalar.decode_of_small,
  `NuSeal.OriginalScalar.batch_residual_bound,
  `NuSeal.OriginalScalar.small_l1_exact,
  `NuSeal.OriginalScalar.residual_moment,
  `NuSeal.OriginalScalar.batch_tail,
  `NuSeal.OriginalScalar.gaussian_normalized,
  `NuSeal.OriginalScalar.gaussian_central,
  `NuSeal.OriginalScalar.test_range,
  `NuSeal.OriginalScalar.uniform_fair,
  `NuSeal.OriginalScalar.native_branch,
  `NuSeal.OriginalScalar.sampling_gap,
  `NuSeal.OriginalScalar.cpa_lwe_bound,
  `NuSeal.OriginalScalar.chosen_cpa,
  `NuSeal.OriginalScalar.chosen_profile,
  `NuSeal.OriginalScalar.matrix_bias,
  `NuSeal.OriginalScalar.mask_bias,
  `NuSeal.OriginalScalar.grid_bias,
  `NuSeal.OriginalScalar.error_tensor,
  `NuSeal.OriginalScalar.failure_coupling,
  `NuSeal.OriginalScalar.fixed_key_bound,
  `NuSeal.OriginalScalar.scalar_cpa,
  `Solution.scalar_cca2_lwe,
  `NuSeal.OriginalScalar.rounded_mgf,
  `NuSeal.OriginalScalar.ideal_failure_274,
  `NuSeal.OriginalScalar.native_failure_bound,
  `NuSeal.OriginalScalar.error_search_cdf,
  `NuSeal.OriginalScalar.error_word_distance,
  `NuSeal.OriginalScalar.error_batch_distance,
  `NuSeal.OriginalScalar.CDF.atan_encloses,
  `NuSeal.OriginalScalar.CDF.normalizer_accuracy,
  `NuSeal.OriginalScalar.CDF.errorCDF_eq,
  `NuSeal.OriginalScalar.CDF.taylor_error,
  `NuSeal.OriginalScalar.CDF.state_accuracy,
  `NuSeal.OriginalScalar.CDF.positive_mid,
  `NuSeal.OriginalScalar.cdf_discrepancy_bound,
  `NuSeal.OriginalScalar.full_error_sampler_bias,
  `NuSeal.OriginalScalar.native_chosen_cpa,
  `Solution.scalar_correctness_273,
  `Solution.native_scalar_cca2,
  `NuSeal.OriginalScalar.secret_cdf_cells,
  `NuSeal.OriginalScalar.bucket_bounds,
  `NuSeal.OriginalScalar.secret_peak,
  `NuSeal.OriginalScalar.secret_tail,
  `NuSeal.OriginalScalar.clipping_bias,
  `NuSeal.OriginalScalar.syndrome_universal,
  `NuSeal.OriginalScalar.hash_one_column,
  `NuSeal.OriginalScalar.full_public_key_bias,
  `NuSeal.FiniteLaw.universal_hash_sq,
  `Solution.scalar_chosen_cpa_774,
  `Solution.scalar_cca2_774,
  `Paper.zero_padded_batch_support_iff
]

end Audit
