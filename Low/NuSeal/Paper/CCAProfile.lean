module

public import Statement.OriginalScalar
public import Paper.CCAEndToEnd

@[expose] public section
namespace NuSeal.OriginalScalar
open BatchCCA

private theorem collect_terms (x Q D a b : ℝ) : x + Q/a + Q*(1/b) + D/a = x + (Q+D)/a + Q/b := by ring

theorem _root_.Solution.original_cca2_profile : CCA2Profile := by
  intro A _ _ Q D adv lweGap decoding privacy
  have h := Solution.adaptive_cca2 keygen encrypt decode adv (1/(2:ℝ)^273) (by positivity) decoding
  apply h.trans
  calc
    _ ≤ (2*lweGap + 774/(2:ℝ)^1044) + Q/(2:ℝ)^bits + (Q:ℝ)*(1/(2:ℝ)^273) + D/(2:ℝ)^bits :=
      add_le_add (add_le_add (add_le_add privacy le_rfl) le_rfl) le_rfl
    _ = _ := collect_terms _ _ _ _ _

end NuSeal.OriginalScalar
