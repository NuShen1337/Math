import Theoretical.Foundations.RealSampling.RootBrackets

/-! # Selection of a convergent sequence of exact algebraic roots -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Finset Filter Topology
open scoped Classical ComplexOrder

open Polynomial

variable {A B : SamplePair} {S : Subring SamplePair} {x : ℝ}

theorem nearby_samples {p : Polynomial ℝ} (hp : p.eval x = 0) (hd : p.derivative.eval x ≠ 0)
    {P : ℕ → Polynomial SampleReal}
    (h : ∀ y : ℝ, Tendsto (fun n => aeval y (P n)) atTop (𝓝 (p.eval y)))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ y : SampleReal, y ∈ (P n).roots ∧ dist (y:ℝ) x < ε := by
  obtain ⟨r,hr,hr',ht⟩ := bracket_real_zero p hp hd he
  filter_upwards [((h (x-r)).mul (h (x+r))).eventually (gt_mem_nhds ht)] with n hn
  obtain ⟨y,hy,hz⟩ := bracket_sample (p := P n) (x := x) hr hn
  exact ⟨y,hy,hz.trans_lt hr'⟩

theorem sample_root_sequence {p : Polynomial ℝ} (hp : p.eval x = 0)
    (hd : p.derivative.eval x ≠ 0) {P : ℕ → Polynomial SampleReal}
    (h : ∀ y : ℝ, Tendsto (fun n => aeval y (P n)) atTop (𝓝 (p.eval y))) :
    ∃ y : ℕ → SampleReal, Tendsto (fun n => (y n : ℝ)) atTop (𝓝 x) ∧
      ∀ᶠ n in atTop, (P n).eval (y n) = 0 := by
  have hc (n : ℕ) : ∃ z : SampleReal, ∀ a ∈ (P n).roots,
      z ∈ (P n).roots ∧ dist (z:ℝ) x ≤ dist (a:ℝ) x := by
    by_cases hn : (P n).roots.toFinset.Nonempty
    · obtain ⟨z,hz,hm⟩ := exists_min_image _ (fun a : SampleReal => dist (a:ℝ) x) hn
      exact ⟨z,fun a ha => ⟨Multiset.mem_toFinset.mp hz,hm a (Multiset.mem_toFinset.mpr ha)⟩⟩
    exact ⟨0,fun a ha => (hn ⟨a,Multiset.mem_toFinset.mpr ha⟩).elim⟩
  choose y hy using hc
  refine ⟨y,Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro ε he
    filter_upwards [nearby_samples hp hd h he] with n hn
    obtain ⟨z,hz,hz'⟩ := hn
    exact (hy n z hz).2.trans_lt hz'
  filter_upwards [nearby_samples hp hd h one_pos] with n hn
  obtain ⟨z,hz,_⟩ := hn
  exact isRoot_of_mem_roots (hy n z hz).1

end BoundaryDomains.FiniteTest
