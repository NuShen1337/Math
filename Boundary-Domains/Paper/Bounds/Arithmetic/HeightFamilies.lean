import Paper.Bounds.Arithmetic.AlgTable
import Theoretical.Bounds.Heights.ArithmeticCost

/-! # Matrix families for the rational and real algebraic prices -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

open Filter Topology LogPotential

def rationalInput (g : Gram .rational E) : AlgebraicGram where
  dimension := g.size
  mat := g.mat
  pos := g.psd
  nonzero := g.positive
  trace := trace_size g
  integral i j := (RealAlg.rational (g.entries i j)).integral

def algebraicInput (j : AlgFamily E) : AlgebraicGram where
  dimension := j.val.size
  mat := j.val.mat
  pos := j.val.psd
  nonzero := j.val.positive
  trace := trace_size j.val
  integral := j.property

variable [Fintype V] [Nonempty V]

theorem alg_nonempty (hL : ∀ v, ¬E v v) : Nonempty (AlgFamily E) := by
  obtain ⟨P,hp,hf,he⟩ := alg_unit hL
  obtain ⟨j,_⟩ := alg_input hp hf (by rw [he];norm_num)
  exact ⟨j⟩

theorem alg_positive (hL : ∀ v, ¬E v v) : 0 < algValue E := by
  obtain ⟨P,hp,hf,he⟩ := alg_unit hL
  exact zero_lt_one.trans_le (le_csSup (alg_bounded E) ⟨1,Nat.zero_lt_one,P,hp,hf,he⟩)

theorem alg_zero_mass (hL : ∀ v, ¬E v v) :
    upper (mass 0) (Set.range fun j : AlgFamily E => data (algebraicInput j)) =
      1-1/algValue E := by
  let S := Set.range fun j : AlgFamily E => data (algebraicInput j)
  have hn := alg_nonempty hL
  have hp := alg_positive hL
  have hu : upper (mass 0) S ≤ 1-1/algValue E := by
    apply csSup_le ((Set.range_nonempty _).image _)
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    exact (zero_fraction j.val 0).trans_le ((score_conversion j.val zero_lt_one hp).mpr
      (le_csSup (alg_bounded E) (alg_ratio j)))
  have hl := (recover_bound hp hu).1
  refine le_antisymm hu ?_
  rw [sub_le_comm,← le_one_div hp (sub_pos.mpr hl)]
  obtain ⟨P,hp,hf,he⟩ := alg_unit hL
  refine csSup_le (show (algScores E).Nonempty from ⟨1,1,Nat.zero_lt_one,P,hp,hf,he⟩) ?_
  rintro _ ⟨d,hd,Q,hq,hg,rfl⟩
  rcases (score_nonneg Q).eq_or_lt with he'|hpos
  · rw [← he']
    exact one_div_nonneg.mpr (sub_nonneg.mpr hl.le)
  obtain ⟨j,hj⟩ := alg_input hq hg hpos
  rw [← inverse_fraction] at hj
  refine hj.trans (one_div_le_one_div_of_le (sub_pos.mpr hl) (sub_le_sub_left ?_ _))
  rw [← zero_fraction]
  exact le_csSup (bdd_mass S 0) ⟨_,⟨j,rfl⟩,rfl⟩

end BoundaryDomains.Bounds.Spectral
