import Theoretical.Inverse.SeriesDegrees.SummableWeights
import Theoretical.Foundations.Oracle.BoundedSum
import Theoretical.Foundations.OracleValues.ReadBasic

/-! # Computing the total mass by truncation at a payment index -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Controller Finset

variable {U : Graph} {m : ℕ} {ρ : ℚ} {T : ℕ → ℕ} {L : ℕ → Graph}

theorem total_mass (ht : Run Zero T) (hl : Run Zero L) (hs : OneSeries U.G m ρ T L) :
    Reads Zero (∑' i, paymentWeight ρ T L i * graphSize (L i)) := by
  let v := fun i => paymentWeight ρ T L i * graphSize (L i)
  have hu : Run Zero (fun p : ℕ × ℕ => coefficient ρ T L p.2 * ((L p.2).n:ℚ)) :=
    ((coefficient_run ht hl).comp Run.snd).qmul (hl.order.comp Run.snd).toRat
  apply Reads.name.mpr
  refine ⟨_,hu.qsum Run.id,fun k => ?_⟩
  have he : ((∑ i ∈ range k, coefficient ρ T L i * ((L i).n:ℚ):ℚ):ℝ) =
      ∑ i ∈ range k, v i := by
    rw [Rat.cast_sum]
    exact sum_congr rfl fun i _ => by rw [Rat.cast_mul,cast_coefficient,Rat.cast_natCast]; rfl
  change |((∑ i ∈ range k, coefficient ρ T L i * ((L i).n:ℚ):ℚ):ℝ) - ∑' i, v i| ≤ _
  have hsum : Summable v := summable_payments hs size_bounds
  have hpos : 0 ≤ ∑' j, v (j+k) :=
    tsum_nonneg fun i => mul_nonneg (weighted_pos hs _).le (size_bounds _).1
  rw [he,← hsum.sum_add_tsum_nat_add k,sub_add_cancel_left,abs_neg,abs_of_nonneg hpos]
  exact hs.tail graphSize (fun i => size_bounds (L i)) k k (hs.dates.id_le k)

end BoundaryDomains.Effective
