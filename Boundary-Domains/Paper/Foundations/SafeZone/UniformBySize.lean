import Paper.Foundations.Safe.WindowFinal
import Theoretical.Foundations.EffectiveGraphs.CountGraph
import Paper.Foundations.Resources.Stability

/-! # A single cap for every graph of a specified order -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem SuppliesCaps.by_size (h : SuppliesCaps X) :
    ∃ D : ℕ × ℚ × ℚ → ℕ, Run X D ∧
      ∀ (T : Graph) (z η : ℚ), 0 < z → 0 < η →
        0 < D (T.n,z,η) ∧
        T.B z - (η:ℝ) ≤ capped .complex T.G.Adj (D (T.n,z,η)) z := by
  obtain ⟨b,hb,he⟩ := h
  have ht : Run X (fun p : (ℕ × ℚ × ℚ) × ℕ => b (fromBits p.1.1 p.2,p.1.2)) :=
    hb.comp ((Run.fst.left.fromBits Run.snd).pair Run.fst.right)
  have hs := ht.sup ((Run.const 2).npow (Run.fst.npair Run.fst))
  refine ⟨_,hs,fun T z η hz hη => ?_⟩
  obtain ⟨i,hi,ht⟩ := T.numbered
  have hu := Finset.le_sup (f := fun j => b (fromBits T.n j,z,η))
    (Finset.mem_range.mpr hi)
  rw [ht] at hu
  obtain ⟨hd,hg⟩ := he T z η hz hη
  refine ⟨hd.trans_le hu,hg.trans (capped_le hd ?_)⟩
  intro d hp hb
  exact optimum_le_capped _ _ (Rat.cast_nonneg.mpr hz.le) hp (hb.trans hu)

end BoundaryDomains.Effective
