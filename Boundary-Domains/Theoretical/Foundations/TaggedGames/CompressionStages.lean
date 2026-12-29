import Statement.Foundations.GameCoding.LiteratureGames
import Theoretical.Foundations.SourcePrograms.ProgramSpecialization
import Theoretical.Foundations.GameAlgorithms.SamplerCounting
import Theoretical.Foundations.TaggedGames.PrefixMass
import Theoretical.Foundations.TracialGames.TraceSupremum

/-! # Tail tests, finite tracial strategies and the first game -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation Finset
open scoped Classical Matrix

variable {m n : ℕ} {H : Games}

theorem compressed_table {m n a p d : ℕ} {G : Arena m n} {V : Arena a p}
    (h : ∀ s : ℝ, finiteScore G true s → finiteScore V true ((1+s)/2))
    (hd : 0 < d) (M : Strategy m n d) (hm : Measurement M)
    (hc : ∀ x y, (∃ u v, G.bad x y u v = true) → ∀ a b, Commute (M x a) (M y b)) :
    finitePlay V true (G.loss M / 2) := by
  have hs : finiteScore G true (1-G.loss M) :=
    (finiteScore_iff (by ring : 1-G.loss M+G.loss M=1)).mpr
      (finitePlay_of_measurement hd hm G (fun _ => hc))
  have he : (1+(1-G.loss M))/2 + G.loss M / 2 = 1 := by ring
  exact (finiteScore_iff he).mp (h _ hs)

theorem MNYCompression.stages (h : MNYCompression) {f : ℕ × ℕ →. ℕ} (hf : Partrec f) :
    ∃ H : Games, GameAlgorithm H ∧ ∀ e,
    CodedStages (H.arena e) f e ∧
    (∀ d, 0 < d → ∀ M : Strategy (H.questions e) (H.answers e) d, Measurement M →
      (H.arena e).loss M ≠ 0) := by
  obtain ⟨H,hr,hu,hh⟩ := h
  obtain ⟨b,hb,he⟩ := specialize_level hf
  refine ⟨H.reindex b,(uniform_algorithm hr hu).reindex hb,fun e => ?_⟩
  obtain ⟨κ,L,U,V,⟨P⟩,hs,hy,hn,hc,ht,hz⟩ := hh (b e)
  have hf' (i : ℕ) := (haltingSentence_iff (b e) (κ+i)).trans (he e (κ+i))
  refine ⟨⟨κ,L,U,V,P.tagged,fun i => (hs i).some.tagged,?_,?_,?_,?_⟩,?_⟩
  · intro i hi δ hδ
    exact ((finiteScore_iff (by ring : 1-δ+δ=1)).mp (hy i ((hf' i).mpr hi) δ hδ)).mixture
  · intro i hi
    exact (not_fullSync_iff _).mp (hn i (mt (hf' i).mp hi))
  · intro i d hd M hm hM δ hδ
    exact ((compressed_table (hc i) hd M hm hM).mono (le_add_of_nonneg_right hδ.le)).mixture
  · rintro ⟨i,hi⟩
    exact (not_fullSync_iff _).mp (ht ⟨i,(not_fullSync_iff _).mpr hi⟩)
  · intro d hd M hm hl
    apply hz
    apply (finiteScore_iff (show (1:ℝ)+0=1 by ring)).mpr
    exact (finitePlay_of_table hd hm _).mono hl.le

end BoundaryDomains.Effective
