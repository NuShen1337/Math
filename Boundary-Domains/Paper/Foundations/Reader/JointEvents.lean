import Paper.Foundations.Reader.BinarySpectral
import Theoretical.Foundations.Reader.ReaderExact

/-! # Joint spectral questions for commuting signs -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {K A B C P Q U : Square d}
variable {R S : Question d} {c e : Cell} {g : Grid d}

theorem spectral_commute (ha : Symmetry K A) (hb : Symmetry K B) (hc : A*B = B*A)
    (s t : Bool) : spectral K A s * spectral K B t = spectral K B t * spectral K A s := by
  have he : flip s A * flip t B = flip t B * flip s A := by
    cases s <;> cases t <;> simp [flip,hc]
  simp only [spectral,Matrix.smul_mul,Matrix.mul_smul]
  congr 2
  simp only [Matrix.add_mul,Matrix.mul_add,(ha.flipped s).left,(ha.flipped s).right,
    (hb.flipped t).left,(hb.flipped t).right,he]
  abel

theorem first_event (ha : Symmetry K A) (B : Square d) (s : Bool) :
    event (joint K A B) .fst s = spectral K A s := by
  change spectral K A s * spectral K B false + spectral K A s * spectral K B true = _
  rw [← Matrix.mul_add,spectral_total,ha.spectral_right]

theorem second_event (A : Square d) (hb : Symmetry K B) (s : Bool) :
    event (joint K A B) .snd s = spectral K B s := by
  change spectral K A false * spectral K B s + spectral K A true * spectral K B s = _
  rw [← Matrix.add_mul,spectral_total,hb.spectral_left]

theorem joint_first (ha : Symmetry K A) (B : Square d) : sign (joint K A B) .fst = A := by
  rw [sign,first_event ha,first_event ha,spectral_difference]

theorem joint_second (A : Square d) (hb : Symmetry K B) : sign (joint K A B) .snd = B := by
  rw [sign,second_event _ hb,second_event _ hb,spectral_difference]

theorem disjoint_spectral (ha : Symmetry K A) {s t : Bool} (hn : s ≠ t) :
    spectral K A s * spectral K A t = 0 := by
  rw [show t = !s by cases s <;> cases t <;> simp_all only [Bool.not_false,Bool.not_true,ne_eq,
    not_true_eq_false]]
  exact ha.disjoint s

theorem joint_resolution (ha : Symmetry K A) (hb : Symmetry K B) (hc : A*B = B*A) :
    Resolution K (joint K A B) := by
  constructor
  · intro i
    exact (ha.spectral_proj _).product (hb.spectral_proj _) (spectral_commute ha hb hc _ _)
  · rintro ⟨s,t⟩ ⟨u,v⟩ h
    change (spectral K A s * spectral K B t) * (spectral K A u * spectral K B v) = 0
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (spectral K B t),
      ← spectral_commute ha hb hc,Matrix.mul_assoc (spectral K A u),← Matrix.mul_assoc]
    by_cases he : s = u
    · have hn : t ≠ v := fun ht => h (Prod.ext he ht)
      rw [disjoint_spectral hb hn,Matrix.mul_zero]
    · rw [disjoint_spectral ha he,Matrix.zero_mul]
  · change event (joint K A B) .snd false + event (joint K A B) .snd true = K
    rw [second_event _ hb,second_event _ hb,spectral_total]

theorem joint_of_answers (h : Resolution K R) :
    joint K (sign R .fst) (sign R .snd) = R := by
  funext i
  obtain ⟨s,t⟩ := i
  rw [h.answer_eq,h.event_eq,h.event_eq]
  rfl

end BoundaryDomains.Reader
