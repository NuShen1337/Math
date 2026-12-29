import Statement.Foundations.GameCoding.LiteratureGames
import Theoretical.Foundations.GameLoss.LossControl

/-! # Compatible deterministic answers initialize the compression estimate -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

open Reader Bounds

theorem measurement_loss (G : Arena m n) {M : Strategy m n d}
    (hd : 0 < d) (hm : Measurement M) : G.loss M ≤ 1 := by
  apply G.average_le
  intro x y _
  rw [Arena.lossAt,div_le_iff₀ (by positivity : 0 < (d:ℝ)),one_mul]
  have hs (a b : Fin n) : G.cost M x y a b ≤ pair (M x a) (M y b) := by
    rw [Arena.cost]
    split
    · exact (pair_as_trace ((hm.clique x).proj a) _).ge
    · exact overlap_nonneg ((hm.clique x).proj a) ((hm.clique y).proj b)
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hs a b).trans ?_
  simp only [← pair_sum,hm.full,Bounds.pair_comm _ 1]
  rw [pair_unit (projection_one _),Matrix.rank_one,Fintype.card_fin]

theorem oracularPlay.restrict {t : ℝ} (h : oracularPlay G t) : plays G t := by
  obtain ⟨d,hd,M,hm,hc,hl⟩ := h
  exact ⟨d,hd,M,hm,fun x y a b hab => hc x y ⟨a,b,hab.2⟩ a b,hl⟩

theorem oracularPlay.mono {r s : ℝ} (h : oracularPlay G r) (hrs : r ≤ s) :
    oracularPlay G s := by
  obtain ⟨d,hd,M,hm,hc,hl⟩ := h
  exact ⟨d,hd,M,hm,hc,hl.trans hrs⟩

theorem oracularPlay.one (G : Arena m n) : oracularPlay G 1 := by
  let i : Fin n := ⟨0,G.answers⟩
  let T : Table (Fin n) 1 := fun a => if a = i then 1 else 0
  have ht : Clique T := by
    constructor
    · intro a
      unfold T
      split
      · exact projection_one _
      · exact projection_zero _
    · intro a b h
      unfold T
      split <;> split
      · exact (h (by subst a b; rfl)).elim
      all_goals simp
  let M : Strategy m n 1 := fun _ => T
  have hm : Measurement M := ⟨fun _ => ht,fun _ => by simp [M,T]⟩
  refine ⟨1,one_pos,M,hm,?_,measurement_loss G one_pos hm⟩
  intro x y _ a b
  change T a*T b = T b*T a
  unfold T
  split <;> simp

theorem plays_one (G : Arena m n) : plays G 1 :=
  (oracularPlay.one G).restrict

theorem plays_mono {r s : ℝ} (h : plays G r) (hrs : r ≤ s) : plays G s := by
  obtain ⟨d,hd,M,hm,hc,hl⟩ := h
  exact ⟨d,hd,M,hm,hc,hl.trans hrs⟩

end BoundaryDomains.Effective
