import Paper.Inverse.Assembly.Sum
import Theoretical.Foundations.Tables.Edge

/-! # Aligning the absolute targets of two connected examples -/

noncomputable section
namespace BoundaryDomains

open scoped Matrix Matrix.Norms.L2Operator ENat

variable {V : Type*} {d k : ℕ} {z τ : ℝ} {F : Coeff}

variable {G : SimpleGraph V} {r : V}

theorem Fits.addLeaves {P : Table V d} (h : Fits F G.Adj z P)
    (hz : 0 ≤ z) (r : V) (k : ℕ) :
    Fits F (attachStar G r k).Adj z (BoundaryDomains.addLeaves k P) := by
  constructor
  · rintro (a|(_|a))
    · exact h.proj a
    · exact projection_zero _
    · exact projection_one _
  · rintro (a|(_|a)) i j
    · exact h.coeff _ _ _
    · exact F.zero
    · exact admits_one_matrix _ i j
  · rintro (a|(_|a)) (b|(_|b)) e
    · exact h.edge a b e
    all_goals simp [attachStar,BoundaryDomains.addLeaves] at e ⊢ <;> exact hz

variable [Fintype V]

theorem addLeaves_score (k : ℕ) (P : Table V d) (hd : 0 < d) :
    score (addLeaves k P) = score P + k := by
  have h : (d : ℝ) ≠ 0 := by positivity
  rw [score_sum]
  congr 1
  simp [addLeaves,score,totalRank,Fintype.sum_option,h]

theorem star_upper {P : Table (V ⊕ Option (Fin k)) d} (hk : 0 < k)
    (h : Fits F (attachStar G r k).Adj z P) (hz : z < 1) (hd : 0 < d) :
    Fits F G.Adj z (fun v => P (.inl v)) ∧
    score P ≤ score (fun v => P (.inl v)) + k := by
  refine ⟨⟨fun _ => h.proj _,fun _ => h.coeff _,fun u v e => h.edge (.inl u) (.inl v) e⟩,?_⟩
  rw [score_sum]
  apply add_le_add le_rfl
  let c := (P (.inr none)).rank
  let a (i : Fin k) := (P (.inr (some i))).rank
  have he (i : Fin k) : c + a i ≤ d :=
    h.edge_rank (u := .inr none) (v := .inr (some i)) (by simp [attachStar]) hz
  have ht : k*c + ∑ i, a i ≤ k*d := by
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin,smul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => he i)
  have hc : c ≤ k*c := by simpa using Nat.mul_le_mul_right c hk
  have hl : totalRank (fun v => P (.inr v)) ≤ k*d := by
    rw [totalRank,Fintype.sum_option]
    exact (Nat.add_le_add_right hc _).trans ht
  exact (div_le_iff₀ (by positivity : 0 < (d : ℝ))).mpr (by exact_mod_cast hl)

theorem star_reaches (F : Coeff) (G : SimpleGraph V) (r : V) (hk : 0 < k)
    (hz : 0 ≤ z) (ht : z < 1) (d : ℕ) (τ : ℝ) :
    Reaches F (attachStar G r k).Adj z (τ+k) d ↔ Reaches F G.Adj z τ d := by
  constructor
  · rintro ⟨hd,P,hp,hs⟩
    obtain ⟨hl,hu⟩ := star_upper hk hp ht hd
    exact ⟨hd,_,hl,le_of_add_le_add_right (hs.trans hu)⟩
  · rintro ⟨hd,P,hp,hs⟩
    exact ⟨hd,_,hp.addLeaves hz r k,by rw [addLeaves_score _ _ hd]; exact add_le_add hs le_rfl⟩

theorem star_cost (F : Coeff) (G : SimpleGraph V) (r : V) (hk : 0 < k)
    (hz : 0 ≤ z) (ht : z < 1) (τ : ℝ) :
    cost F (attachStar G r k).Adj z (τ+k) = cost F G.Adj z τ := by
  have e : Reaches F (attachStar G r k).Adj z (τ+k) = Reaches F G.Adj z τ :=
    funext fun d => propext (star_reaches F G r hk hz ht d τ)
  classical
  exact congrArg (fun f : ℕ → Prop => if h : ∃ d, f d then (Nat.find h : ℕ∞) else ⊤) e

end BoundaryDomains
