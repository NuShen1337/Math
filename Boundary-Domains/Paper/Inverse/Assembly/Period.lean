import Theoretical.Foundations.Tables.DirectSum
import Statement.Inverse.Construction.Definitions

/-! # The least eventual period of a subadditive rank deficit -/

namespace BoundaryDomains

/-- Moving by p cannot increase any entry. Every residue class eventually
reaches its own minimum by well-ordering. -/
theorem period_of_descent {p : ℕ} {f : ℕ → ℕ} (hp : 0 < p)
    (h : ∀ n, f (n+p) ≤ f n) : TailPeriod f p := by
  classical
  have mins (r : Fin p) : ∃ k, ∀ m, f (r.val+k*p) ≤ f (r.val+m*p) := by
    let S := Set.range (fun k => f (r.val+k*p))
    obtain ⟨k,hk⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_,0,rfl⟩)
    exact ⟨k,fun m => hk.le.trans (Nat.sInf_le (show _ ∈ S from ⟨m,rfl⟩))⟩
  choose k hk using mins
  let K := Finset.univ.sup k
  refine ⟨K*p,fun n hn => ?_⟩
  let r : Fin p := ⟨n%p,Nat.mod_lt n hp⟩
  have hle : k r ≤ n / p :=
    (Finset.le_sup (f := k) (Finset.mem_univ r)).trans ((Nat.le_div_iff_mul_le hp).mpr hn)
  have hdec : Antitone (fun m => f (r.val+m*p)) := by
    apply antitone_nat_of_succ_le
    intro m
    simpa only [Nat.succ_mul,Nat.add_assoc] using h (r.val+m*p)
  have hrepr : r.val+n/p*p = n := by
    rw [Nat.mul_comm (n/p)]
    exact Nat.mod_add_div n p
  have hu := (hdec hle).trans (hk r (n/p+1))
  dsimp only at hu
  rw [Nat.succ_mul, ← Nat.add_assoc, hrepr] at hu
  exact le_antisymm (h n) hu

theorem TailPeriod.iterate {f : ℕ → ℕ} {p N : ℕ} (h : ∀ n ≥ N, f (n+p) = f n)
    {n : ℕ} (hn : N ≤ n) (k : ℕ) : f (n+k*p) = f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,h _ (by omega),ih]

theorem TailPeriod.mod {f : ℕ → ℕ} {p q : ℕ} (ha : TailPeriod f p) (hb : TailPeriod f q) :
    TailPeriod f (q%p) := by
  obtain ⟨N,hN⟩ := ha
  obtain ⟨M,hM⟩ := hb
  refine ⟨max N M,fun n hn => ?_⟩
  have h := TailPeriod.iterate hN (n := n+q%p) (by omega) (q/p)
  rw [Nat.add_assoc,Nat.mul_comm (q/p),Nat.mod_add_div,hM n (by omega)] at h
  exact h.symm

/-- A least positive eventual period divides every other eventual period.
If there is one full order and f is subadditive, this period divides every
full order and eventually characterizes them. -/
theorem period_of_subadditive {f : ℕ → ℕ} (h : ∀ i j, f (i+j) ≤ f i + f j)
    (hzero : f 0 = 0) (hex : ∃ p, 0 < p ∧ f p = 0) :
    ∃ g : ℕ, 0 < g ∧ TailPeriod f g ∧ (∀ p, TailPeriod f p → g ∣ p) ∧
      (∀ p, f p = 0 → g ∣ p) ∧ ∃ N, ∀ n ≥ N, f n = 0 ↔ g ∣ n := by
  classical
  have hgood (p : ℕ) (hp : 0 < p) (hz : f p = 0) : TailPeriod f p :=
    period_of_descent hp fun n => by simpa [hz] using h n p
  obtain ⟨p,hp,hz⟩ := hex
  have ex : ∃ q, 0 < q ∧ TailPeriod f q := ⟨p,hp,hgood p hp hz⟩
  let g := Nat.find ex
  have gg : 0 < g ∧ TailPeriod f g := Nat.find_spec ex
  have div (q : ℕ) (hq : TailPeriod f q) : g ∣ q := by
    apply Nat.dvd_of_mod_eq_zero
    by_contra hn
    exact (Nat.mod_lt q gg.1).not_ge
      (Nat.find_min' ex ⟨Nat.pos_of_ne_zero hn,gg.2.mod hq⟩)
  have allzero (q : ℕ) (hq : f q = 0) : g ∣ q := by
    rcases Nat.eq_zero_or_pos q with rfl|hpos
    · exact dvd_zero _
    · exact div q (hgood q hpos hq)
  have full (k : ℕ) : f (k*p) = 0 := by
    induction k with
    | zero => simpa using hzero
    | succ k ih =>
      rw [Nat.succ_mul]
      have ht := h (k*p) p
      omega
  refine ⟨g,gg.1,gg.2,div,allzero,?_⟩
  obtain ⟨N,hN⟩ := gg.2
  refine ⟨N,fun n hn => ⟨allzero n,?_⟩⟩
  rintro ⟨l,rfl⟩
  have hi := TailPeriod.iterate hN hn (l*(p-1))
  have hid : g*l + l*(p-1)*g = (g*l)*p := by
    have h1 : p-1+1 = p := by omega
    calc
      _ = (g*l)*(p-1+1) := by ring
      _ = _ := by rw [h1]
  rw [hid,full] at hi
  exact hi.symm

noncomputable section
variable {V : Type*} [Fintype V] {E : V → V → Prop} {F : Coeff} {z : ℝ} {q : ℕ}

theorem deficit_subadditive (F : Coeff) (E : V → V → Prop) (hz : 0 ≤ z) (q d m : ℕ) :
    deficit F E z q (d+m) ≤ deficit F E z q d + deficit F E z q m := by
  unfold deficit
  rw [Nat.mul_add]
  have h := peakRank_superadditive F E hz d m
  omega

theorem deficit_zero_iff (hz : 0 ≤ z) {d : ℕ} (hd : 0 < d) :
    deficit F E z q d = 0 ↔ Reaches F E z q d := by
  rw [deficit, Nat.sub_eq_zero_iff_le, reaches_iff hd hz,
    optimum_eq_peakRank _ _ _ hz, le_div_iff₀ (by positivity : 0 < (d : ℝ))]
  norm_cast

theorem deficit_period (hz : 0 ≤ z) (ex : ∃ d, Reaches F E z q d) :
    ∃ g : ℕ, 0 < g ∧ TailPeriod (deficit F E z q) g ∧
      (∀ p, TailPeriod (deficit F E z q) p → g ∣ p) ∧
      (∀ d, Reaches F E z q d → g ∣ d) ∧
      ∃ N, ∀ d ≥ N, Reaches F E z q d ↔ g ∣ d := by
  obtain ⟨d,hd⟩ := ex
  obtain ⟨g,hg,hp,hdv,hzv,N,ht⟩ := period_of_subadditive
    (deficit_subadditive F E hz q) (by simp [deficit])
    ⟨d,hd.1,(deficit_zero_iff hz hd.1).mpr hd⟩
  exact ⟨g,hg,hp,hdv,fun m h => hzv m ((deficit_zero_iff hz h.1).mpr h),
    N+1,fun m hm => (deficit_zero_iff hz (by omega : 0 < m)).symm.trans (ht m (by omega))⟩

end
end BoundaryDomains
