module

public import HerzogSchonheim.ThetaValues

/-! # Reducing smooth divisors to the five short lists -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical
variable {d n : ℕ}

def Smooth235 (d : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ d → p = 2 ∨ p = 3 ∨ p = 5

private theorem shrink {r t : ℕ} (ht : 1 < t) (ht' : t ≤ 12) (hs : Smooth235 d)
    (hd : t ≤ d) (hr : r ∣ d) (hr' : r ≤ 15) :
    ∃ k ∈ Icc t 60, k ∣ d ∧ r ∣ k ∧ k ∣ 30^8 := by
  let S := (range (d+1)).filter fun k => k ∣ d ∧ t ≤ k ∧ r ∣ k
  have hn : S.Nonempty := ⟨d,mem_filter.mpr ⟨mem_range.mpr (by omega),dvd_rfl,hd,hr⟩⟩
  let k := S.min' hn
  obtain ⟨hk,hkd,htk,hrk⟩ := mem_filter.mp (show k ∈ S from min'_mem S hn)
  have hu : k ≤ 60 := by
    by_contra! h
    obtain ⟨u,hu⟩ := hrk
    obtain ⟨q,hq,v,hv⟩ := Nat.exists_prime_and_dvd (show u ≠ 1 by
      intro he;rw [he,mul_one] at hu;omega)
    have he : k = q * (r*v) := by rw [hu,hv,mul_left_comm]
    have hq' := hs q hq ((dvd_of_mul_right_eq _ he.symm).trans hkd)
    have ha := Nat.mul_le_mul_right (r*v) (show q ≤ 5 by omega)
    have hb := Nat.mul_le_mul_right (r*v) hq.two_le
    rw [← he] at ha hb
    have hc : r*v ∣ d := (dvd_of_mul_left_eq _ he.symm).trans hkd
    have hh := Nat.le_of_dvd (show 0 < d by omega) hc
    have hv' : r*v ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),hc,by omega,dvd_mul_right _ _⟩
    have : k ≤ r*v := min'_le _ _ hv'
    omega
  have test : ∀ a ∈ Icc 1 60, (∀ p ∈ Icc 2 60, Nat.Prime p → p ∣ a →
      p = 2 ∨ p = 3 ∨ p = 5) → a ∣ 30^8 := by decide +kernel
  exact ⟨k,mem_Icc.mpr ⟨htk,hu⟩,hkd,hrk,test _ (mem_Icc.mpr ⟨by omega,hu⟩)
    (fun p _ hp h => hs p hp (h.trans hkd))⟩

theorem Smooth235.high (hs : Smooth235 d) (hd : 8 ≤ d) :
    ∃ a ∈ highList, a ∣ d := by
  obtain ⟨k,hk,hkd,_,hk'⟩ := shrink (by decide : 1 < 8) (by decide) hs hd (one_dvd _) (by decide)
  have test : ∀ k ∈ Icc 8 60, k ∣ 30^8 → ∃ a ∈ highList, a ∣ k := by decide +kernel
  obtain ⟨a,ha,h⟩ := test k hk hk'
  exact ⟨a,ha,h.trans hkd⟩

def rows : List (List ℕ × List ℕ) :=
  [([2],[12,16,18,20]),([3],[12,15,18,27]),([5],[15,20,25]),([6,10,15],[12,15,18,20])]

private theorem rows_table : ∀ R ∈ rows, R.2 ∈ lowLists ∧ ∀ r ∈ R.1, r ≤ 15 ∧
    ∀ k ∈ Icc 12 60, r ∣ k → k ∣ 30^8 → ∃ a ∈ R.2, a ∣ 2*k ∧ moved false a ≤ moved false k := by
  decide +kernel

theorem Smooth235.low {R : List ℕ × List ℕ} (hR : R ∈ rows) (hs : Smooth235 d)
    (hd : 12 ≤ d) (hr : ∃ r ∈ R.1, r ∣ d) (n : ℕ) : ∃ a ∈ R.2, Implies (theta n) d a := by
  obtain ⟨r,hr,hrd⟩ := hr
  obtain ⟨hr',hh⟩ := (rows_table R hR).2 r hr
  obtain ⟨k,hk,hkd,hrk,hk'⟩ := shrink (by decide : 1 < 12) le_rfl hs hd hrd hr'
  obtain ⟨a,ha,h1,h2⟩ := hh _ hk hrk hk'
  have hp : 0 < k := lt_of_lt_of_le (by decide : 0 < 12) (mem_Icc.mp hk).1
  exact ⟨a,ha,fun x h => theta_implies n hp h1 h2 x (pass_dvd hp (by omega) hkd x h)⟩

theorem choose_row {D : Finset ℕ}
    (hpair : ∀ a ∈ D, ∀ b ∈ D, ¬a.Coprime b) :
    ∃ R ∈ rows, R.2 ∈ lowLists ∧ ∀ d ∈ D, Smooth235 d → ∃ r ∈ R.1, r ∣ d := by
  by_cases h2 : ∀ d ∈ D, 2 ∣ d
  · exact ⟨([2],[12,16,18,20]),by decide,by decide,fun d h _ => ⟨2,by decide,h2 d h⟩⟩
  by_cases h3 : ∀ d ∈ D, 3 ∣ d
  · exact ⟨([3],[12,15,18,27]),by decide,by decide,fun d h _ => ⟨3,by decide,h3 d h⟩⟩
  by_cases h5 : ∀ d ∈ D, 5 ∣ d
  · exact ⟨([5],[15,20,25]),by decide,by decide,fun d h _ => ⟨5,by decide,h5 d h⟩⟩
  push Not at h2 h3 h5
  obtain ⟨x,hx,hx'⟩ := h2
  obtain ⟨y,hy,hy'⟩ := h3
  obtain ⟨z,hz,hz'⟩ := h5
  refine ⟨([6,10,15],[12,15,18,20]),by decide,by decide,?_⟩
  intro d hd hs
  obtain ⟨p,hp,hpd,hpx⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hpair _ hd _ hx)
  obtain ⟨q,hq,hqd,hqy⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hpair _ hd _ hy)
  obtain ⟨r,hr,hrd,hrz⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hpair _ hd _ hz)
  have a : 3 ∣ d ∨ 5 ∣ d := by rcases hs _ hp hpd with rfl | rfl | rfl <;> omega
  have b : 2 ∣ d ∨ 5 ∣ d := by rcases hs _ hq hqd with rfl | rfl | rfl <;> omega
  have c : 2 ∣ d ∨ 3 ∣ d := by rcases hs _ hr hrd with rfl | rfl | rfl <;> omega
  change ∃ t ∈ [6,10,15], t ∣ d
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left]
  omega

end HerzogSchonheim.Exponents
