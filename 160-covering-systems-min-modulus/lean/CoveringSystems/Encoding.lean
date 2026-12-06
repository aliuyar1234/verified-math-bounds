import CoveringSystems.CoverComparison
import CoveringSystems.PrimeIndex

namespace CoveringSystems.Pattern
open PrimeStage PrimeIndex

def modulus : {bs : List PrimeStage} → Pattern bs → Nat
  | b::_, .here e _ => b.prime^(e.val+1)
  | b::_, .later e _ c => b.prime^e.val*c.modulus

private theorem factorization (m : Nat) (hm : 1 ≤ m) : ∃ fs : List Nat, fs.prod = m ∧ fs.length < m ∧
    ∀ q ∈ fs, IsPrime q ∧ q ≤ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h1 : m = 1
    · exact ⟨[],by simp [h1],by simp [h1],by simp⟩
    by_cases hp : IsPrime m
    · exact ⟨[m],by simp,by simp; omega,by simpa using hp⟩
    have he : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
      apply Classical.byContradiction
      intro h
      apply hp
      exact ⟨by omega, fun d hd => Classical.or_iff_not_imp_left.mpr (fun hn =>
        Classical.byContradiction (fun hne => h ⟨d,hd,hn,hne⟩))⟩
    obtain ⟨d,hd,hd1,hdm⟩ := he
    have hdl := Nat.le_of_dvd hm hd
    obtain ⟨t,ht⟩ := hd
    have hd0 : 0 < d := by by_cases d=0 <;> simp_all <;> omega
    have ht0 : 0 < t := by by_cases t=0 <;> simp_all <;> omega
    have ht1 : t ≠ 1 := by intro h; simp_all
    have htL := Nat.le_of_dvd hm (show t ∣ m from ht ▸ Nat.dvd_mul_left ..)
    have hsmall : t < m := by
      have := Nat.mul_le_mul_right t (show 2 ≤ d by omega); omega
    obtain ⟨f,hf1,hf2,hfp⟩ := ih d (by omega) hd0
    obtain ⟨g,hg1,hg2,hgp⟩ := ih t hsmall ht0
    refine ⟨f++g,by simp [hf1,hg1,ht],?_,?_⟩
    · have hsum : d+t ≤ d*t := by
        obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 2 ≤ d by omega)
        obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
        rw [hi,hj]; grind only
      rw [List.length_append]; omega
    · intro q hq; rcases List.mem_append.mp hq with h | h
      · exact ⟨(hfp q h).1,Nat.le_trans (hfp q h).2 hdl⟩
      · exact ⟨(hgp q h).1,Nat.le_trans (hgp q h).2 htL⟩

private theorem split_prod (p : Nat) (fs : List Nat) :
    fs.prod = p^(fs.count p) * (fs.filter (· != p)).prod := by
  induction fs with
  | nil => simp
  | cons q qs ih =>
    by_cases h : q=p
    · subst q; simp [Nat.pow_succ, ih, Nat.mul_comm, Nat.mul_assoc]
    · simp [h, ih, Nat.mul_left_comm]

private theorem encode_factors {bs : List PrimeStage} (fs : List Nat) (hne : fs ≠ [])
    (support : ∀ q ∈ fs, q ∈ bs.map prime) (depth : ∀ b ∈ bs, fs.length ≤ b.depth+1) (r : Int) :
    ∃ c : Pattern bs, c.modulus = fs.prod ∧ ∀ n : Int, (fs.prod : Int) ∣ n-r → c.holds n := by
  induction bs generalizing fs with
  | nil => cases fs with
    | nil => contradiction
    | cons q qs => have := support q (by simp); simp at this
  | cons b bs ih =>
    let p := b.prime
    let e := fs.count p
    let rem := fs.filter (· != p)
    have heq : fs.prod = p^e*rem.prod := split_prod p fs
    have he : e ≤ b.depth+1 := Nat.le_trans List.count_le_length (depth b (by simp))
    by_cases hr : rem = []
    · have ep : 0 < e := by
        cases fs with
        | nil => contradiction
        | cons q qs =>
          by_cases h : q=p
          · subst q; simp [e]
          · simp [rem,h] at hr
      let E : Fin (b.depth+1) := ⟨e-1, by omega⟩
      have hE : E.val+1=e := by dsimp [E]; omega
      have hm : fs.prod=p^(E.val+1) := by simpa [hE,hr] using heq
      exact ⟨.here E r, hm.symm, fun n h => by simpa [holds,hm,p] using h⟩
    · have hs : ∀ q ∈ rem, q ∈ bs.map prime := by
        intro q hq
        have ⟨h0,h1⟩ := List.mem_filter.mp hq
        have hz := support q h0
        have hn : q ≠ b.prime := by simpa [p] using h1
        simpa [hn] using hz
      obtain ⟨c,hc,hh⟩ := ih rem hr hs (fun b' hb' => Nat.le_trans (List.length_filter_le ..) (depth b' (by simp [hb'])))
      let E : Fin (b.depth+2) := ⟨e,by omega⟩
      refine ⟨.later E r c,?_,?_⟩
      · change p^e*c.modulus = fs.prod; rw [hc,heq]
      · intro n hn
        have hd : (p^e : Nat) ∣ fs.prod := heq ▸ Nat.dvd_mul_right ..
        have ht : rem.prod ∣ fs.prod := heq ▸ Nat.dvd_mul_left ..
        exact ⟨Int.dvd_trans (Int.ofNat_dvd.mpr hd) hn, hh n (Int.dvd_trans (Int.ofNat_dvd.mpr ht) hn)⟩

/-- Any integer congruence can be split among a prime schedule containing its prime factors. -/
theorem encode_modulus {bs : List PrimeStage} (m : Nat) (r : Int) (hm : 1 < m)
    (support : ∀ q, IsPrime q → q ≤ m → q ∈ bs.map prime)
    (depth : ∀ b ∈ bs, m ≤ b.depth+1) :
    ∃ c : Pattern bs, c.modulus = m ∧ ∀ n : Int, (m : Int) ∣ n-r → c.holds n := by
  obtain ⟨fs,hp,hl,hs⟩ := factorization m (by omega)
  have hn : fs ≠ [] := by intro he; simp [he] at hp; omega
  obtain ⟨c,hc,hh⟩ := encode_factors fs hn (fun q hq => support q (hs q hq).1 (hs q hq).2)
    (fun b hb => Nat.le_trans (Nat.le_of_lt hl) (depth b hb)) r
  exact ⟨c,hc.trans hp, by simpa [hp] using hh⟩

end CoveringSystems.Pattern
