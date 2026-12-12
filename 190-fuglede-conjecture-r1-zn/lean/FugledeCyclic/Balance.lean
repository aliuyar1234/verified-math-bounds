import FugledeCyclic.Children
import FugledeCyclic.Parity

namespace FugledeCyclic
open Finset
variable {N p n m j d k : ℕ} [NeZero N] {A : Finset (ZMod N)}

omit [NeZero N] in
theorem fiber_one (A : Finset (ZMod N)) (b : ZMod N) : fiber A 1 b = A := by
  exact filter_eq_self.mpr fun _ _ => Subsingleton.elim _ _

theorem fiber_counts [NeZero p] (hd : p^j*p ∣ N) (b : ZMod N) :
    ∑ t : ZMod p, (fiber A (p^(j+1)) (child (p^j) b t)).card = (fiber A (p^j) b).card := by
  have hh := fiber_children (A := A) hd (pow_pos (NeZero.pos _) _) b (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  rw [pow_succ]
  exact_mod_cast hh

theorem balance (hp : p.Prime) (he : N = m*p^n) (hm : p.Coprime m)
    (hj : j+1 ∈ pureZeroLevels N p n A)
    {b c : ZMod N} (hbc : red (p^j) b = red (p^j) c) :
    (fiber A (p^(j+1)) b).card = (fiber A (p^(j+1)) c).card := by
  have hu := (mem_Icc.mp (pureZeroLevels_subset p n A hj)).2
  have hn : p^n ∣ N := by rw [he]; exact dvd_mul_left ..
  let x : ZMod N := (↑(N / p^(j+1)) : ZMod N)
  have ho : addOrderOf x = p^(j+1) := order_div ((pow_dvd_pow _ hu).trans hn)
  have hmo : addOrderOf (m • x) = p * p^j := by
    rw [addOrderOf_nsmul,ho,(hm.pow_left _).gcd_eq_one,Nat.div_one,pow_succ']
  have hz : p^n • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (ho.symm ▸ pow_dvd_pow p hu)
  have hh := weighted_child hp he hm (by omega) ((pureZero_iff hn
    (pureZeroLevels_subset p n A hj) ho).mp hj) hmo hbc
  simp only [hz,charPair_zero,sum_const,nsmul_eq_mul,mul_one,← pow_succ'] at hh
  exact_mod_cast hh

theorem balanced_card (hp : p.Prime) (he : N = m*p^n) (hm : p.Coprime m)
    (hj : j+1 ∈ pureZeroLevels N p n A) (b : ZMod N) :
    (fiber A (p^j) b).card = p * (fiber A (p^(j+1)) b).card := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hu := (mem_Icc.mp (pureZeroLevels_subset p n A hj)).2
  have hd : p^j*p ∣ N := by
    rw [← pow_succ,he]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ hu) _
  have hr := (dvd_mul_right ..).trans hd
  rw [← fiber_counts hd]
  have hh (t : ZMod p) := balance hp he hm hj (child_red hr b t)
  simp only [hh,sum_const,card_univ,ZMod.card,smul_eq_mul]

theorem prefix_dvd (hp : p.Prime) (he : N = m*p^n) (hm : p.Coprime m) (hd : d ≤ n)
    (S : Finset ℕ) (hs : S ⊆ pureZeroLevels N p n A) (hu : ∀ i ∈ S, i ≤ d)
    (hk : ∀ b : ZMod N, k ∣ (fiber A (p^d) b).card) : p^S.card * k ∣ A.card := by
  have : NeZero p := ⟨hp.ne_zero⟩
  induction d generalizing S k with
  | zero =>
    have hh : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have := (mem_Icc.mp (pureZeroLevels_subset p n A (hs hi))).1
      have := hu i hi
      omega
    simpa [hh,fiber_one] using hk 0
  | succ d ih =>
    have hd' : p^d*p ∣ N := by
      rw [← pow_succ,he]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ hd) _
    by_cases h : d+1 ∈ S
    · have h' (i) (hi : i ∈ S.erase (d+1)) : i ≤ d := by
        obtain ⟨hne,hi'⟩ := mem_erase.mp hi
        have := hu i hi'
        omega
      have hl (b : ZMod N) : p*k ∣ (fiber A (p^d) b).card := by
        rw [balanced_card hp he hm (hs h)]
        exact Nat.mul_dvd_mul (dvd_refl _) (hk b)
      have hh := ih (by omega) _ ((erase_subset _ _).trans hs) h' hl
      rwa [← mul_assoc,← pow_succ,card_erase_add_one h] at hh
    · apply ih (by omega) S hs
      · intro i hi
        have := hu i hi
        have hh : i ≠ d+1 := by rintro rfl; contradiction
        omega
      · intro b
        rw [← fiber_counts hd']
        exact Finset.dvd_sum fun _ _ => hk _

end FugledeCyclic
