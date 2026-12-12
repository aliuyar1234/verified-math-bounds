import FugledeCyclic.ProjectionSum

namespace FugledeCyclic
open Finset
variable {N s a p n m j v : ℕ} [NeZero N] [NeZero s] {A B : Finset (ZMod N)}

theorem pairRows (hp : p.Prime) (hp2 : 2 < p)
    (he : N = m*p^n) (hm : p.Coprime m) (he' : m = s*2^a)
    (hs : ¬2 ∣ s) (ha : 0 < a) (hlt : 2^a < p)
    (hk : A.card = p^v*s) (h : IsSpectralPair N A B) : PairRows N m s A B := by
  have : NeZero m := ⟨left_ne_zero_of_mul (he ▸ NeZero.ne N : m*p^n ≠ 0)⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hN : N = p^n*s*2^a := by rw [he,he']; ac_rfl
  have hs' : s ∣ m := ⟨_,he'⟩
  have hc := hm.of_dvd_right hs'
  have hsc := (Nat.prime_two.coprime_iff_not_dvd.mpr hs).symm.pow_right a
  have hps : p.Coprime (s*2^a) := he' ▸ hm
  have hb : m < p*s := by rw [he',mul_comm p s]; exact Nat.mul_lt_mul_of_pos_left hlt (NeZero.pos _)
  have ht : 2^padicValNat 2 (2^a) < p := by rw [padicValNat_base_pow (by decide : 1<2)]; exact hlt
  induction v generalizing A B with
  | zero =>
    rw [pow_zero,one_mul] at hk
    exact pairRows_zero hp hp2 he hm he' hs ha hk h
  | succ v ih =>
    have hkB := h.2.1.symm.trans hk
    have hv := level_count_small hp he hm hc hb hkB h
    obtain ⟨j,hj⟩ := last_exists hv
    have hval : (pureZeroLevels N p n B).card = padicValNat p B.card := by
      rw [hv,hkB,valuation_mul_pow hp hc (NeZero.ne _)]
    have hbound : p^((pureZeroLevels N p n B).card-1)*m < A.card := by
      rw [hv,Nat.add_sub_cancel,hk,pow_succ,mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hb (pow_pos hp.pos _)
    have hpair := erasure hp hp2 he hm h hj hval hbound
    have hks (g) : (layer B p j g).card = p^v*s := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [layer_card hp he hm hj.1 g,hkB,pow_succ',mul_assoc]
    have hn := (mem_Icc.mp (pureZeroLevels_subset p n B hj.1)).2
    have hd : p^(j+1) ∣ N := by rw [he]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ hn) _
    intro x hx y hy hne
    by_cases hmatch : addOrderOf (m • (x-y)) = p^(j+1)
    · apply layer_cancel hp hd _ hmatch
      let f : ZMod (p^(n-(j+1))) → ZMod p := fun _ => 0
      intro g g'
      rw [uniform_mask hp hN hps hsc ht (hks g) (hpair f g).symm,
        uniform_mask hp hN hps hsc ht (hks g') (hpair f g').symm]
    · have hkeep : red (p^(n-(j+1))) x = red (p^(n-(j+1))) y →
          red (p^(n-(j+1)+1)) x = red (p^(n-(j+1)+1)) y := by
        intro heq
        have h₁ := (block_iff hp he hn x y).mpr heq
        obtain ⟨i,hi,ho⟩ := (Nat.dvd_prime_pow hp).mp
          (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h₁)
        have hne' : i ≠ j+1 := fun e => hmatch (by rwa [e] at ho)
        rw [show n-(j+1)+1 = n-j by omega,← block_iff hp he (show j ≤ n by omega),
          ← addOrderOf_dvd_iff_nsmul_eq_zero,ho]
        exact pow_dvd_pow _ (by omega)
      obtain ⟨f,hxf,hyf⟩ := choose_layer hx hy hkeep
      let g : ZMod (p^j) → ZMod p := fun _ => 0
      rw [← layers_sum B g]
      apply sum_eq_zero
      intro t _
      let g' := fun z => g z+t
      exact ih ((hpair f g').2.1.trans (hks g')) (hpair f g') x hxf y hyf hne

end FugledeCyclic
