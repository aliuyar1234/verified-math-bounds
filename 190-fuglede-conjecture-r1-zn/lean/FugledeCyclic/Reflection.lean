import FugledeCyclic.CutRank

namespace FugledeCyclic
open Finset
variable {N p n m j : ℕ} [NeZero N] {A B : Finset (ZMod N)}

def LastLevel (N p n j : ℕ) (B : Finset (ZMod N)) : Prop :=
  j ∈ pureZeroLevels N p n B ∧ ∀ i ∈ pureZeroLevels N p n B, i ≤ j

theorem no_extra (hp : p.Prime) {k v : ℕ} (hk : k ≠ 0) (hv : v = padicValNat p k) :
    ¬p^(v+1) ∣ k := by
  rw [Nat.pow_dvd_iff_le_padicValNat hp.ne_one hk]
  omega

theorem last_cut_bound (hp : p.Prime) (he : N = m*p^n) (hm : p.Coprime m)
    (h : IsSpectralPair N A B) (hj : LastLevel N p n j B)
    (hv : (pureZeroLevels N p n B).card = padicValNat p B.card) :
    ∀ i ∈ pureZeroLevels N p n A, n-j < i := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp (pureZeroLevels_subset p n B hj.1)
  let v := (pureZeroLevels N p n B).card
  have hb : ∃ b : ZMod N, ¬p ∣ (fiber B (p^j) b).card := by
    by_contra! hh
    have hh' := prefix_dvd hp he hm hu _ (Subset.refl _) hj.2 hh
    rw [← pow_succ] at hh'
    exact no_extra hp (card_pos.mpr h.symm.1).ne' hv hh'
  obtain ⟨b,hb⟩ := hb
  have hdiv (a : ZMod N) : p^v ∣ (fiber A (p^(n-j)) a).card := by
    apply ((hp.coprime_iff_not_dvd.mpr hb).pow_left v).dvd_of_dvd_mul_right
    apply dvd_trans (show p^v ∣ A.card by unfold v; rw [h.2.1,hv]; exact pow_padicValNat_dvd)
    exact cut_dvd hp he hm (by omega) hu h.symm b a
  intro i hi
  by_contra! hi'
  have hab := prefix_dvd hp he hm (Nat.sub_le n j) {i} (singleton_subset_iff.mpr hi)
    (by simpa using hi') hdiv
  rw [card_singleton,pow_one,← pow_succ'] at hab
  exact no_extra hp (card_pos.mpr h.1).ne' (by rw [h.2.1]; exact hv) hab

theorem last_column_inj (hp : p.Prime) (he : N = m*p^n) (hm : p.Coprime m)
    (h : IsSpectralPair N A B) (hj : LastLevel N p n j B)
    (hv : (pureZeroLevels N p n B).card = padicValNat p B.card)
    (b : ZMod N) : Set.InjOn (red (N := N) m) ↑(fiber B (p^j) b) := by
  intro x hx y hy hxy
  obtain ⟨hx',hx''⟩ := mem_filter.mp hx
  obtain ⟨hy',hy''⟩ := mem_filter.mp hy
  by_contra hn
  obtain ⟨i,hi,ho⟩ := h.symm.sameFiber hp (he.trans (mul_comm ..)) hx' hy' hn
    ((red_eq_iff ..).mp hxy)
  have hl := last_cut_bound hp he hm h hj hv i hi
  have hu := (mem_Icc.mp (pureZeroLevels_subset p n A hi)).2
  have hd := diff_digit hp (he.trans (mul_comm ..)) hm (pureZeroLevels_subset p n A hi) ho
  have hh := ((red_eq_iff ..).mp (hx''.trans hy''.symm)).of_dvd
    (pow_dvd_pow p (by omega : n-i+1 ≤ j))
  rw [pow_succ] at hh
  apply hd
  unfold dig
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self y.val]
  exact congrArg (· / p^(n-i)) hh

theorem last_row_mult (hp : p.Prime) (he : N = m*p^n) (hm : p.Coprime m)
    (h : IsSpectralPair N A B) (hj : LastLevel N p n j B)
    (a : ZMod N) (x : ZMod m) :
    ((fiber A (p^(n-j+1)) a).filter (fun z => red m z = x)).card ≤
      p^((pureZeroLevels N p n B).card-1) := by
  let S := (pureZeroLevels N p n B).erase j
  let U := (fiber A (p^(n-j+1)) a).filter (fun z => red m z = x)
  let f := fun z : U => digitCode hp.pos n S z.val.val
  have hi : Function.Injective f := by
    intro u v heq
    apply Subtype.ext
    obtain ⟨hu,hu'⟩ := mem_filter.mp u.property
    obtain ⟨hv,hv'⟩ := mem_filter.mp v.property
    obtain ⟨hu,hu''⟩ := mem_filter.mp hu
    obtain ⟨hv,hv''⟩ := mem_filter.mp hv
    by_contra hn
    obtain ⟨i,hi,ho⟩ := h.sameFiber hp (he.trans (mul_comm ..)) hu hv hn
      ((red_eq_iff ..).mp (hu'.trans hv'.symm))
    apply diff_digit hp (he.trans (mul_comm ..)) hm (pureZeroLevels_subset p n B hi) ho
    by_cases hij : i = j
    · subst i
      have hh := (red_eq_iff ..).mp (hu''.trans hv''.symm)
      rw [pow_succ] at hh
      unfold dig
      rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self v.val.val]
      exact congrArg (· / p^(n-j)) hh
    · exact congrArg Fin.val (congrFun heq ⟨i,mem_erase.mpr ⟨hij,hi⟩⟩)
  have ht := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe] at ht
  simpa [U,S,card_erase_of_mem hj.1] using ht

end FugledeCyclic
