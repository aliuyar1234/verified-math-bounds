import FugledeCyclic.TheoremsAB

namespace FugledeCyclic
open Finset
variable {N M P p n q a m s t : ℕ} [NeZero N] [NeZero M] {A B : Finset (ZMod N)}

theorem keep_collision {J : Finset ℕ} (hj : J ⊆ Icc 1 n) (hn : p^n ∣ N)
    {x y d e : ZMod N} (hd : d.val % p^n ∈ digitSet p n J)
    (he : e.val % p^n ∈ digitSet p n J) (hxy : x+d = y+e) : Keep p n J x y := by
  intro i hi hl
  have hh : x.val + d.val ≡ y.val + e.val [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff]; simpa using hxy
  have hi' := hj hi
  have ht := hh.of_dvd ((pow_dvd_pow p (by obtain ⟨hl,hu⟩ := mem_Icc.mp hi'; omega :
    n-i+1 ≤ n)).trans hn)
  have heq : dig p n i d.val = dig p n i e.val := by
    rw [← dig_mod hi' p d.val,← dig_mod hi' p e.val,
      (mem_digitSet.mp hd).2 i hi,(mem_digitSet.mp he).2 i hi]
  have hde := ((red_eq_iff ..).mp hl).add_left_cancel (ht.of_dvd (pow_dvd_pow _ (Nat.le_succ _)))
  exact (red_eq_iff ..).mpr ((modEq_step hde heq).add_right_cancel ht)

theorem product_count (he : N = P*M) (hc : P.Coprime M) (U : Finset ℕ)
    (hu : ∀ i ∈ U, i < P) (V : Finset (ZMod M)) :
    (univ.filter (fun x : ZMod N => x.val % P ∈ U ∧ red M x ∈ V)).card = U.card*V.card := by
  let D := univ.filter (fun x : ZMod N => x.val % P ∈ U ∧ red M x ∈ V)
  have hmem (x : ZMod N) : x ∈ D ↔ x.val % P ∈ U ∧ red M x ∈ V := by simp [D]
  let f : D → U × V := fun x => (⟨_,((hmem _).mp x.property).1⟩,⟨_,((hmem _).mp x.property).2⟩)
  have hi : Function.Injective f := by
    intro x y heq
    have h₁ : x.val.val ≡ y.val.val [MOD P] := congrArg Subtype.val (congrArg Prod.fst heq)
    have h₂ : red M x.val = red M y.val := congrArg Subtype.val (congrArg Prod.snd heq)
    have hh := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h₁,(red_eq_iff ..).mp h₂⟩
    rw [← he,← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at hh
    exact Subtype.ext hh
  have hs : Function.Surjective f := by
    rintro ⟨⟨u,hu'⟩,⟨v,hv⟩⟩
    let z := Nat.chineseRemainder hc u v.val
    have h₁ : (z.val : ZMod N).val % P = u := by
      rw [ZMod.val_natCast,Nat.mod_mod_of_dvd _ (show P ∣ N from ⟨_,he⟩)]
      exact Eq.trans z.property.1 (Nat.mod_eq_of_lt (hu u hu'))
    have h₂ : red M (z.val : ZMod N) = v := by
      rw [red_cast (show M ∣ N by rw [he]; exact dvd_mul_left ..)]
      exact ((ZMod.natCast_eq_natCast_iff ..).mpr z.property.2).trans (ZMod.natCast_zmod_val _)
    have hz : (z.val : ZMod N) ∈ D := (hmem _).mpr ⟨h₁.symm ▸ hu',h₂.symm ▸ hv⟩
    exact ⟨⟨_,hz⟩,Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)⟩
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)

def prodComp (N p n q a s : ℕ) [NeZero N] (I J : Finset ℕ) :=
  univ.filter fun z : ZMod N =>
    z.val % p^n ∈ digitSet p n I ∧ z.val % q^a ∈ digitSet q a J ∧ s ∣ z.val

def Shape (p n q a s : ℕ) (A B : Finset (ZMod N)) : Prop :=
  A.card = p^(pureZeroLevels N p n B).card * q^(pureZeroLevels N q a B).card * s ∧
  ∀ x ∈ A, ∀ y ∈ A, red s x = red s y →
    Keep p n (pureZeroLevels N p n B) x y → Keep q a (pureZeroLevels N q a B) x y → x = y

theorem prod_card (hp : p.Prime) (hq : q.Prime)
    (he : N = p^n*(q^a*(s*t))) (hpc : p.Coprime (q^a*(s*t))) (hqc : q.Coprime (s*t))
    {I J : Finset ℕ} (hi : I ⊆ Icc 1 n) (hj : J ⊆ Icc 1 a) :
    (prodComp N p n q a s I J).card = p^(n-I.card)*(q^(a-J.card)*t) := by
  let M := q^a*(s*t)
  have : NeZero M := ⟨right_ne_zero_of_mul (he ▸ NeZero.ne N : p^n*M ≠ 0)⟩
  have hs : s ∣ M := dvd_mul_of_dvd_right (dvd_mul_right ..) _
  have hx : prodComp N p n q a s I J = univ.filter (fun z : ZMod N =>
      z.val % p^n ∈ digitSet p n I ∧ red M z ∈ coreComplement M q a s J) := by
    ext z
    simp only [prodComp,mem_filter,mem_core,red,ZMod.val_natCast,
      Nat.mod_mod_of_dvd _ (show q^a ∣ M from dvd_mul_right ..),Nat.dvd_mod_iff hs]
  rw [hx,product_count he (hpc.pow_left n) _ (fun i h => (mem_digitSet.mp h).1),
    digitSet_card hp.pos hi,core_card hq rfl hqc hj]

theorem Shape.tiles (hp : p.Prime) (hq : q.Prime) (he : N = p^n*(q^a*(s*t)))
    (hpc : p.Coprime (q^a*(s*t))) (hqc : q.Coprime (s*t)) (h : Shape p n q a s A B) :
    TilesWith N A (prodComp N p n q a s (pureZeroLevels N p n B) (pureZeroLevels N q a B)) := by
  have hi := pureZeroLevels_subset p n B
  have hj := pureZeroLevels_subset q a B
  apply tilesWith_of_card_inj
  · have hl : (pureZeroLevels N p n B).card ≤ n := by simpa [Nat.card_Icc] using card_le_card hi
    have hl' : (pureZeroLevels N q a B).card ≤ a := by simpa [Nat.card_Icc] using card_le_card hj
    rw [prod_card hp hq he hpc hqc hi hj,h.1]
    refine Eq.trans ?_ he.symm
    let i := (pureZeroLevels N p n B).card
    let j := (pureZeroLevels N q a B).card
    calc
      _ = p^i*p^(n-i)*(q^j*q^(a-j)*(s*t)) := by unfold i j; ac_rfl
      _ = _ := by rw [← pow_add,← pow_add,Nat.add_sub_of_le hl,Nat.add_sub_of_le hl']
  intro x hx y hy d hd e he' hxy
  obtain ⟨hdp,hdq,hds⟩ := (mem_filter.mp hd).2
  obtain ⟨hep,heq,hes⟩ := (mem_filter.mp he').2
  have hh : x.val + d.val ≡ y.val + e.val [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff]; simpa using hxy
  have hs : s ∣ N := by rw [he]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right ..) _) _
  have hde := (Nat.modEq_zero_iff_dvd.mpr hds).trans (Nat.modEq_zero_iff_dvd.mpr hes).symm
  exact h.2 _ hx _ hy ((red_eq_iff ..).mpr (hde.add_right_cancel (hh.of_dvd hs)))
    (keep_collision hi ⟨_,he⟩ hdp hep hxy)
    (keep_collision hj (by rw [he]; exact dvd_mul_of_dvd_right (dvd_mul_right ..) _) hdq heq hxy)

end FugledeCyclic
