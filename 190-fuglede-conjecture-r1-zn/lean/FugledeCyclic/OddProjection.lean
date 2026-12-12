import FugledeCyclic.Children
import FugledeCyclic.NestedGram
import FugledeCyclic.Squarefree

namespace FugledeCyclic
open Finset
variable {N p n m j : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem piece_zero (hp : p.Prime) (hp2 : 2 < p)
    (he : N = m*p^n) (hm : p.Coprime m) (hj : j < n)
    (h : IsSpectralPair N A B) (hk : ¬p ∣ B.card) (b : ZMod N)
    (x y : B) (hxy : p^j • (m • (x.val-y.val)) ≠ 0) :
    piece A p n m (j+1) b (x.val-y.val) = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let u := fun z : B => p^j • (m • z.val)
  let S := fun x y : B => piece A p n m j b (x.val-y.val)
  let Q := fun (t : ZMod p) (x y : B) => piece A p n m (j+1) (child (p^j) b t) (x.val-y.val)
  have heq (x y : B) : u x = u y ↔ p^j • (m • (x.val-y.val)) = 0 := by
    rw [smul_sub,smul_sub,sub_eq_zero]
  have hmem (i l : B) : Q 0 i l ∈ charRing N := by
    unfold Q piece
    split
    · exact Subalgebra.sum_mem _ (fun a _ => char_mem _ _)
    · exact zero_mem _
  have hn : 0 < n := by omega
  have hsq (t : ZMod p) (i l : B) : ∑ a, Q t i a * Q t a l = (B.card : ℂ) * Q t i l := by
    simpa only [Q,max_self] using piece_mul hp he hm hn h (child (p^j) b t) (j+1) (j+1) i l
  have hoff (t : ZMod p) (i l : B) (h' : u i ≠ u l) : Q t i l = Q 0 i l := by
    have hh := mt (heq i l).mpr h'
    have hne : i.val ≠ l.val := by intro hl; simp [hl] at hh
    simp only [Q,child_zero]
    exact piece_off hp he hm hj b _ hh (h.2.2 _ i.property _ l.property hne) t
  have hdiag (i l : B) (h' : u i = u l) : ∑ t, Q t i l = S i l :=
    piece_diag he hp hj b _ ((heq i l).mp h')
  have hs (i l : B) (h' : u i ≠ u l) : S i l = 0 := by
    simp only [S,piece,mt (heq i l).mpr h',↓reduceIte]
  have hL (i l : B) : ∑ a, S i a * Q 0 a l = (B.card : ℂ) * Q 0 i l := by
    simpa only [S,Q,child_zero,max_eq_right (Nat.le_succ j)] using
      piece_mul hp he hm hn h b j (j+1) i l
  have hR (i l : B) : ∑ a, Q 0 i a * S a l = (B.card : ℂ) * Q 0 i l := by
    simpa only [S,Q,child_zero,max_eq_left (Nat.le_succ j)] using
      piece_mul hp he hm hn h b (j+1) j i l
  have hz := nested_elimination hp hp2 hk u Q S hmem hsq hoff hdiag hs hL hR 0 x y
    (mt (heq x y).mp hxy)
  simpa only [Q,child_zero] using hz

theorem orthRed_power [NeZero m] (hp : p.Prime) (hp2 : 2 < p)
    (he : N = m*p^n) (hm : p.Coprime m) (hn : 0 < n)
    (h : IsSpectralPair N A B) (hk : ¬p ∣ B.card) : OrthRed m A B := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro x hx y hy hne
  have hd : m ∣ N := ⟨p^n,he⟩
  simp only [← red_sub hd,← charPair_red (he.trans (mul_comm ..))]
  obtain ⟨i,hi,ho⟩ := (Nat.dvd_prime_pow hp).mp (aux_order he (x-y))
  cases i with
  | zero =>
    rw [pow_zero] at ho
    have hz := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho)
    rw [one_smul] at hz
    simpa only [hz,smul_zero,add_zero] using
      vanish_twist hp he hm hn hp.not_dvd_one (h.2.2 _ hx _ hy hne)
  | succ j =>
    have hn' : p^j • (m • (x-y)) ≠ 0 := by
      rw [ne_eq,← addOrderOf_dvd_iff_nsmul_eq_zero,ho,Nat.pow_dvd_pow_iff_le_right hp.one_lt]
      omega
    have hz := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho)
    have hdiv : p^(j+1) ∣ N := by rw [he]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ hi) _
    rw [← sum_fiberwise A (red (p^(j+1)))]
    refine sum_eq_zero fun b _ => ?_
    have hw := piece_zero hp hp2 he hm hi h hk (b.val : ZMod N) ⟨x,hx⟩ ⟨y,hy⟩ hn'
    simpa only [piece,hz,↓reduceIte,fiber,red_cast hdiv,ZMod.natCast_zmod_val] using hw

theorem project_prime_power [NeZero m] (hp : p.Prime) (hp2 : 2 < p)
    (he : N = m*p^n) (hm : p.Coprime m) (hn : 0 < n)
    (h : IsSpectralPair N A B) (hk : ¬p ∣ A.card) : Projects m A B :=
  Projects.of_orth h (orthRed_power hp hp2 he hm hn h (h.2.1 ▸ hk))
    (orthRed_power hp hp2 he hm hn h.symm hk)

end FugledeCyclic
