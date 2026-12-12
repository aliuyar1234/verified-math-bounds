import FugledeCyclic.Weighted

noncomputable section
namespace FugledeCyclic
open Finset
variable {N p n m c j : ℕ} [NeZero N] {A B C D : Finset (ZMod N)}

def shifted (C : Finset (ZMod N)) (c : ℕ) (u x : ZMod N) :=
  ∑ a ∈ C, charPair N (c • a + u) x

theorem shifted_mul (h : IsSpectralPair N A B) (hc : c.Coprime N)
    (hC : C ⊆ A) (hD : D ⊆ A) (u x y : ZMod N) :
    ∑ z : B, shifted C c u (x-z.val) * shifted D c u (z.val-y) =
      (B.card : ℂ) * shifted (C ∩ D) c u (x-y) := by
  have hoff (a b : ZMod N) (ha : a ∈ C) (hb : b ∈ D) (hne : b ≠ a) :
      ∑ z ∈ B, charPair N (c • a + u) (x-z) * charPair N (c • b + u) (z-y) = 0 := by
    have hz := vanish_unit B (b-a) hc (h.symm.2.2 _ (hD hb) _ (hC ha) hne)
    have he (z : ZMod N) :
        charPair N (c • a + u) (x-z) * charPair N (c • b + u) (z-y) =
        charPair N z (c • (b-a)) *
          (charPair N (c • a + u) x * charPair N (c • b + u) (-y)) := by
      simp only [charPair_std, ← AddChar.map_add_eq_mul,nsmul_eq_mul]
      congr 1
      ring
    simp only [he,← sum_mul,hz,zero_mul]
  have hdiag (a : ZMod N) :
      ∑ z ∈ B, charPair N (c • a + u) (x-z) * charPair N (c • a + u) (z-y) =
      B.card * charPair N (c • a + u) (x-y) := by
    simp only [← charPair_add,sub_add_sub_cancel,sum_const]
    rw [nsmul_eq_mul]
  rw [sum_coe_sort B (fun z => shifted C c u (x-z) * shifted D c u (z-y))]
  unfold shifted
  rw [show C ∩ D = C.filter (· ∈ D) by ext; simp, sum_filter,mul_sum]
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  by_cases had : a ∈ D
  · rw [sum_eq_single_of_mem a had (fun b hb hne => hoff a b ha hb hne),hdiag]
    simp [had]
  · rw [sum_eq_zero (fun b hb => hoff a b ha hb (by rintro rfl; contradiction))]
    simp [had]

/-- Row projections on column prefixes, with the common phase removed. -/
def piece (A : Finset (ZMod N)) (p n m j : ℕ) (b x : ZMod N) :=
  if p^j • (m • x) = 0 then
    ∑ a ∈ fiber A (p^j) b, charPair N a (p^n • x)
  else 0

theorem piece_eq (hp : p.Prime) (he : N = m*p^n) (hm : p.Coprime m)
    (hn : 0 < n) (b x : ZMod N) (hz : x = 0 ∨ ∑ a ∈ A, charPair N a x = 0) :
    piece A p n m j b x = shifted (fiber A (p^j) b) (p^n+m) (-(m • b)) x := by
  unfold piece shifted
  split
  next h =>
    refine sum_congr rfl fun a ha => ?_
    have hred := (mem_filter.mp ha).2
    have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
    have hr : red (addOrderOf (m • x)) a = red (addOrderOf (m • x)) b :=
      (red_eq_iff ..).mpr (((red_eq_iff ..).mp hred).of_dvd hd)
    have ht := (order_mod rfl).mpr hr
    simp only [charPair_std]
    congr 1
    simp only [nsmul_eq_mul,Nat.cast_add] at ht ⊢
    linear_combination -ht
  next h =>
    have hz' := hz.resolve_left (by rintro rfl; simp at h)
    have ht := weighted_parent hp he hm hn hz' (mt addOrderOf_dvd_iff_nsmul_eq_zero.mp h) b
    have eq (a : ZMod N) : charPair N ((p^n+m) • a + -(m • b)) x =
        charPair N a (p^n • x + m • x) * charPair N (-(m • b)) x := by
      simp only [charPair_std,← AddChar.map_add_eq_mul,nsmul_eq_mul,Nat.cast_add]
      congr 1
      ring
    simp only [eq,← sum_mul,ht,zero_mul]

theorem piece_mul (hp : p.Prime) (he : N = m*p^n) (hm : p.Coprime m)
    (hn : 0 < n) (h : IsSpectralPair N A B) (b : ZMod N) (i j : ℕ) (x y : B) :
    ∑ z : B, piece A p n m i b (x.val-z.val) * piece A p n m j b (z.val-y.val) =
      (B.card : ℂ) * piece A p n m (max i j) b (x.val-y.val) := by
  have hc : (p^n+m).Coprime N := by
    simpa using unit_twist hp he hm hn (l := 1) hp.not_dvd_one
  have h' (l : ℕ) (a c : B) :
      piece A p n m l b (a.val-c.val) =
      shifted (fiber A (p^l) b) (p^n+m) (-(m • b)) (a.val-c.val) := by
    apply piece_eq hp he hm hn
    by_cases hac : a.val = c.val
    · exact Or.inl (sub_eq_zero.mpr hac)
    · exact Or.inr (h.2.2 _ a.property _ c.property hac)
  have hs {i j : ℕ} (hij : i ≤ j) : fiber A (p^j) b ⊆ fiber A (p^i) b := by
    intro a ha
    obtain ⟨ha',hr⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha',(red_eq_iff ..).mpr
      (((red_eq_iff ..).mp hr).of_dvd (pow_dvd_pow _ hij))⟩
  have hf : fiber A (p^i) b ∩ fiber A (p^j) b = fiber A (p^max i j) b := by
    rcases le_total i j with hij|hji
    · rw [max_eq_right hij,inter_eq_right.mpr (hs hij)]
    · rw [max_eq_left hji,inter_eq_left.mpr (hs hji)]
  simp only [h']
  rw [shifted_mul h hc (show fiber A (p^i) b ⊆ A from filter_subset ..)
    (show fiber A (p^j) b ⊆ A from filter_subset ..),hf]

end FugledeCyclic
