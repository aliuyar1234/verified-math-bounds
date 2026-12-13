module

public import HerzogSchonheim.PrimeStep

/-! # Unmerging two indices with arbitrary common prime powers

For a fixed prime the map on pairs divides the first residue by the prime
and deposits the leading digit of the second residue in the space it freed.
On the second residue it multiplies by the prime. The inverse reads that
digit and restores both inputs. Residues in the unchanged events need no move.
-/

@[expose] public section
namespace HerzogSchonheim
open Finset
variable {ι : Type*}

def rectangles (M : ℕ) (T : Finset ι) (h l : ι → ℕ) : Finset (ℕ × ℕ) :=
  (range M ×ˢ range M).filter fun z => ∃ i ∈ T, h i ∣ z.1 ∧ l i ∣ z.2

theorem mem_rect {M : ℕ} {T : Finset ι} {h l : ι → ℕ} {x y : ℕ} :
    (x,y) ∈ rectangles M T h l ↔ (x < M ∧ y < M) ∧ ∃ i ∈ T, h i ∣ x ∧ l i ∣ y := by
  simp [rectangles]

private theorem shift_one {q M : ℕ} (hq : q.Prime) (hM : q ∣ M)
    (T : Finset ι) (h l : ι → ℕ) (hd : ∀ i ∈ T, h i * l i ∣ M) :
    (rectangles M T (fun i => if q ∣ l i then q*h i else h i)
      (fun i => if q ∣ l i then l i / q else l i)).card ≤ (rectangles M T h l).card := by
  let L := M / q
  have eq : q * L = M := Nat.mul_div_cancel' hM
  let C := rectangles M T (fun i => if q ∣ l i then q*h i else h i)
      (fun i => if q ∣ l i then l i / q else l i)
  let B := rectangles M (T.filter fun i => ¬q ∣ l i) h l
  let A := rectangles M T h l
  have hb : B ⊆ C := by
    rintro ⟨x,y⟩ hx
    obtain ⟨hl,i,hi,hx,hy⟩ := mem_rect.mp hx
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    exact mem_rect.mpr ⟨hl,i,hi,by simpa [hn] using hx,by simpa [hn] using hy⟩
  have ha : B ⊆ A := by
    rintro ⟨x,y⟩ hx
    obtain ⟨hl,i,hi,hx,hy⟩ := mem_rect.mp hx
    exact mem_rect.mpr ⟨hl,i,(mem_filter.mp hi).1,hx,hy⟩
  have desc {x y : ℕ} (hxy : (x,y) ∈ C \ B) :
      x/q < L ∧ y/L < q ∧ q ∣ x ∧
        ∃ i ∈ T, q ∣ l i ∧ q*h i ∣ x ∧ l i/q ∣ y := by
    obtain ⟨hc,hn⟩ := mem_sdiff.mp hxy
    obtain ⟨⟨hx,hy⟩,i,hi,hi₁,hi₂⟩ := mem_rect.mp hc
    have hl := Nat.div_lt_iff_lt_mul hq.pos |>.mpr
      (show x < L*q by rw [mul_comm,eq];exact hx)
    have hl' : 0 < L := Nat.zero_lt_of_lt hl
    have hu : q ∣ l i := by
      by_contra ht
      exact hn (mem_rect.mpr ⟨⟨hx,hy⟩,i,mem_filter.mpr ⟨hi,ht⟩,by simpa [ht] using hi₁,
        by simpa [ht] using hi₂⟩)
    simp only [ite_eq_left hu] at hi₁ hi₂
    exact ⟨hl,(Nat.div_lt_iff_lt_mul hl').mpr (by rwa [eq]),
      (dvd_mul_right q _).trans hi₁,i,hi,hu,hi₁,hi₂⟩
  let f (z : ℕ × ℕ) := (z.1/q + L*(z.2/L), q*(z.2%L))
  have hs : (C \ B).card ≤ (A \ B).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨x,y⟩ hxy
      obtain ⟨hl,hu,hqx,i,hi,hqi,hix,hiy⟩ := desc hxy
      have hl' := Nat.zero_lt_of_lt hl
      have e₁ : x/q + L*(y/L) < M := calc
        _ < L + L*(y/L) := Nat.add_lt_add_right hl _
        _ = L*(y/L+1) := by rw [Nat.mul_succ,add_comm]
        _ ≤ L*q := Nat.mul_le_mul_left _ hu
        _ = M := (mul_comm _ _).trans eq
      have e₂ := (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt y hl') hq.pos).trans_eq eq
      have e₃ : l i ∣ q*(y%L) := by
        have h₁ : l i ∣ q*y := by
          simpa only [Nat.mul_div_cancel' hqi] using Nat.mul_dvd_mul (dvd_refl q) hiy
        have h₂ : l i ∣ q*(L*(y/L)) := by
          rw [← mul_assoc,eq]
          exact dvd_mul_of_dvd_left ((dvd_mul_left _ _).trans (hd i hi)) _
        rw [← Nat.mod_add_div y L,mul_add] at h₁
        exact (Nat.dvd_add_iff_left h₂).mpr h₁
      have e₄ : h i ∣ L := Nat.dvd_div_of_mul_dvd
        ((by rw [mul_comm];exact Nat.mul_dvd_mul dvd_rfl hqi : q*h i ∣ h i*l i).trans (hd i hi))
      refine mem_sdiff.mpr ⟨mem_rect.mpr ⟨⟨e₁,e₂⟩,i,hi,
        dvd_add (Nat.dvd_div_of_mul_dvd hix) (dvd_mul_of_dvd_left e₄ _),e₃⟩,?_⟩
      intro hb'
      obtain ⟨_,j,hj,hjx,hjy⟩ := mem_rect.mp hb'
      obtain ⟨hj,hn⟩ := mem_filter.mp hj
      have hm := (mem_rect.mp (mem_sdiff.mp hxy).1).1
      apply (mem_sdiff.mp hxy).2
      have hdj := hd j hj
      have hcj := hq.coprime_iff_not_dvd.mpr hn
      have hd₁ : h j ∣ x := by
        have he := dvd_mul_of_dvd_right hjx q
        rw [mul_add,Nat.mul_div_cancel' hqx,← mul_assoc,eq] at he
        exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left ((dvd_mul_right _ _).trans hdj) (y/L))).mpr he
      have hd₂ : l j ∣ y := by
        have hd₃ : l j ∣ L := hcj.symm.dvd_of_dvd_mul_left
          (by rw [eq]; exact (dvd_mul_left _ _).trans hdj)
        exact (Nat.mod_add_div y L) ▸ dvd_add (hcj.symm.dvd_of_dvd_mul_left hjy)
          (dvd_mul_of_dvd_left hd₃ _)
      exact mem_rect.mpr ⟨hm,j,mem_filter.mpr ⟨hj,hn⟩,hd₁,hd₂⟩
    · rintro ⟨x,y⟩ hxy ⟨z,w⟩ hzw e
      obtain ⟨hl,_,hqx,_⟩ := desc hxy
      obtain ⟨hl',_,hqz,_⟩ := desc hzw
      change (x/q+L*(y/L),q*(y%L)) = (z/q+L*(w/L),q*(w%L)) at e
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      have he := congrArg (· % L) e₁
      simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hl'] at he
      rw [he] at e₁
      have eu := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hl) (Nat.add_left_cancel e₁)
      have ev := Nat.eq_of_mul_eq_mul_left hq.pos e₂
      refine Prod.ext ?_ ?_
      · exact (Nat.mul_div_cancel' hqx).symm.trans ((congrArg (q * ·) he).trans (Nat.mul_div_cancel' hqz))
      exact (Nat.mod_add_div y L).symm.trans (by rw [eu,ev,Nat.mod_add_div])
  exact (card_sdiff_add_card_eq_card hb).symm.trans_le
    ((Nat.add_le_add_right hs _).trans_eq (card_sdiff_add_card_eq_card ha))


theorem rectangles_bound {M : ℕ} (hm : 0 < M) (T : Finset ι) (h l : ι → ℕ)
    (hd : ∀ i ∈ T, h i * l i ∣ M) :
    (hits M (T.image fun i => h i * l i)).card * M ≤ (rectangles M T h l).card := by
  induction he : ∑ i ∈ T, l i using Nat.strong_induction_on generalizing h l with
  | _ k ih =>
    by_cases h1 : ∀ i ∈ T, l i = 1
    · have eq : rectangles M T h l = (hits M (T.image fun i => h i*l i)) ×ˢ range M := by
        ext ⟨x,y⟩
        simp only [mem_rect,mem_product,mem_hits,mem_range,mem_image]
        constructor
        · rintro ⟨⟨hx,hy⟩,i,hi,hx',_⟩
          exact ⟨⟨hx,_,⟨i,hi,rfl⟩,by rwa [h1 i hi,mul_one]⟩,hy⟩
        rintro ⟨⟨hx,_,⟨i,hi,rfl⟩,he⟩,hy⟩
        rw [h1 i hi,mul_one] at he
        exact ⟨⟨hx,hy⟩,i,hi,he,by rw [h1 i hi];exact one_dvd _⟩
      rw [eq,card_product,card_range]
    push Not at h1
    obtain ⟨j,hj,hj'⟩ := h1
    obtain ⟨q,hq,hql⟩ := Nat.exists_prime_and_dvd hj'
    let h' := fun i => if q ∣ l i then q*h i else h i
    let l' := fun i => if q ∣ l i then l i / q else l i
    have ep (i : ι) : h' i * l' i = h i * l i := by
      by_cases hh : q ∣ l i
      · simp only [h',l',ite_eq_left hh,mul_comm q (h i),mul_assoc,Nat.mul_div_cancel' hh]
      simp [h',l',hh]
    have hl : ∑ i ∈ T, l' i < k := by
      rw [← he]
      apply sum_lt_sum
      · intro i _
        unfold l'
        split
        · exact Nat.div_le_self _ _
        exact le_rfl
      refine ⟨j,hj,?_⟩
      simp only [l',ite_eq_left hql]
      exact Nat.div_lt_self (Nat.pos_of_dvd_of_pos ((dvd_mul_left _ _).trans (hd j hj)) hm)
        hq.one_lt
    have hh := ih _ hl h' l' (by simp_rw [ep];exact hd) rfl
    simp_rw [ep] at hh
    exact hh.trans (shift_one hq (hql.trans ((dvd_mul_left _ _).trans (hd j hj))) T h l hd)

end HerzogSchonheim
