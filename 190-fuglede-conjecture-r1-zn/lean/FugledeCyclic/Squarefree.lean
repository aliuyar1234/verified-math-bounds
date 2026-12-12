import FugledeCyclic.PrimeProjection

namespace FugledeCyclic
open Finset
variable {N M R t : ℕ} [NeZero N] [NeZero M] [NeZero R] {A B : Finset (ZMod N)}

theorem Projects.self (h : IsSpectralPair N A B) : Projects N A B := by
  have he : red (N := N) N = id := funext (fun x => ZMod.natCast_zmod_val x)
  unfold Projects
  rw [he,image_id,image_id]
  exact ⟨Set.injOn_id _,Set.injOn_id _,h⟩

omit [NeZero N] in
theorem Projects.trans (h : Projects R A B) (hd : M ∣ R)
    (h' : Projects M (A.image (red R)) (B.image (red R))) : Projects M A B := by
  have hc : red (N := R) M ∘ red (N := N) R = red M := funext (red_red hd)
  have hil (S : Finset (ZMod N)) (hi : Set.InjOn (red (N := N) R) ↑S)
      (hj : Set.InjOn (red (N := R) M) ↑(S.image (red R))) :
      Set.InjOn (red (N := N) M) ↑S := by
    intro x hx y hy he
    apply hi hx hy
    apply hj (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    rw [red_red hd,red_red hd,he]
  refine ⟨hil A h.1 h'.1,hil B h.2.1 h'.2.1,?_⟩
  simpa only [image_image,hc] using h'.2.2

theorem project_squarefree (he : N = M*t) (ht : Squarefree t) (hm : M.Coprime t)
    (ho : ¬2 ∣ t) (hk : t.Coprime A.card) (h : IsSpectralPair N A B) : Projects M A B := by
  induction t using Nat.recOnMul generalizing M N with
  | zero => simp at ho
  | one =>
    rw [mul_one] at he
    subst M
    exact Projects.self h
  | prime p hp =>
    have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (by rintro rfl; exact ho dvd_rfl)
    exact project_prime hp hp2 he hm.symm h (hp.coprime_iff_not_dvd.mp hk)
  | mul a b ha hb =>
    obtain ⟨hac,hbc⟩ := Nat.coprime_mul_iff_right.mp hm
    obtain ⟨hak,hbk⟩ := Nat.coprime_mul_iff_left.mp hk
    have hab := Nat.coprime_of_squarefree_mul ht
    obtain ⟨has,hbs⟩ := (Nat.squarefree_mul hab).mp ht
    have hea : N = M*a*b := by rw [he,mul_assoc]
    have : NeZero (M*a) := ⟨left_ne_zero_of_mul (hea ▸ NeZero.ne N : M*a*b ≠ 0)⟩
    have h₁ := hb hea hbs (hbc.mul_left hab) (fun d => ho (dvd_mul_of_dvd_right d _)) hbk h
    refine h₁.trans (dvd_mul_right ..) (ha rfl has hac (fun d => ho (dvd_mul_of_dvd_left d _))
      ?_ h₁.2.2)
    rwa [card_image_of_injOn h₁.1]

end FugledeCyclic
