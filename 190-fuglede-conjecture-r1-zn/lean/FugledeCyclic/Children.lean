import FugledeCyclic.Cuts

noncomputable section
namespace FugledeCyclic
open Finset
variable {N p n m j r : ℕ} [NeZero N] [NeZero p] {A : Finset (ZMod N)}

def child (r : ℕ) (b : ZMod N) (t : ZMod p) := b + (↑(r*t.val) : ZMod N)

omit [NeZero N] [NeZero p] in
@[simp] theorem child_zero (r : ℕ) (b : ZMod N) : child r b (0 : ZMod p) = b := by
  simp [child]

omit [NeZero p] in
theorem child_red (hr : r ∣ N) (b : ZMod N) (t : ZMod p) [NeZero r] :
    red r (child r b t) = red r b := by
  rw [child,red_eq hr,map_add,map_natCast,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,← red_eq hr]

theorem fiber_children (hd : r*p ∣ N) (hr : 0 < r) (b : ZMod N) (f : ZMod N → ℂ) :
    ∑ t : ZMod p, ∑ a ∈ fiber A (r*p) (child r b t), f a =
    ∑ a ∈ fiber A r b, f a := by
  have : NeZero r := ⟨hr.ne'⟩
  have : NeZero (r*p) := ⟨(Nat.mul_pos hr (NeZero.pos _)).ne'⟩
  have hd' := (dvd_mul_right r p).trans hd
  let g := fun a : ZMod N => (↑((a-b).val / r) : ZMod p)
  have he (t : ZMod p) : fiber A (r*p) (child r b t) =
      (fiber A r b).filter (fun a => g a = t) := by
    ext a
    simp only [fiber,mem_filter,and_assoc]
    refine and_congr_right fun _ => ?_
    have hh : red (r*p) a = red (r*p) (child r b t) ↔
        (a-b).val % (r*p) = r*t.val := by
      rw [child,red_eq hd (b + _),map_add,← red_eq hd b,map_natCast,
        ← sub_eq_iff_eq_add', ← red_sub hd]
      rw [red,ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_eq_of_lt
        (Nat.mul_lt_mul_of_pos_left t.val_lt hr)]
    rw [hh, ← sub_eq_zero (a := red r a), ← red_sub hd', red,ZMod.natCast_eq_zero_iff]
    have hg : g a = t ↔ (a-b).val / r % p = t.val := by
      rw [← (ZMod.val_injective p).eq_iff]
      simp [g,ZMod.val_natCast]
    rw [hg]
    constructor
    · intro he
      constructor
      · apply (Nat.dvd_mod_iff (dvd_mul_right r p)).mp
        rw [he]; exact dvd_mul_right ..
      · rw [← Nat.mod_mul_right_div_self,he,Nat.mul_div_cancel_left _ hr]
    · rintro ⟨hd,hg⟩
      rw [← hg,← Nat.mod_mul_right_div_self,
        Nat.mul_div_cancel' ((Nat.dvd_mod_iff (dvd_mul_right r p)).mpr hd)]
  simp only [he]
  exact sum_fiberwise _ g _

theorem piece_diag (he : N = m*p^n) (hp : p.Prime) (hj : j < n)
    (b x : ZMod N) (hx : p^j • (m • x) = 0) :
    ∑ t : ZMod p, piece A p n m (j+1) (child (p^j) b t) x =
      piece A p n m j b x := by
  have hd : p^j*p ∣ N := by
    rw [← pow_succ,he]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ hj) _
  have hx' : p^(j+1) • (m • x) = 0 := by rw [pow_succ',mul_smul,hx,smul_zero]
  simp only [piece,hx,hx',↓reduceIte]
  rw [pow_succ p j]
  exact fiber_children hd (pow_pos hp.pos _) _ _

theorem piece_off (hp : p.Prime) (he : N = m*p^n) (hm : p.Coprime m) (hj : j < n)
    (b x : ZMod N) (hx : p^j • (m • x) ≠ 0) (hz : ∑ a ∈ A, charPair N a x = 0)
    (t : ZMod p) :
    piece A p n m (j+1) (child (p^j) b t) x = piece A p n m (j+1) b x := by
  unfold piece
  split
  next h =>
    have hdiv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
    obtain ⟨i,hi,ho⟩ := (Nat.dvd_prime_pow hp).mp hdiv
    have hij : i = j+1 := by
      by_contra hn
      exact hx (addOrderOf_dvd_iff_nsmul_eq_zero.mp (ho ▸ pow_dvd_pow p (by omega : i ≤ j)))
    rw [hij,pow_succ'] at ho
    have hd : p^j ∣ N := by rw [he]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ hj.le) _
    rw [pow_succ']
    exact weighted_child hp he hm (by omega) hz ho (child_red hd _ _)
  next => rfl

end FugledeCyclic
