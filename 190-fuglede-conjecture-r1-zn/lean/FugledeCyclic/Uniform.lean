import FugledeCyclic.TheoremsAB

namespace FugledeCyclic
open Finset
variable {N s p n j v t : ℕ} [NeZero N] [NeZero s] {A B : Finset (ZMod N)}

theorem uniform_mask (hp : p.Prime) (he : N = p^n*s*t)
    (hm : p.Coprime (s*t)) (hst : s.Coprime t)
    (hlt : 2^padicValNat 2 t < p) (hk : A.card = p^v*s) (h : IsSpectralPair N A B)
    (u : ZMod s) :
    ∑ a ∈ A, charPair s (red s a) u = (p^v : ℂ) * ∑ z : ZMod s, charPair s z u := by
  let J := pureZeroLevels N p n B
  have hj : J.card = v := h.level_count hp he hm hst hk hlt
  have hs := separationB hp he hm hst hlt hk h
  let F := fun a : A => (digitCode hp.pos n J a.val.val, red s a.val)
  have hi : Function.Injective F := by
    intro x y heq
    apply Subtype.ext
    by_contra hn
    obtain ⟨i,hi,_,hneq⟩ := hs _ x.property _ y.property hn
      ((red_eq_iff ..).mp (congrArg Prod.snd heq))
    exact hneq (congrArg Fin.val (congrFun (congrArg Prod.fst heq) ⟨i,hi⟩))
  have hb : Function.Bijective F := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hi,by simp [hk,hj]⟩
  rw [← sum_coe_sort A, Fintype.sum_equiv (Equiv.ofBijective F hb) (fun i : A => charPair s (red s i.val) u)
    (fun z => charPair s z.2 u) (fun _ => rfl),Fintype.sum_prod_type]
  simp [hj,nsmul_eq_mul]

theorem selected_constant [NeZero p] (hd : p^(j+1) ∣ N) (w : ZMod N → ℂ)
    (hh : ∀ f g : ZMod (p^j) → ZMod p,
      ∑ a ∈ layer B p j f, w a = ∑ a ∈ layer B p j g, w a)
    (b : ZMod (p^j)) (t : ZMod p) :
    ∑ a ∈ fiber B (p^(j+1)) (child (p^j) (b.val : ZMod N) t), w a =
      ∑ a ∈ fiber B (p^(j+1)) (b.val : ZMod N), w a := by
  let f : ZMod (p^j) → ZMod p := fun z => if z = b then t else 0
  let g : ZMod (p^j) → ZMod p := fun _ => 0
  have he := hh f g
  rw [← layer_sum hd f,← layer_sum hd g, ← sum_erase_add _ _ (mem_univ b),
    ← sum_erase_add (univ : Finset (ZMod (p^j))) (fun z =>
      ∑ a ∈ fiber B (p^(j+1)) (chosen g z), w a) (mem_univ b)] at he
  have heq : ∑ z ∈ univ.erase b, ∑ a ∈ fiber B (p^(j+1)) (chosen f z), w a =
      ∑ z ∈ univ.erase b, ∑ a ∈ fiber B (p^(j+1)) (chosen g z), w a := by
    refine sum_congr rfl fun z hz => ?_
    simp only [chosen,f,g,(mem_erase.mp hz).1,↓reduceIte]
  rw [heq] at he
  simpa [f,g,chosen] using add_left_cancel he

theorem fiber_phase {r : ℕ} {z : ZMod N} (ho : addOrderOf z ∣ r)
    (b : ZMod N) (w : ZMod N → ℂ) :
    ∑ a ∈ fiber B r b, charPair N a z * w a =
      charPair N b z * ∑ a ∈ fiber B r b, w a := by
  rw [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have hd := ((red_eq_iff ..).mp (mem_filter.mp ha).2).of_dvd ho
  have ht := (order_mod (z := z) rfl).mpr ((red_eq_iff ..).mpr hd)
  rw [sub_mul,sub_eq_zero] at ht
  rw [charPair_std,charPair_std,ht]

theorem child_cancel [NeZero p] (hp : 1 < p) {z : ZMod N} (ho : addOrderOf z = p^(j+1)) (b : ZMod N) :
    ∑ t : ZMod p, charPair N (child (p^j) b t) z = 0 := by
  have he : addOrderOf (p^j • z) = p := by
    rw [addOrderOf_nsmul_of_dvd (pow_pos (NeZero.pos _) _).ne'
      (by rw [ho]; exact pow_dvd_pow _ (Nat.le_succ j)),ho,pow_succ,
      Nat.mul_div_cancel_left _ (pow_pos (NeZero.pos _) _)]
  have heq (t : ZMod p) :
      charPair N (child (p^j) b t) z =
      charPair N b z * ZMod.stdAddChar (p^j • z) ^ t.val := by
    rw [child,charPair_std,charPair_std,add_mul,AddChar.map_add_eq_mul,
      ← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_mul]
    congr 2
    ring
  simp only [heq,← mul_sum]
  have hpr : IsPrimitiveRoot (ZMod.stdAddChar (p^j • z)) p := by
    have hh := std_primitive (p^j • z)
    rwa [he] at hh
  have ht : ∑ t : ZMod p, ZMod.stdAddChar (p^j • z) ^ t.val =
      ∑ i ∈ range p, ZMod.stdAddChar (p^j • z) ^ i := by
    refine sum_bij (fun t _ => t.val) (fun t _ => mem_range.mpr t.val_lt)
      (fun _ _ _ _ e => ZMod.val_injective _ e) ?_ (fun _ _ => rfl)
    exact fun i hi => ⟨(i : ZMod p),mem_univ _,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hi)]⟩
  rw [ht,hpr.geom_sum_eq_zero hp,mul_zero]

end FugledeCyclic
