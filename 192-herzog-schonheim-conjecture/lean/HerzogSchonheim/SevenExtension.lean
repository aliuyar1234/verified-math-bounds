module

public import HerzogSchonheim.SevenCatalog

/-! # Soundness of the normal-extension certificates -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7
open Subgroup
open scoped Classical

variable {H : Subgroup Alt7} {B : Subgroup H} {g : Alt7} {l : Row}

theorem extension_test [B.Normal] (h : RowBound (B.map H.subtype) g l)
    (hl : l.length ≤ Nat.card B) (x : H) (hx : x ∉ B) :
    candidate B.index l (idx (g*x.val*g⁻¹)) = true := by
  have hc : l.length ≤ Nat.card (B.map H.subtype) := by
    rwa [card_map_of_injective H.subtype_injective]
  simp only [candidate,Bool.and_eq_true,List.all_eq_true,
    List.contains_iff_mem]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [Bool.not_eq_true',← Bool.not_eq_true, List.contains_iff_mem]
    intro hm
    obtain ⟨_,⟨b,hb,rfl⟩,he⟩ := h.onto hc _ hm
    have hu : b = x := Subtype.ext (mul_left_cancel (mul_right_cancel (idx_injective he)))
    exact hx (hu ▸ hb)
  · intro i hi
    obtain ⟨_,⟨b,hb,rfl⟩,he⟩ := h.onto hc _ hi
    rw [← he,← idx_turn]
    have eq : (g*x.val*g⁻¹) * (g*H.subtype b*g⁻¹) * (g*x.val*g⁻¹)⁻¹ =
        g * H.subtype (x*b*x⁻¹) * g⁻¹ := by simp [mul_assoc]
    rw [eq]
    exact h _ ⟨_,Subgroup.Normal.conj_mem inferInstance b hb x,rfl⟩
  have hp : x ^ B.index ∈ B := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' B (x ^ B.index) = 1
    rw [map_pow]
    exact pow_card_eq_one' (G := H ⧸ B) (x := QuotientGroup.mk' B x)
  rw [← idx_pow]
  have he : (g*x.val*g⁻¹)^B.index = g*H.subtype (x^B.index)*g⁻¹ := by
    rw [conj_pow,map_pow];rfl
  rw [he]
  exact h _ ⟨_,hp,rfl⟩

theorem extension_result {L : Rows} (hB : B.index.Prime) (x : H) (hx : x ∉ B)
    (hf : formed (Nat.card H) L) (g : Alt7) {r : Row} (hr : r ∈ L)
    (he : idx (g*x.val*g⁻¹) ∈ r) (hb : RowBound (B.map H.subtype) g r) :
    RowBound H g r := by
  obtain ⟨_,h0,ht⟩ := formation hf hr
  let f : H →* Alt7 := (MulAut.conj g).toMonoidHom.comp H.subtype
  let D : Subgroup H := {
    carrier := {y | idx (f y) ∈ r}
    one_mem' := by change idx (f 1) ∈ r;rw [map_one,idx_one];exact h0
    mul_mem' := by
      intro a b ha hb'
      change idx (f (a*b)) ∈ r
      rw [map_mul,idx_mul]
      exact (ht _ ha).2 _ hb'
    inv_mem' := by
      intro a ha
      change idx (f a⁻¹) ∈ r
      rw [map_inv,idx_inv]
      exact (ht _ ha).1 }
  have hd : B < D := lt_of_le_not_ge (fun y hy => hb _ ⟨y,hy,rfl⟩) (fun h => hx (h he))
  have htop : D = ⊤ := (isCoatom_of_index_prime hB).2 D hd
  intro y hy
  exact (show (⟨y,hy⟩ : H) ∈ D from htop ▸ mem_top _)

def Lifts (q : ℕ) (T L : Rows) := ∀ l ∈ T, ∃ w, certify q l L w

theorem extension [B.Normal] {T L : Rows} (hB : B.index.Prime)
    (hf : formed (Nat.card H) L) (ht : formed (Nat.card B) T)
    (hp : Reps (Nat.card B) T) (hc : Lifts B.index T L) :
    ∃ a : Alt7, ∃ r ∈ L, RowBound H a r := by
  obtain ⟨g,l,hl,h⟩ := hp (B.map H.subtype) (card_map_of_injective H.subtype_injective)
  obtain ⟨x,_,hx⟩ := IsConcreteLE.exists_of_lt (isCoatom_of_index_prime hB).lt_top
  have hs := extension_test h (formation ht hl).1.le x hx
  obtain ⟨w,hw⟩ := hc l hl
  obtain ⟨a,r,hr,he,hu⟩ := certify_sound hw _ (idx_lt _) hs
  refine ⟨a*g,r,hr,extension_result hB x hx hf _ hr ?_ ?_⟩
  · rw [← idx_turn] at he
    simpa only [mul_inv_rev,mul_assoc] using he
  intro y hy
  have hv := hu _ (h _ hy)
  rw [← idx_turn] at hv
  simpa only [mul_inv_rev,mul_assoc] using hv

end HerzogSchonheim.Exponents.Alt7
