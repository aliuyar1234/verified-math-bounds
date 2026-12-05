import Domination.Components

namespace Domination

theorem covers_one (G : SimpleGraph n) (x y : Fin n) :
    covers G [x] y = true ↔ x=y ∨ G.adj x y = true := by simp [covers]

theorem covers_one_symm (G : SimpleGraph n) {x y : Fin n} (h : covers G [x] y = true) :
    covers G [y] x = true := by
  rw [covers_one] at h ⊢
  obtain he | ha := h
  · exact Or.inl he.symm
  · exact Or.inr ((G.symm y x).trans ha)

def twoBall (G : SimpleGraph n) (W : List (Fin n)) (v : Fin n) :=
  W.filter fun x => W.any fun a => covers G [v] a && covers G [a] x

theorem mem_twoBall (G : SimpleGraph n) (W : List (Fin n)) (v x : Fin n) :
    x ∈ twoBall G W v ↔ x ∈ W ∧ ∃ a ∈ W, covers G [v] a = true ∧ covers G [a] x = true := by
  simp [twoBall]

structure RegularBlock (G : SimpleGraph n) (D H : List (Fin n)) (k : Nat) : Prop where
  nodup : H.Nodup
  nonempty : H ≠ []
  closed : ClosedWhite G D H
  regular : ∀ x ∈ H, whiteDegree G (white G D) x = k
  triangleFree : ∀ x ∈ H, ∀ a ∈ H, ∀ b ∈ H, G.adj x a = true → G.adj x b = true → G.adj a b = false
  diameter : ∀ x ∈ H, ∀ y ∈ H, ∃ a ∈ H, covers G [a] x = true ∧ covers G [a] y = true

/-- If every local move fails, the radius-two white ball about any
    maximum-degree vertex is a whole triangle-free regular component. -/
theorem regular_block_of_no_move (r : Row) (G : SimpleGraph n) (D : List (Fin n)) (hD : D.Nodup)
    (hmin : ∀ x, r.params.d ≤ degree G x) (k : Nat) (hk3 : 3 ≤ k) (hkd : k ≤ r.params.d)
    (hw : ∀ x ∈ white G D, whiteDegree G (white G D) x ≤ k)
    (hcap : k < r.params.d → ∀ x, covers G D x = true → whiteDegree G (white G D) x ≤ k+1)
    (none : ∀ A, ¬ GoodMove r.params G D A) (v : Fin n) (hv : v ∈ white G D)
    (kv : whiteDegree G (white G D) v = k) : RegularBlock G D (twoBall G (white G D) v) k := by
  let W := white G D
  have full (x y : Fin n) (hx : x ∈ W) (hy : y ∈ W) (kx : whiteDegree G W x = k)
      (hxy : covers G [x] y = true) : whiteDegree G W y = k := by
    obtain he | ha := (covers_one G x y).mp hxy
    · exact he ▸ kx
    · have hmax := hw y hy
      by_cases hl : whiteDegree G W y < k
      · exact False.elim (none [x] (mixed_good r G D hD hmin k hk3 hkd hw hcap x y hx kx
          (List.mem_filter.mpr ⟨hy,ha⟩) hl))
      · change whiteDegree G W y ≤ k at hmax
        omega
  have reg (c : Fin n) (hc : c ∈ W) (kc : whiteDegree G W c = k) (x : Fin n)
      (hx : x ∈ twoBall G W c) : whiteDegree G W x = k := by
    obtain ⟨hx,a,ha,hca,hax⟩ := (mem_twoBall G W c x).mp hx
    exact full a x ha hx (full c a hc ha kc hca) hax
  have closed (c : Fin n) (hc : c ∈ W) (kc : whiteDegree G W c = k)
      (x y : Fin n) (hx : x ∈ twoBall G W c) (hy : y ∈ W) (hxy : covers G [x] y = true) :
      y ∈ twoBall G W c := by
    obtain ⟨hxW,a,ha,hca,hax⟩ := (mem_twoBall G W c x).mp hx
    by_cases inBall : y ∈ twoBall G W c
    · exact inBall
    · have apart (u : Fin n) (hu : u ∈ W) (hcu : covers G [c] u = true) : covers G [y] u = false := by
        cases hh : covers G [y] u with
        | false => rfl
        | true => exact False.elim (inBall ((mem_twoBall G W c y).mpr ⟨hy,u,hu,hcu,covers_one_symm G hh⟩))
      obtain hca' | hca' := (covers_one G c a).mp hca
      · subst a
        exact (mem_twoBall G W c y).mpr ⟨hy,x,hxW,hax,hxy⟩
      obtain hax' | hax' := (covers_one G a x).mp hax
      · subst x
        exact (mem_twoBall G W c y).mpr ⟨hy,a,ha,hca,hxy⟩
      obtain hxy' | hxy' := (covers_one G x y).mp hxy
      · exact hxy' ▸ hx
      exact False.elim (none [c,y] (distance_three_good r G D hD hmin k hk3 hkd hw hcap c a x y hc hy
        kc (full x y hxW hy (reg c hc kc x hx) hxy)
        (List.mem_filter.mpr ⟨ha,hca'⟩) (List.mem_filter.mpr ⟨hxW,(G.symm y x).trans hxy'⟩) hax' apart))
  have home : v ∈ twoBall G W v :=
    (mem_twoBall G W v v).mpr ⟨hv,v,hv,by simp [covers],by simp [covers]⟩
  have subset : twoBall G W v ⊆ W := List.filter_sublist.subset
  refine ⟨List.filter_sublist.nodup (List.filter_sublist.nodup (List.nodup_finRange n)),
    fun h => by change twoBall G W v = [] at h; rw [h] at home; contradiction,
    ⟨subset,fun x hx y hy ha => closed v hv kv x y hx hy ((covers_one G x y).mpr (Or.inr ha))⟩,
    reg v hv kv,?_,?_⟩
  · intro x hx a ha b hb hxa hxb
    cases hab : G.adj a b with
    | false => rfl
    | true => exact False.elim (none [x] (triangle_good r G D hD hmin k hk3 hkd hw hcap x a b
        (subset hx) (reg v hv kv x hx) (List.mem_filter.mpr ⟨subset ha,hxa⟩)
        (List.mem_filter.mpr ⟨subset hb,hxb⟩) hab))
  · intro x hx y hy
    obtain ⟨hxW,a,ha,hva,hax⟩ := (mem_twoBall G W v x).mp hx
    obtain ⟨hyW,b,hb,hvb,hby⟩ := (mem_twoBall G W v y).mp hy
    have rootIn : v ∈ twoBall G W x :=
      (mem_twoBall G W x v).mpr ⟨hv,a,ha,covers_one_symm G hax,covers_one_symm G hva⟩
    have kx := reg v hv kv x hx
    have bIn := closed x hxW kx v b rootIn hb hvb
    have yIn := closed x hxW kx b y bIn hyW hby
    obtain ⟨_,u,hu,hxu,huy⟩ := (mem_twoBall G W x y).mp yIn
    exact ⟨u,closed v hv kv x u hx hu hxu,covers_one_symm G hxu,huy⟩

end Domination
