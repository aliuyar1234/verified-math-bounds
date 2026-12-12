import Rota.Pairs
import Rota.Three

open Set Matroid
namespace Rota.Split
variable {α : Type*}

def three (a b c : α) (j : Fin 3) : α := if j = 0 then a else if j = 1 then b else c

def five (a b c d e : α) (j : Fin 5) : α :=
  if j = 0 then a else if j = 1 then b else if j = 2 then c else if j = 3 then d else e

theorem range3 (f : Fin 3 → α) : range f = {f 0, f 1, f 2} := by
  ext x
  simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩; fin_cases i <;> simp
  rintro (rfl|rfl|rfl)
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

theorem range5 (f : Fin 5 → α) : range f = {f 0, f 1, f 2, f 3, f 4} := by
  ext x
  simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩; fin_cases i <;> simp
  rintro (rfl|rfl|rfl|rfl|rfl)
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩

theorem injective_of_base {n : ℕ} {M : Matroid α} (hr : M.eRank = n)
    {f : Fin n → α} (hf : M.IsBase (range f)) : Function.Injective f := by
  apply injOn_univ.mp
  apply (Set.finite_univ).injOn_of_encard_image_eq
  rw [image_univ,hf.encard_eq_eRank,hr,encard_univ,ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]

theorem triples {M : Matroid α} (hr : M.eRank = 3) {X Y Z : Set α}
    (hx : M.IsBase X) (hy : M.IsBase Y) (hz : M.IsBase Z) :
    ∃ a b c : Fin 3 → α, range a = X ∧ range b = Y ∧ range c = Z ∧
      ∀ j, M.IsBase {a j,b j,c j} := by
  have hh : ∀ i, M.IsBase (three X Y Z i) := by
    intro i; fin_cases i
    · exact hx
    · exact hy
    · exact hz
  obtain ⟨b,hb,hc⟩ := Rota.rank_three α M hr _ hh
  have h (i) : range (b i) = three X Y Z i := by
    rw [← image_univ]; exact (hb i).image_eq
  refine ⟨b 0,b 1,b 2,h 0,h 1,h 2,fun j => ?_⟩
  simpa only [range3] using hc j

theorem fixed {M : Matroid α} (hr : M.eRank = 3) {b : Fin 3 → α} {Y Z : Set α}
    (hb : M.IsBase (range b)) (hy : M.IsBase Y) (hz : M.IsBase Z) :
    ∃ d e : Fin 3 → α, range d = Y ∧ range e = Z ∧ ∀ j, M.IsBase {b j,d j,e j} := by
  obtain ⟨a,d,e,ha,hd,he,h⟩ := triples hr hb hy hz
  have hex (i : Fin 3) : ∃ t, a t = b i := by
    change b i ∈ range a
    rw [ha]; exact mem_range_self _
  choose p hp using hex
  have hi : Function.Injective p := fun i j h =>
    injective_of_base (n := 3) hr hb ((hp i).symm.trans ((congrArg a h).trans (hp j)))
  have hs := Finite.injective_iff_surjective.mp hi
  refine ⟨d ∘ p,e ∘ p,(hs.range_comp d).trans hd,(hs.range_comp e).trans he,fun j => ?_⟩
  rw [← hp j]
  exact h _

/-- Assemble the schedule. The first two columns use rows 012 in rank three
and 34 in rank two. The last three use 034, 134, 234 in rank three. -/
theorem join (M U V : Matroid α) (hr : M.eRank = 5) (hu : U.eRank = 3) (hv : V.eRank = 2)
    (merge : ∀ X Y, U.IsBase X → V.IsBase Y → M.IsBase (X ∪ Y))
    (X Y : Fin 5 → Set α) (hx : ∀ i, U.IsBase (X i)) (hy : ∀ i, V.IsBase (Y i)) :
    ∃ b : Fin 5 → Fin 5 → α, (∀ i, BijOn (b i) univ (X i ∪ Y i)) ∧
      ∀ j, M.IsBase (range fun i => b i j) := by
  obtain ⟨a,b,c,ha,hb,hc,h⟩ := triples hu (hx 0) (hx 1) (hx 2)
  have last : U.IsBase (range (three (a 2) (b 2) (c 2))) := by
    rw [range3]; exact h 2
  obtain ⟨d,e,hd,he,hde⟩ := fixed hu last (hx 3) (hx 4)
  obtain ⟨x,y,u,v,s,t,hA,hB,hC,xt,yu,vs⟩ := three_pairs hv (hy 0) (hy 1) (hy 2)
  obtain ⟨g,i,l,m,hD,hE,gl,im⟩ := two_pairs hv (hy 3) (hy 4)
  let F := five (five (a 0) (a 1) (a 2) x y)
                (five (b 0) (b 1) v (b 2) u)
                (five (c 0) (c 1) s t (c 2))
                (five g i (d 0) (d 1) (d 2))
                (five l m (e 0) (e 1) (e 2))
  have rows : ∀ j, range (F j) = X j ∪ Y j := by
    rw [range3] at ha hb hc hd he
    intro j
    rw [range5]
    fin_cases j <;> norm_num [F,five,← ha,← hb,← hc,← hd,← he,hA,hB,hC,hD,hE] <;>
      ext z <;> simp only [mem_insert_iff,mem_singleton_iff] <;> grind
  refine ⟨F,fun j => ?_,fun j => ?_⟩
  · have hin := injective_of_base (n := 5) hr (show M.IsBase (range (F j)) by
      rw [rows]; exact merge _ _ (hx j) (hy j))
    rw [← rows,← image_univ]
    exact hin.injOn.bijOn_image
  rw [range5]
  have h0 := merge _ _ (h 0) gl
  have h1 := merge _ _ (h 1) im
  have h2 := merge _ _ (hde 0) vs
  have h3 := merge _ _ (hde 1) xt
  have h4 := merge _ _ (hde 2) yu
  fin_cases j
  · convert h0 using 1
    ext z; norm_num [F,five]; grind
  · convert h1 using 1
    ext z; norm_num [F,five]; grind
  · convert h2 using 1
    ext z; norm_num [F,five,three]; grind
  · convert h3 using 1
    ext z; norm_num [F,five,three]; grind
  · convert h4 using 1
    ext z; norm_num [F,five,three]

end Rota.Split
