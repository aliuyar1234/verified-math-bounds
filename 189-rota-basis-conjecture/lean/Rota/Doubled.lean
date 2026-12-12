module

public import Rota.Partition
public import Rota.Pivot

/-! Under the capacity bound on subsets of a single labelled row, assign
two copies to different slots and split their incidence graph into two
permutations. The second row can be handled independently. -/

@[expose] public section
open Finset
namespace Rota.RankFn

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def pull (R : RankFn α) (f : β → α) : RankFn β where
  r X := R.r (X.image f)
  bound X := (R.bound _).trans card_image_le
  mono h := R.mono (image_mono f h)
  submod X Y := by
    rw [image_union]
    exact (Nat.add_le_add_left (R.mono (image_inter_subset f X Y)) _).trans (R.submod _ _)

variable {n : ℕ} [NeZero n] (q : Fin n → RankFn (Fin n))

abbrev Copy (n : ℕ) := Fin n × Fin 2

def labels (f : Copy n → Fin n) (j : Fin n) := (fiber f univ j).image Prod.fst

theorem doubled (bound : ∀ j X, (q j).r X ≤ 2)
    (cap : ∀ X, 2 * X.card ≤ ∑ j, (q j).r X) :
    ∃ f : Copy n → Fin n, ∀ j,
      (fiber f univ j).card = 2 ∧ (labels f j).card = 2 ∧ (q j).r (labels f j) = 2 := by
  let Q : Fin n → RankFn (Copy n) := fun j => (q j).pull Prod.fst
  have hc : Capacity Q univ := by
    intro X _
    have sub : X ⊆ X.image Prod.fst ×ˢ (univ : Finset (Fin 2)) := fun a ha =>
      mem_product.mpr ⟨mem_image_of_mem _ ha,mem_univ _⟩
    have le := card_le_card sub
    rw [card_product,card_univ,Fintype.card_fin,Nat.mul_comm] at le
    exact le.trans (cap (X.image Prod.fst))
  obtain ⟨f,h⟩ := partition Q univ hc
  have hf (j : Fin n) : (fiber f univ j).card ≤ 2 := (h j) ▸ bound j (labels f j)
  have he : ∀ j ∈ (univ : Finset (Fin n)), (fiber f univ j).card = 2 := by
    apply (sum_eq_sum_iff_of_le (fun j _ => hf j)).mp
    rw [sum_fibers,sum_const,card_univ,card_univ,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_fin,smul_eq_mul]
  refine ⟨f,fun j => ?_⟩
  have sz := he j (mem_univ _)
  have r : (q j).r (labels f j) = 2 := (h j).trans sz
  have low := (q j).bound (labels f j)
  rw [r] at low
  exact ⟨sz,le_antisymm (card_image_le.trans sz.le) low,r⟩

omit [NeZero n] in
theorem label_iff (f : Copy n → Fin n) (i j : Fin n) :
    i ∈ labels f j ↔ ∃ k, f (i,k) = j := by
  simp [labels,fiber,Finset.mem_image]

omit [NeZero n] in
theorem orient_copies (f : Copy n → Fin n)
    (sz : ∀ j, (fiber f univ j).card = 2) (sz' : ∀ j, (labels f j).card = 2) :
    ∃ a b : Equiv.Perm (Fin n), ∀ j, a j ≠ b j ∧ labels f j = {a j,b j} := by
  classical
  let rel (i j : Fin n) := i ∈ labels f j
  have hall : ∀ s : Finset (Fin n), s.card ≤
      (univ.filter fun j => ∃ i ∈ s, rel i j).card := by
    intro s
    let B := univ.filter fun j => ∃ i ∈ s, rel i j
    have sub : s ×ˢ (univ : Finset (Fin 2)) ⊆ univ.filter (fun x => f x ∈ B) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,x.1,(mem_product.mp hx).1,
        (label_iff _ _ _).mpr ⟨x.2,rfl⟩⟩⟩
    have h := card_le_card sub
    rw [card_product,card_univ,Fintype.card_fin, ← sum_card_fiberwise_eq_card_filter] at h
    change s.card * 2 ≤ ∑ j ∈ B, (fiber f univ j).card at h
    rw [sum_const_nat (m := 2) (fun j _ => sz j)] at h
    change s.card ≤ B.card
    omega
  obtain ⟨g,ginj,hg⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective rel).mp
    (by convert hall using 1; congr!)
  let a := (Equiv.ofBijective g (Finite.injective_iff_bijective.mp ginj)).symm
  have ha (j) : a j ∈ labels f j := by
    have eq : g (a j) = j := a.symm_apply_apply j
    have h := hg (a j)
    rwa [eq] at h
  have ex (j) : ∃ t, t ≠ a j ∧ labels f j = {a j,t} := by
    obtain ⟨x,y,hne,he⟩ := card_eq_two.mp (sz' j)
    have h := ha j
    rw [he,mem_insert,mem_singleton] at h
    rcases h with hx|hy
    · exact ⟨y,hx.symm ▸ hne.symm,by rw [hx,he]⟩
    · exact ⟨x,by rwa [hy],by rw [hy,he,pair_comm]⟩
  choose b hb using ex
  have inj : Function.Injective b := by
    intro i j e
    have h1 : b i ∈ labels f i := by rw [(hb i).2]; simp
    have h2 : b i ∈ labels f j := by rw [e,(hb j).2]; simp
    have h3 : b i ∈ labels f (a.symm (b i)) := by simpa using ha (a.symm (b i))
    obtain ⟨k,hk⟩ := (label_iff _ _ _).mp h1
    obtain ⟨l,hl⟩ := (label_iff _ _ _).mp h2
    obtain ⟨m,hm⟩ := (label_iff _ _ _).mp h3
    have ne1 : k ≠ m := by
      rintro rfl
      exact (hb i).1 (by exact ((congrArg a (hk.symm.trans hm)).trans (a.apply_symm_apply _)).symm)
    have ne2 : l ≠ m := by
      rintro rfl
      exact (hb j).1 (by exact e.symm.trans ((congrArg a (hl.symm.trans hm)).trans (a.apply_symm_apply _)).symm)
    have ke : k = l := by omega
    rw [← hk,← hl,ke]
  exact ⟨a,Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj),
    fun j => ⟨(hb j).1.symm,(hb j).2⟩⟩

theorem normalized (bound : ∀ j X, (q j).r X ≤ 2)
    (cap : ∀ X, 2 * X.card ≤ ∑ j, (q j).r X) :
    ∃ a p : Equiv.Perm (Fin n), ∀ j, p j ≠ j ∧ (q j).r {a j,a (p j)} = 2 := by
  obtain ⟨f,h⟩ := doubled q bound cap
  obtain ⟨a,b,he⟩ := orient_copies f (fun j => (h j).1) (fun j => (h j).2.1)
  refine ⟨a,b.trans a.symm,fun j => ⟨?_,?_⟩⟩
  · intro hj
    exact (he j).1 (by simpa using congrArg a hj.symm)
  · simpa only [Equiv.trans_apply, Equiv.apply_symm_apply, (he j).2] using (h j).2.2

end Rota.RankFn
