module

public import HerzogSchonheim.PsiCount
public import HerzogSchonheim.InnerDouble
import all HerzogSchonheim.PsiBranch
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Splitting intersecting families of prime supports -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Table
open Finset Subgroup
open scoped Classical
variable {n p d : ℕ}

def join (L Q : List ℕ) : List ℕ := L.flatMap (fun x => Q.map (fun q => x.lcm q))

def prune : List ℕ → List ℕ
  | [] => []
  | a::l =>
    let t := prune l
    if t.any (fun b => decide (b ∣ a)) then t else a::t.filter (fun b => decide (¬a ∣ b))

theorem prune_sound (l : List ℕ) (h : ByList l d) : ByList (prune l) d := by
  induction l with
  | nil => simp [ByList] at h
  | cons a l ih =>
    rw [prune]
    by_cases ha : a ∣ d
    · split
      next he =>
        obtain ⟨b,hb,hh⟩ := List.any_eq_true.mp he
        exact ⟨b,hb,(of_decide_eq_true hh).trans ha⟩
      exact ⟨a,List.mem_cons_self,ha⟩
    obtain ⟨b,hb,hd⟩ := h
    obtain ⟨c,hc,he⟩ := ih ⟨b,(List.mem_cons.mp hb).resolve_left (by rintro rfl;contradiction),hd⟩
    split
    · exact ⟨c,hc,he⟩
    exact ⟨c,List.mem_cons_of_mem _ (List.mem_filter.mpr
      ⟨hc,decide_eq_true (fun hn => ha (hn.trans he))⟩),he⟩

theorem join_sound {L Q : List ℕ} (h : ByList L d) (h' : ByList Q d) :
    ByList (prune (join L Q)) d := by
  obtain ⟨a,ha,hd⟩ := h
  obtain ⟨b,hb,he⟩ := h'
  exact prune_sound _ ⟨a.lcm b,List.mem_flatMap.mpr ⟨a,ha,
    List.mem_map.mpr ⟨b,hb,rfl⟩⟩,Nat.lcm_dvd hd he⟩

def cap (p : ℕ) : ℚ := 121/200 * (8/35 * (1-(p:ℚ)⁻¹))

theorem cap_eq {n p : ℕ} (h : Last n p) : cap p = 121/200 * rate n := by
  unfold cap
  rw [rate,h.primes]
  have := h.mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at this
  rcases this with rfl|rfl|rfl|rfl|rfl <;> norm_num

inductive Plan
  | leaf (l : List ℕ)
  | split (s : List ℕ) (left right : Plan)

def rest (p : ℕ) (s : List ℕ) := [p,2,3,5,7].filter (fun a => a ∉ s)

noncomputable def Plan.check (p : ℕ) : Plan → List ℕ → Bool
  | .leaf l, R => decide (amount p l ≤ cap p) &&
      R.all (fun r => l.any (fun a => decide (a ∣ 16*r ∧ moved true a ≤ moved true r)))
  | .split s u v, R => u.check p (prune (join R s)) && v.check p (prune (join R (rest p s)))

variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G}

theorem Plan.sound (W : Inside n p U g) {R : List ℕ} (t : Plan)
    (ht : t.check p R = true) (hr : ∀ i, ByList R (U i).index) : InnerPrice n U := by
  induction t generalizing R with
  | leaf l =>
    rw [Plan.check,Bool.and_eq_true,decide_eq_true_eq] at ht
    refine le_trans (b := density (psi n) l.toFinset id) ?_
      ((amount_upper W.toLast l).trans (ht.1.trans_eq (cap_eq W.toLast)))
    apply avg_mono
    intro x
    refine flag_mono ?_
    rintro ⟨d,hd,hx⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    obtain ⟨r,hr,hri⟩ := hr i
    obtain ⟨a,ha,hh⟩ := List.any_eq_true.mp (List.all_eq_true.mp ht.2 r hr)
    obtain ⟨h1,h2⟩ := of_decide_eq_true hh
    have hp : 0 < (U i).index := Nat.pos_of_ne_zero index_ne_zero_of_finite
    have he := Nat.pos_of_dvd_of_pos hri hp
    exact ⟨a,List.mem_toFinset.mpr ha,Psi.extended_shift n he h1 h2 x (pass_dvd he hp hri x hx)⟩
  | split s u v ih il =>
    rw [Plan.check,Bool.and_eq_true] at ht
    by_cases h : ∀ i, ByList s (U i).index
    · exact ih ht.1 (fun i => join_sound (hr i) (h i))
    push Not at h
    obtain ⟨i,hi⟩ := h
    apply il ht.2
    intro j
    obtain ⟨q,_,hq,hj,he⟩ := W.shared (j := j) (k := i)
    exact join_sound (hr j) ⟨q,List.mem_filter.mpr ⟨hq,decide_eq_true
      (fun hh => hi ⟨q,hh,he⟩)⟩,hj⟩

end HerzogSchonheim.Exponents.Table

