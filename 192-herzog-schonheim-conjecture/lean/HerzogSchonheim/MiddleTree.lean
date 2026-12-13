module

public import HerzogSchonheim.MiddleCost
import all HerzogSchonheim.TailTree

/-! # A split by intersecting supports, followed by thresholds for the smallest mark -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Middle
open Finset Subgroup Table
open scoped Classical Pointwise
variable {n p : ℕ} {D M : Finset ℕ} {β : ℚ}

inductive Tree
  | finish (l : List ℕ) (rows : List (ℕ × List ℕ))
  | split (s : List ℕ) (left right : Tree)

noncomputable def Tree.check (S : List ℕ) (b : ℚ) : Tree → List ℕ → Bool
  | .finish l rows, R =>
    R.all (fun r => l.any (fun a => decide (a ∣ 16*r ∧ moved false a ≤ moved false r))) &&
    test false b l (prune (join R S)) 1 rows
  | .split s u v, R => u.check S b (prune (join R s)) &&
      v.check S b (prune (join R ([2,3,5,7].filter (fun a => a ∉ s))))

theorem Tree.sound (h : Last n p) (W : Data D M β) {b : ℚ} (hb : b ≤ β)
    {R S : List ℕ} {T : Tree} (ht : T.check S b R = true)
    (hr : ∀ d ∈ D, ByList R d) (hs : ∀ d ∈ M, ByList S d) : Cost n false D M β := by
  induction T generalizing R with
  | finish l rows =>
    rw [Tree.check,Bool.and_eq_true] at ht
    refine test_sound h W hb ht.2 ?_ (fun d hd => join_sound (hr d (W.sub hd)) (hs d hd))
      (fun d hd => W.pos d (W.sub hd))
    intro d hd
    obtain ⟨r,hu,hrd⟩ := hr _ hd
    obtain ⟨a,ha,hh⟩ := List.any_eq_true.mp (List.all_eq_true.mp ht.1 r hu)
    obtain ⟨h1,h2⟩ := of_decide_eq_true hh
    have hp := Nat.pos_of_dvd_of_pos hrd (W.pos _ hd)
    exact .inr ⟨a,ha,fun x hx => extended_shift n hp h1 h2 x (pass_dvd hp (W.pos _ hd) hrd x hx)⟩
  | split s u v ih il =>
    rw [Tree.check,Bool.and_eq_true] at ht
    by_cases he : ∀ d ∈ D, ByList s d
    · exact ih ht.1 (fun d hd => join_sound (hr _ hd) (he _ hd))
    push Not at he
    obtain ⟨e,he,hn⟩ := he
    apply il ht.2
    intro d hd
    obtain ⟨q,hq,hqd,hqe⟩ := W.shared d hd e he
    exact join_sound (hr _ hd) ⟨q,List.mem_filter.mpr ⟨hq,decide_eq_true
      (fun hu => hn ⟨q,hu,hqe⟩)⟩,hqd⟩

end HerzogSchonheim.Exponents.Middle
