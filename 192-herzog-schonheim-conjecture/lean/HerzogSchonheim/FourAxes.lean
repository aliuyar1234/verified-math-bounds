module

public import HerzogSchonheim.InnerResult
import Mathlib.Tactic.NormNum

/-! # The unused coordinate in a family of indices prime to the fifth prime -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Table
open Theta Finset
open scoped Classical
variable {n p : ℕ}

theorem perm_density {c d : Box} (h : c.Perm d) (l : List ℕ) :
    density c l.toFinset id = density d l.toFinset id := by
  induction h generalizing l with
  | nil => rfl
  | cons a _ ih => exact cons_eq ih a _
  | swap a b c =>
    let F (x y : Point) := avg c fun z =>
      flag (∃ i ∈ l, b.level i ≤ x.headD 0 ∧ a.level i ≤ y.headD 0 ∧ Pass c i z)
    have he := avg_comm [b] [a] F
    simp only [F,avg,List.headD_cons] at he
    simpa only [density,avg,Pass,List.mem_toFinset,id_eq,and_left_comm] using he
  | trans _ _ ih ih' => exact (ih l).trans (ih' l)

noncomputable def fourBox (n : ℕ) : Box := [first n false,five n,plain n 3,plain n 7]

theorem four_perm (h : Last n p) : (theta n).Perm (plain n p :: fourBox n) := by
  have hh : (n.primeFactors.erase 2).erase 5 = [p,3,7].toFinset := by
    ext k
    rw [h.primes]
    have := h.large
    simp
    omega
  have hn : [p,3,7].Nodup := by have := h.large;simp;omega
  rw [theta,ordinary,hh]
  have ht := (List.toFinset_toList hn).map (plain n)
  refine ((ht.cons (five n)).cons (first n false)).trans ?_
  exact ((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _)

theorem four_upper (h : Last n p) (l : List ℕ) :
    density (theta n) l.toFinset id ≤ density (fourBox n) l.toFinset id := by
  rw [perm_density (four_perm h),density,avg]
  refine le_trans ?_ (geo_const (plain n p).r (plain n p).cap
    (density (fourBox n) l.toFinset id)).le
  apply geo_mono (plain n p).pos (plain n p).lt
  intro j
  apply avg_mono
  intro x
  exact flag_mono (by rintro ⟨i,hi,hu⟩;exact ⟨i,hi,hu.2⟩)

theorem four_equal (h : Last n p) {ι : Type*} {S : Finset ι} {d : ι → ℕ}
    (hd : ∀ i ∈ S, ¬p ∣ d i) : density (theta n) S d = density (fourBox n) S d := by
  let l := (S.image d).toList
  have he (c : Box) : density c S d = density c l.toFinset id := by
    simp [l,density]
  rw [he,he (fourBox n),perm_density (four_perm h),← he,← he,density,avg]
  refine Eq.trans ?_ (geo_const (plain n p).r (plain n p).cap (density (fourBox n) S d))
  apply congrArg (geometric _ _)
  funext j
  apply congrArg (avg _)
  funext x
  apply congrArg flag
  apply propext
  refine ⟨by rintro ⟨i,hi,hu⟩;exact ⟨i,hi,hu.2⟩,?_⟩
  rintro ⟨i,hi,hu⟩
  exact ⟨i,hi,show (plain n p).level (d i) ≤ j ∧ Pass (fourBox n) (d i) x from
    ⟨by change (d i).factorization p ≤ j;rw [Nat.factorization_eq_zero_of_not_dvd (hd i hi)];omega,hu⟩⟩

theorem four_base (n : ℕ) : base (fourBox n) = 6/35 := by
  norm_num [fourBox,first,five,plain,axis,base]

theorem four_fit (h : Last n p) {d : ℕ} (hd : d ∣ n) (hp : ¬p ∣ d) :
    Fits (fourBox n) d ∧ wt (fourBox n) d = (d:ℚ)⁻¹ := by
  obtain ⟨hf,hw⟩ := h.th.2 d hd
  refine ⟨fun a ha => hf a ((four_perm h).mem_iff.mpr (List.mem_cons_of_mem _ ha)),?_⟩
  have he := ((four_perm h).map (fun a => a.r ^ a.level d)).prod_eq
  change wt (theta n) d = (plain n p).r ^ d.factorization p * wt (fourBox n) d at he
  rwa [hw,Nat.factorization_eq_zero_of_not_dvd hp,pow_zero,one_mul,eq_comm] at he

noncomputable def fourLevels (d : ℕ) : Point :=
  [moved false d,d.factorization 5,d.factorization 3,d.factorization 7]

noncomputable def fourAmount (l : List ℕ) := tally [1/2,2/5,1/3,1/7] (l.map fourLevels)

theorem four_amount (h : Last n p) (l : List ℕ) : density (theta n) l.toFinset id ≤ fourAmount l := by
  have hr : (fourBox n).map Axis.r = [1/2,2/5,1/3,1/7] := by
    norm_num [fourBox,first,five,plain,axis]
  rw [fourAmount,← hr]
  exact (four_upper h l).trans (tally_upper (fourBox n) l)

end HerzogSchonheim.Exponents.Table

