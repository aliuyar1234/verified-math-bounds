import FugledeCyclic.Defs

namespace FugledeCyclic
open Finset
variable {p n m j x y : ℕ}

def dig (p n j x : ℕ) := x / p ^ (n - j) % p

theorem modEq_step {k : ℕ} (h : x ≡ y [MOD p^k])
    (hd : x / p^k % p = y / p^k % p) : x ≡ y [MOD p^(k+1)] := by
  rw [pow_succ]
  show x % (p^k * p) = y % (p^k * p)
  calc
    _ = _ := (Nat.mod_add_div (x % (p^k * p)) (p^k)).symm
    _ = _ := by
      rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, hd, show x % p^k = y % p^k from h,
        ← Nat.mod_mul_right_mod y (p^k) p, ← Nat.mod_mul_right_div_self y (p^k) p,
        Nat.mod_add_div]

theorem modEq_of_dig (h : ∀ i ∈ Icc 1 n, dig p n i x = dig p n i y) :
    x ≡ y [MOD p^n] := by
  suffices ∀ k ≤ n, x ≡ y [MOD p^k] from this n le_rfl
  intro k hk
  induction k with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ k ih =>
    apply modEq_step (ih (by omega))
    simpa [dig, show n - (n-k) = k by omega] using h (n-k) (mem_Icc.mpr (by omega))

theorem dig_mod (hj : j ∈ Icc 1 n) (p x : ℕ) :
    dig p n j (x % p^n) = dig p n j x := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  unfold dig
  rw [← Nat.mod_mul_right_div_self, ← pow_succ, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega)),
    pow_succ, Nat.mod_mul_right_div_self]

def digitCode (hp : 0 < p) (n : ℕ) (J : Finset ℕ) (x : ℕ) (i : J) : Fin p :=
  ⟨dig p n i.val x, Nat.mod_lt _ hp⟩

theorem digitCode_bijective (hp : 0 < p) (n : ℕ) :
    Function.Bijective (fun x : Fin (p^n) => digitCode hp n (Icc 1 n) x.val) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y he
    have h : x.val ≡ y.val [MOD p^n] := modEq_of_dig fun i hi =>
      congrArg Fin.val (congrFun he ⟨i,hi⟩)
    exact Fin.ext ((Nat.mod_eq_of_lt x.isLt).symm.trans (Eq.trans h (Nat.mod_eq_of_lt y.isLt)))
  · simp [Nat.card_Icc]

theorem mem_digitSet {J : Finset ℕ} : x ∈ digitSet p n J ↔
    x < p^n ∧ ∀ j ∈ J, dig p n j x = 0 := by
  simp [digitSet, dig]

theorem digitSet_card (hp : 0 < p) {J : Finset ℕ} (hJ : J ⊆ Icc 1 n) :
    (digitSet p n J).card = p ^ (n - J.card) := by
  let S := Icc 1 n \ J
  have hc : S.card = n - J.card := by simp [S, card_sdiff_of_subset hJ, Nat.card_Icc]
  have hb : Function.Bijective (fun x : digitSet p n J => digitCode hp n S x.val) := by
    constructor
    · intro x y he
      obtain ⟨hx, hx'⟩ := mem_digitSet.mp x.property
      obtain ⟨hy, hy'⟩ := mem_digitSet.mp y.property
      have h : x.val ≡ y.val [MOD p^n] := by
        apply modEq_of_dig
        intro i hi
        by_cases h : i ∈ J
        · exact (hx' i h).trans (hy' i h).symm
        · exact congrArg Fin.val (congrFun he ⟨i,mem_sdiff.mpr ⟨hi,h⟩⟩)
      exact Subtype.ext ((Nat.mod_eq_of_lt hx).symm.trans (Eq.trans h (Nat.mod_eq_of_lt hy)))
    · intro f
      let F : ↥(Icc 1 n) → Fin p := fun i =>
        if h : i.val ∈ S then f ⟨i.val,h⟩ else ⟨0,hp⟩
      obtain ⟨x,hx⟩ := (digitCode_bijective hp n).2 F
      have hw : x.val ∈ digitSet p n J := by
        refine mem_digitSet.mpr ⟨x.isLt, fun i hi => ?_⟩
        have hn : i ∉ S := fun h => (mem_sdiff.mp h).2 hi
        have e := congrArg Fin.val (congrFun hx ⟨i,hJ hi⟩)
        simpa [F,hn,digitCode] using e
      refine ⟨⟨x.val,hw⟩, ?_⟩
      funext i
      have e := congrFun hx ⟨i.val,(mem_sdiff.mp i.property).1⟩
      simpa [F,i.property,digitCode] using e
  simpa [Fintype.card_fun, hc] using Fintype.card_congr (Equiv.ofBijective _ hb)

end FugledeCyclic
