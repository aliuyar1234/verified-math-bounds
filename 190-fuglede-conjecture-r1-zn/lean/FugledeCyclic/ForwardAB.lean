import FugledeCyclic.Size
import FugledeCyclic.TileToSpec

namespace FugledeCyclic
open Finset
variable {N M p n m s t v : ℕ} [NeZero N] [NeZero M] {A B : Finset (ZMod N)}

omit [NeZero N] in
theorem Projects.lift_separated {J : Finset ℕ}
    (h : Projects M A B) (hM : p^n ∣ M) (hs : s ∣ M)
    (hj : J ⊆ Icc 1 n) (ha : Separated p n s J (A.image (red M))) :
    Separated p n s J A := by
  intro x hx y hy hne hxy
  have hr {d : ℕ} (hd : d ∣ M) (x : ZMod N) : (red M x).val % d = x.val % d := by
    rw [red,ZMod.val_natCast,Nat.mod_mod_of_dvd _ hd]
  have hne' : red M x ≠ red M y := fun e => hne (h.1 hx hy e)
  have he : (red M x).val ≡ (red M y).val [MOD s] :=
    (hr hs x).trans (Eq.trans hxy (hr hs y).symm)
  obtain ⟨j,hj',hl,hd⟩ := ha _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) hne' he
  have hpow : p^(n-j) ∣ M := (pow_dvd_pow p (Nat.sub_le n j)).trans hM
  refine ⟨j,hj',(hr hpow x).symm.trans (Eq.trans hl (hr hpow y)),?_⟩
  rw [← dig_mod (hj hj') p (red M x).val, ← dig_mod (hj hj') p (red M y).val,
    hr hM, hr hM, dig_mod (hj hj'), dig_mod (hj hj')] at hd
  exact hd

theorem Projects.complement (hp : p.Prime) (he : N = p^n*s*t)
    (hm : p.Coprime (s*t)) (hs : s ∣ A.card)
    [NeZero (p^n*s)] (h : Projects (p^n*s) A B) :
    TilesWith N A (coreComplement N p n s (pureZeroLevels N p n B)) := by
  have hps := (Nat.coprime_mul_iff_right.mp hm).1
  have hj := red_levels (he.trans (mul_comm ..)) (dvd_mul_right (p^n) s) h.2.1
  have hk := h.2.2.saturated_size hp (n := n) rfl hps (by rwa [card_image_of_injOn h.1])
  rw [card_image_of_injOn h.1,hj] at hk
  apply Separated.tiles hp (he.trans (mul_assoc ..)) hm (pureZeroLevels_subset ..) hk
  apply h.lift_separated (dvd_mul_right ..) (dvd_mul_left ..) (pureZeroLevels_subset ..)
  rw [← hj]
  exact h.2.2.separated hp rfl hps

theorem theoremA_common_complement_odd_unused (hp : p.Prime) (hm : Squarefree m)
    (hcop : p.Coprime m) [NeZero (p^n*m)] {A B : Finset (ZMod (p^n*m))}
    (h : IsSpectralPair (p^n*m) A B) (ho : ¬2 ∣ m / Nat.gcd B.card m) :
    TilesWith (p^n*m) A (commonComplementA p n m B) := by
  let s := Nat.gcd B.card m
  let t := m/s
  have hs : s*t = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hk : t.Coprime A.card := by
    rw [h.2.1]
    simpa [t,s,Nat.gcd_comm] using Nat.coprime_div_gcd_of_squarefree hm (card_pos.mpr h.symm.1).ne'
  have hm' : Squarefree (s*t) := hs.symm ▸ hm
  have hst := Nat.coprime_of_squarefree_mul hm'
  have ht := ((Nat.squarefree_mul hst).mp hm').2
  have hc : p.Coprime (s*t) := hs.symm ▸ hcop
  have he : p^n*m = p^n*s*t := by rw [mul_assoc,hs]
  have : NeZero (p^n*s) := ⟨left_ne_zero_of_mul (he ▸ NeZero.ne (p^n*m) : p^n*s*t ≠ 0)⟩
  have hh := project_squarefree he ht
    (((Nat.coprime_mul_iff_right.mp hc).2.pow_left n).mul_left hst) ho hk h
  exact hh.complement hp he hc (by rw [h.2.1]; exact Nat.gcd_dvd_left ..)

theorem theoremA_odd_cofactor (hp : p.Prime) (hm : Squarefree m) (hcop : p.Coprime m)
    (ho : ¬2 ∣ m) [NeZero (p^n*m)] (A : Finset (ZMod (p^n*m))) :
    IsSpectral (p^n*m) A ↔ Tiles (p^n*m) A := by
  refine ⟨?_,theoremA_tile_to_spectral hp hm hcop⟩
  rintro ⟨B,h⟩
  exact ⟨_,theoremA_common_complement_odd_unused hp hm hcop h
    (fun d => ho (d.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right ..))))⟩

theorem theoremB_projection_odd_squarefree (hcop : p.Coprime (s*t))
    (hst : s.Coprime t) (ht : Squarefree t) (ho : ¬2 ∣ t)
    [NeZero (p^n*s*t)] [NeZero (p^n*s)] {A B : Finset (ZMod (p^n*s*t))}
    (hk : A.card = p^v*s) (h : IsSpectralPair (p^n*s*t) A B) : Projects (p^n*s) A B := by
  have hpt := (Nat.coprime_mul_iff_right.mp hcop).2
  exact project_squarefree rfl ht ((hpt.pow_left n).mul_left hst) ho
    (by rw [hk]; exact ((hpt.pow_left v).mul_left hst).symm) h

theorem theoremB_common_complement_odd_squarefree (hp : p.Prime) (hcop : p.Coprime (s*t))
    (hst : s.Coprime t) (ht : Squarefree t) (ho : ¬2 ∣ t)
    [NeZero (p^n*s*t)] {A B : Finset (ZMod (p^n*s*t))}
    (hk : A.card = p^v*s) (h : IsSpectralPair (p^n*s*t) A B) :
    TilesWith (p^n*s*t) A (commonComplementB p n s t B) := by
  have : NeZero (p^n*s) := ⟨left_ne_zero_of_mul (NeZero.ne (p^n*s*t))⟩
  exact (theoremB_projection_odd_squarefree hcop hst ht ho hk h).complement hp rfl hcop
    (by rw [hk]; exact dvd_mul_left ..)

theorem theoremB_odd_squarefree (hp : p.Prime) (hv : v ≤ n) (hcop : p.Coprime (s*t))
    (hst : s.Coprime t) (ht : Squarefree t) (ho : ¬2 ∣ t)
    [NeZero (p^n*s*t)] {A : Finset (ZMod (p^n*s*t))} (hk : A.card = p^v*s) :
    IsSpectral (p^n*s*t) A ↔ Tiles (p^n*s*t) A := by
  refine ⟨?_,theoremB_tile_to_spectral hp hv hst hcop hk⟩
  rintro ⟨B,h⟩
  exact ⟨_,theoremB_common_complement_odd_squarefree hp hcop hst ht ho hk h⟩

end FugledeCyclic
