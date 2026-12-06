import CoveringSystems.Sieve
import CoveringSystems.Period

namespace CoveringSystems

structure ResidueStage where
  width : Nat
  positive : 0 < width
  classes : List (Nat × Int)
  δ : Rat
  δNonneg : 0 ≤ δ
  δLt : δ < 1

namespace ResidueStage

def fibre (b : ResidueStage) (stride s : Nat) : List (Nat × Rat) :=
  (List.range b.width).map (fun i => (s + stride*i, (b.width : Rat)⁻¹))

private theorem uniform_total (xs : List α) (f : α → σ) (w : Rat) :
    mass (xs.map (fun x => (f x,w))) (fun _ => 1) = (xs.length : Rat) * w := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih => simp [mass, ih]; grind

def Hits (p : Nat × Int) (n : Nat) : Prop := (p.1 : Int) ∣ (n : Int) - p.2

instance (p : Nat × Int) (n : Nat) : Decidable (Hits p n) := inferInstanceAs (Decidable (_ ∣ _))

def step (b : ResidueStage) (stride : Nat) : SieveStep Nat where
  fibre := b.fibre stride
  positive := by
    intro s z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr b.positive))
  total := by
    intro s
    unfold fibre
    rw [uniform_total, List.length_range]
    exact Rat.mul_inv_cancel _ (by have := b.positive; simp; omega)
  hit := fun _ n => b.classes.any (fun p => decide (Hits p n))
  δ := b.δ
  δNonneg := b.δNonneg
  δLt := b.δLt

def steps (stride : Nat) : List ResidueStage → List (SieveStep Nat)
  | [] => []
  | b :: bs => b.step stride :: steps (stride*b.width) bs

def Valid (stride : Nat) : List ResidueStage → Prop
  | [] => True
  | b :: bs => (∀ p ∈ b.classes, p.1 ∣ stride*b.width) ∧ Valid (stride*b.width) bs

private theorem hit_period {p : Nat × Int} {n t d : Nat} (hd : p.1 ∣ d)
    (hne : (d : Int) ∣ (n : Int) - t) (hn : Hits p n) : Hits p t := by
  have h := Int.dvd_trans (Int.ofNat_dvd.mpr hd) hne
  have eq : (t : Int)-p.2 = ((n : Int)-p.2) - ((n : Int)-t) := by omega
  unfold Hits at *
  rw [eq]
  exact Int.dvd_sub hn h

/-- A missed path supplies one integer missing every tested congruence class. -/
private theorem witness {bs : List ResidueStage} {stride s : Nat} (hv : Valid stride bs)
    (miss : ¬PathCovered (steps stride bs) s) : ∃ n : Nat, (stride : Int) ∣ (n : Int)-s ∧
      ∀ p ∈ bs.flatMap classes, ¬Hits p n := by
  induction bs generalizing stride s with
  | nil => exact ⟨s, by simp, by simp⟩
  | cons b bs ih =>
    have he : ∃ z ∈ b.fibre stride s, (b.step stride).hit s z.1 ≠ true ∧
        ¬PathCovered (steps (stride*b.width) bs) z.1 := by
      apply Classical.byContradiction
      intro h
      apply miss
      intro z hz
      exact Classical.or_iff_not_imp_left.mpr (fun hm => Classical.byContradiction
        (fun ht => h ⟨z, hz, hm, ht⟩))
    obtain ⟨z, hz, hhit, htail⟩ := he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    obtain ⟨n, hd, hn⟩ := ih hv.2 htail
    have hdiv : (stride : Int) ∣ ((stride*b.width : Nat) : Int) :=
      Int.ofNat_dvd.mpr (Nat.dvd_mul_right ..)
    have hs : (stride : Int) ∣ ((s + stride*i : Nat) : Int) - (s : Int) := by
      refine ⟨(i : Int), ?_⟩
      simp <;> omega
    refine ⟨n, ?_, ?_⟩
    · have h := Int.dvd_add (Int.dvd_trans hdiv hd) hs
      have eq : (n : Int) - s = ((n : Int)-(s+stride*i : Nat)) +
          ((s+stride*i : Nat)-(s : Int)) := by omega
      rw [eq]; exact h
    · intro p hp h
      rw [List.flatMap_cons, List.mem_append] at hp
      rcases hp with hb | ht
      · exact hhit (List.any_eq_true.mpr ⟨p,hb, decide_eq_true (hit_period (hv.1 p hb) hd h)⟩)
      · exact hn p ht h

/-- The arithmetic covering hypothesis forces the distortion charge for every valid schedule. -/
theorem charge_of_integer_cover {bs : List ResidueStage} {S : List (Nat × Int)}
    (hv : Valid 1 bs) (includeAll : S ⊆ bs.flatMap classes)
    (hc : ∀ n : Int, ∃ p ∈ S, (p.1 : Int) ∣ n-p.2) :
    1 ≤ coveringCharge (steps 1 bs) 0 := by
  apply one_le_coveringCharge
  apply Classical.byContradiction
  intro h
  obtain ⟨n, _, hn⟩ := witness hv h
  obtain ⟨p, hp, hd⟩ := hc n
  exact hn p (includeAll hp) hd

end ResidueStage
end CoveringSystems
