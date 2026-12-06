import CoveringSystems.Patterns

namespace CoveringSystems
open PrimeStage

namespace Pattern

def stage (b : PrimeStage) (cs : List (Pattern (b::bs))) : ResidueStage :=
  ⟨b.prime^(b.depth+1), Nat.pow_pos (by have := b.oneLt; omega), cs.filterMap rawNow, b.δ, b.δNonneg, b.delta_lt⟩

/-- The current modulus is coprime to all previously exposed coordinates. -/
def Separated (stride : Nat) : List PrimeStage → Prop
  | [] => True
  | b::bs => b.prime.Coprime stride ∧ Separated (stride*b.prime^(b.depth+1)) bs

def CoversAt {bs : List PrimeStage} (cs : List (Pattern bs)) (stride s : Nat) : Prop :=
  ∀ n : Int, (stride : Int) ∣ n-s → ∃ c ∈ cs, c.holds n

private theorem current_load {b bs} (cs : List (Pattern (b::bs))) {stride : Nat} (hc : b.prime.Coprime stride)
    (s : Nat) : ((stage b cs).step stride).load s ≤ vector cs none := by
  let E := (stage b cs).fibre stride s
  have pos : Positive E := ((stage b cs).step stride).positive s
  have h0 : mass E (fun _ => 0) = 0 := by
    have hh := mass_mul_right E (fun _ => 1) 0
    simpa only [Rat.mul_zero] using hh
  suffices hh : ∀ ds : List (Pattern (b::bs)), mass E (fun t => flag ((ds.filterMap rawNow).any
    (fun p => decide (ResidueStage.Hits p t)))) ≤ vector ds none from hh cs
  intro ds
  induction ds with
  | nil => change mass E (fun _ => 0) ≤ 0; rw [h0]; exact Rat.le_refl
  | cons c ds ih =>
    cases c with
    | later e r z => simpa [rawNow,vector,column,Rat.zero_add] using ih
    | here e r =>
      let h := b.prime^(e.val+1)
      have hn : 0 < h := Nat.pow_pos (by have := b.oneLt; omega)
      have he := Nat.pow_dvd_pow b.prime (Nat.succ_le_succ (Nat.le_of_lt_succ e.isLt))
      have hc1 := (stage b cs).uniform_cylinder hn (hc.pow_left _) he s r
      have cancel : (h : Rat)*b.u^(e.val+1) = 1 := PrimeStep.power_inv_cancel (by have := b.oneLt; omega) _
      have hf : mass E (fun t => flag (decide (ResidueStage.Hits (h,r) t))) ≤ b.u^(e.val+1) := by
        apply Rat.le_of_mul_le_mul_left (c := (h : Rat)) _ (Rat.natCast_pos.mpr hn)
        rwa [cancel]
      let f := fun t => decide (ResidueStage.Hits (h,r) t)
      let g := fun t => (ds.filterMap rawNow).any (fun p => decide (ResidueStage.Hits p t))
      have H := mass_mono pos (f := fun t => flag (f t || g t))
        (g := fun t => flag (f t) + flag (g t)) (fun t => by cases f t <;> cases g t <;> simp [flag] <;> grind)
      rw [mass_add] at H
      change mass E (fun t => flag (f t || g t)) ≤ b.u^(e.val+1) + vector ds none
      change mass E (fun t => flag (g t)) ≤ _ at ih
      change mass E (fun t => flag (f t)) ≤ _ at hf
      grind only

private theorem hit_of_later {d N t : Nat} {n r : Int} (hd : d ∣ N) (hn : (N : Int) ∣ n-t)
    (h : (d : Int) ∣ n-r) : ResidueStage.Hits (d,r) t := by
  have H := Int.dvd_trans (Int.ofNat_dvd.mpr hd) hn
  unfold ResidueStage.Hits
  rw [show (t : Int)-r=(n-r)-(n-t) by omega]
  exact Int.dvd_sub h H

private theorem remaining_cover {b bs} {cs : List (Pattern (b::bs))} {stride s i : Nat}
    (cov : CoversAt cs stride s)
    (miss : ((stage b cs).step stride).hit s (s+stride*i) = false) :
    CoversAt (cs.filterMap (after (residueTest b.prime (s+stride*i)))) (stride*b.prime^(b.depth+1)) (s+stride*i) := by
  intro n hn
  have h1 := Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_mul_right stride _)) hn
  have ht : (stride : Int) ∣ ((s+stride*i : Nat) : Int)-s := by refine ⟨(i : Int), ?_⟩; simp; omega
  have he : n-s = (n-((s+stride*i : Nat) : Int))+(((s+stride*i : Nat) : Int)-s) := by omega
  obtain ⟨c,hc,hh⟩ := cov n (he ▸ Int.dvd_add h1 ht)
  cases c with
  | here e r =>
    have he := Nat.pow_dvd_pow b.prime (Nat.succ_le_succ (Nat.le_of_lt_succ e.isLt))
    have hz := hit_of_later (Nat.dvd_trans he (Nat.dvd_mul_left ..)) hn hh
    have hf : ((stage b cs).step stride).hit s (s+stride*i) = true := List.any_eq_true.mpr
      ⟨_,List.mem_filterMap.mpr ⟨_,hc,rfl⟩,decide_eq_true hz⟩
    rw [miss] at hf; contradiction
  | later e r z =>
    have he := Nat.pow_dvd_pow b.prime (Nat.le_of_lt_succ e.isLt)
    have hz := hit_of_later (Nat.dvd_trans he (Nat.dvd_mul_left ..)) hn hh.1
    exact ⟨z,List.mem_filterMap.mpr ⟨_,hc,by simp [after,residueTest,hz]⟩,hh.2⟩

/-- Every arithmetic cover forces the finite joint reference potential to reach one.
This includes arbitrary residues and prime powers at each coordinate. -/
theorem one_le_potential {bs : List PrimeStage} (cs : List (Pattern bs)) {stride s : Nat}
    (sep : Separated stride bs) (cov : CoversAt cs stride s) : 1 ≤ potential bs (vector cs) := by
  induction bs generalizing stride s with
  | nil => obtain ⟨c,_,_⟩ := cov s (by simp); cases c
  | cons b bs ih =>
    let R := stage b cs
    let step := R.step stride
    let evalAt := fun t => potential bs (vector (cs.filterMap (after (residueTest b.prime t))))
    have per : ∀ z ∈ step.fibre s, 1 ≤ flag (step.hit s z.1) + evalAt z.1 := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
      change 1 ≤ flag (step.hit s (s+stride*i)) + evalAt (s+stride*i)
      cases h : step.hit s (s+stride*i) with
      | true => have := potential_nonneg (vector_nonneg (cs.filterMap (after (residueTest b.prime (s+stride*i)))))
                change 1 ≤ flag true + _; simp [flag]; dsimp [evalAt]; grind only
      | false => have hh := ih _ sep.2 (remaining_cover cov h)
                 simp [evalAt,flag,Rat.zero_add]; exact hh
    have lower := step.average_mono_on s (f := fun _ => 1) (g := fun t => flag (step.hit s t) + evalAt t) per
    rw [step.average_one, step.average_add, step.average_hit] at lower
    let base := vector (cs.filterMap (after zeroTest))
    let L := vector cs none
    have upper := PrimeStep.residue_step (potential_dc bs) R b.oneLt sep.1 rfl s (sorted cs)
      (sorted_depth cs) (sorted_order cs) base (vector_nonneg _) L (current_load cs sep.1 s)
    change Fibre.charge step.δ (step.load s) + step.average s (fun t => potential bs
      (PrimeStep.state (sorted cs) (PrimeStep.onResidues b.prime) base t)) ≤
      Bellman.joint b.δ L b.u (potential bs base) (mass (Exponent.positiveLaw b.u b.depth)
        (fun t => potential bs (PrimeStep.state (sorted cs) PrimeStep.onLevels base t))) at upper
    dsimp only [base] at upper
    simp only [actual_after, aligned_after, vector_levels] at upper
    have hbase : base = (fun i => vector cs (some (0,i))) := funext (vector_zero cs)
    change 1 ≤ Bellman.joint b.δ L b.u (potential bs (fun i => vector cs (some (0,i)))) _
    rw [← hbase]
    exact Rat.le_trans lower upper

end Pattern
end CoveringSystems
