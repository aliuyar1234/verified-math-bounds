import ShortestCycleCover.RatTools

namespace ShortestCycleCover.Cubic

/-- Count the crossing spokes first on the pentagon side, then on the other side. -/
theorem incidence (n p a b cross : Nat) (inside : 5*p=2*a+cross)
    (outside : 3*n=15*p+cross+2*b) : 20*p+2*b=3*n+2*a := by omega

theorem clean_count (p clean links dirty a b : Nat)
    (cover : p ≤ clean+links+dirty) (ends : links ≤ 2*a) (ports : dirty ≤ 4*b) :
    p ≤ clean+2*a+4*b := by omega

/-- Remove the chosen pentagon and the clean pentagons which share a neighbor.
    The input list consists of distinct pentagons. The predicate is applied on
    each remaining list, so the resulting witnesses are genuinely independent. -/
theorem greedy {α : Type} (conflicts : α → α → Bool) (bound : Nat)
    (xs : List α) (deg : ∀ a ∈ xs, (xs.filter (conflicts a)).length ≤ bound) :
    ∃ ys : List α, ys.Sublist xs ∧ ys.Pairwise (fun a b => conflicts a b = false) ∧
      xs.length ≤ (bound+1)*ys.length := by
  cases xs with
    | nil => exact ⟨[], .slnil, .nil, by simp⟩
    | cons a xs =>
      let keep := xs.filter (fun b => !(conflicts a b))
      have sub : keep.Sublist xs := List.filter_sublist
      have shorter : keep.length < (a::xs).length := by
        have := sub.length_le; simp; omega
      have kdeg (b : α) (hb : b ∈ keep) : (keep.filter (conflicts b)).length ≤ bound := by
        exact Nat.le_trans ((sub.cons a).filter (conflicts b)).length_le
          (deg b (List.mem_cons_of_mem _ (sub.subset hb)))
      obtain ⟨ys,hy,hp,hn⟩ := greedy conflicts bound keep kdeg
      refine ⟨a :: ys, (hy.trans sub).cons_cons _, List.pairwise_cons.mpr ⟨?_, hp⟩, ?_⟩
      · intro b hb
        have := (List.mem_filter.mp (hy.subset hb)).2
        simpa using this
      · have d := deg a (by simp)
        have hd : (xs.filter (conflicts a)).length ≤ bound :=
          Nat.le_trans (((List.Sublist.refl xs).cons a).filter (conflicts a)).length_le d
        have split (t : List α) :
            t.length = (t.filter (conflicts a)).length + (t.filter (fun b => !(conflicts a b))).length := by
          induction t with
          | nil => rfl
          | cons b t ht => cases h : conflicts a b <;> simp [h] <;> omega
        have hs := split xs
        change xs.length+1 ≤ (bound+1)*(ys.length+1)
        change xs.length = _ + keep.length at hs
        rw [Nat.mul_add]; omega

termination_by xs.length

theorem center_bound (p clean t a b : Nat)
    (unclean : p ≤ clean+2*a+4*b) (greedyBound : clean ≤ 11*t) :
    p ≤ 11*t+2*a+4*b := by omega

/-- All edge weights are in fifteenths. Bit i marks a drop on spoke i. -/
def dropAt (mask : Fin 32) (v : Fin 5) : Bool := mask.val.testBit v.val

def contribution (v e : Fin 5) : Int :=
  if (e.val+5-v.val)%5 ∈ [0,2,4] then 1 else -1

def noncenterRim (mask : Fin 32) (e : Fin 5) : Int :=
  5 + ((List.finRange 5).map fun v => if dropAt mask v then contribution v e else 0).sum

def noncenterSpoke (mask : Fin 32) (v : Fin 5) : Int := if dropAt mask v then 3 else 5
def prev (v : Fin 5) : Fin 5 := ⟨(v.val+4)%5, Nat.mod_lt _ (by decide)⟩
def centerSpoke (v : Fin 5) : Int := if v.val < 2 then 5 else 9
def centerRim (e : Fin 5) : Int := if e.val = 0 then 7 else 3

theorem noncenter_weights : ∀ (mask : Fin 32) (v : Fin 5),
    noncenterSpoke mask v + noncenterRim mask v + noncenterRim mask (prev v) = 15 ∧
    3 ≤ noncenterRim mask v ∧ 3 ≤ noncenterSpoke mask v := by decide

def fiveBitMask (a b c d e : Bool) : Fin 32 :=
  ⟨(a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat)%32,Nat.mod_lt _ (by decide)⟩

def maskOf (f : Fin 5 → Bool) := fiveBitMask (f 0) (f 1) (f 2) (f 3) (f 4)

theorem maskOf_exact (f : Fin 5 → Bool) (v : Fin 5) : dropAt (maskOf f) v=f v := by
  have lookup : ∀ a b c d e : Bool, ∀ i : Fin 5, dropAt (fiveBitMask a b c d e) i =
      (if i=0 then a else if i=1 then b else if i=2 then c else if i=3 then d else e) := by decide
  rw [maskOf,lookup]
  have h : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
  rcases h with h|h|h|h|h <;> subst v <;> simp

theorem all_spoke_subsets (f : Fin 5 → Bool) (v : Fin 5) :
    (if f v then (3:Int) else 5)+noncenterRim (maskOf f) v+noncenterRim (maskOf f) (prev v)=15 ∧
    3 ≤ noncenterRim (maskOf f) v := by
  have h := noncenter_weights (maskOf f) v
  simpa only [noncenterSpoke,maskOf_exact] using And.intro h.1 h.2.1

theorem center_weights : ∀ v : Fin 5,
    centerSpoke v + centerRim v + centerRim (prev v) = 15 ∧
    3 ≤ centerSpoke v ∧ 3 ≤ centerRim v := by decide

theorem outside_weights (raised : Bool) :
    let w : Int := if raised then 9 else 5
    let x : Int := if raised then 3 else 5
    w + x + x = 15 ∧ 3 ≤ x ∧ 3 ≤ w := by cases raised <;> decide

theorem center_difference :
    let sum : Rat := ((List.finRange 5).map centerSpoke).sum
    let smallest : Rat := centerSpoke 0
    (sum/15-1)/4 - smallest/15 = 1/30 := by
  have t : ((List.finRange 5).map centerSpoke).sum = 37 := by decide
  have v : centerSpoke 0 = 5 := by decide
  dsimp only; rw [t, v]; grind

/-- Uniform spoke means give a selection probability of at most one sixth. -/
theorem selected_probability (one three five : Rat) (h₃ : 0 ≤ three)
    (mass : one+three+five=1) (mean : one+3*three+5*five=5/3) :
    five ≤ 1/6 ∧ 1/6-five=three/2 := by grind

theorem pentagon_mean (p a b n t μ : Rat)
    (inc : 20*p=3*n+2*a-2*b) (greed : p-2*a-4*b ≤ 11*t)
    (spokes : μ ≤ p/6-a/15-t/30) :
    μ ≤ (27/1100)*n-(73*a+7*b)/1650 := by grind

theorem cyclic_coefficient (L m n a b μ : Rat)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (vertices : 3*n=2*m)
    (count : μ ≤ (27/1100)*n-(73*a+7*b)/1650)
    (covers : L ≤ 14*m/9+(2/3)*μ) : L ≤ (3877/2475)*m := by grind

theorem below_forty_seven_thirtieths :
    (47/30 : Rat)-3877/2475=1/4950 ∧ (3877/2475 : Rat)<47/30 := by grind

theorem connected_additive (L m μ q p : Rat)
    (q0 : 0 ≤ q) (pentagons : p ≤ 2*m/15) (cap : μ ≤ p/6)
    (active : μ ≤ p*q) (cost : L ≤ 14*m/9+(2/3)*μ-2*q) :
    L ≤ max (14*m/9) (212*m/135-1/3) := by
  by_cases small : p ≤ 3
  · have := Rat.mul_le_mul_of_nonneg_right small q0
    exact Rat.le_trans (by grind : L ≤ 14*m/9) (by grind)
  · by_cases large : 1/6 ≤ q
    · exact Rat.le_trans (by grind : L ≤ 212*m/135-1/3) (by grind)
    · have h : 0 ≤ (p-3)*(1/6-q) := Rat.mul_nonneg (by grind) (by grind)
      exact Rat.le_trans (by grind : L ≤ 212*m/135-1/3) (by grind)

def fig3A (n5 n9 n6 : Rat) : Rat := 12*n5+22*n9+14*n6
def fig3B (n5 n9 n6 : Rat) : Rat := (25/2)*n5+(41/2)*n9+14*n6
def fig3V (n5 n9 n6 : Rat) : Rat := 5*n5+9*n9+6*n6

theorem fig3_unrestricted (w : Rat) :
    fig3V 3 1 11 = 90 ∧ 3 = fig3V 3 1 11/30 ∧
    fig3A 3 1 11 = 212 ∧ fig3B 3 1 11 = 212 ∧
    (w*fig3A 3 1 11+(1-w)*fig3B 3 1 11)/(3*fig3V 3 1 11/2)=212/135 := by
  simp only [fig3V, fig3A, fig3B]; grind

theorem fig3_cyclic (w : Rat) :
    fig3V 3 1 16 = 120 ∧ 3 = fig3V 3 1 16/40 ∧
    fig3A 3 1 16 = 282 ∧ fig3B 3 1 16 = 282 ∧
    (w*fig3A 3 1 16+(1-w)*fig3B 3 1 16)/(3*fig3V 3 1 16/2)=47/30 := by
  simp only [fig3V, fig3A, fig3B]; grind

end ShortestCycleCover.Cubic
