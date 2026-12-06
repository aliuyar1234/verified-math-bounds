import CoveringSystems.Schedule

namespace CoveringSystems.DivisorModel
open PrimeStage Pattern

private theorem sum_append (xs ys : List Rat) : (xs++ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp [Rat.zero_add]
  | cons x xs ih => simp only [List.cons_append,List.sum_cons,ih,Rat.add_assoc]

private theorem sum_flat (xs : List α) (f : α → List β) (g : β → Rat) :
    ((xs.flatMap f).map g).sum = (xs.map (fun x => ((f x).map g).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem sum_zero (xs : List α) : (xs.map (fun _ => (0 : Rat))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih,Rat.zero_add]

private theorem sum_single {xs : List (Fin n)} (hn : xs.Nodup) (t : Nat) (f : Nat → Rat) :
    (xs.map (fun e => if t=e.val then f e.val else 0)).sum =
      (if ∃ e ∈ xs, e.val=t then f t else 0) := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    have ⟨hne,ht⟩ := List.nodup_cons.mp hn
    by_cases h : t=e.val
    · have hnot : ¬∃ k ∈ xs, k.val=t := by
        rintro ⟨k,hk,hv⟩; exact hne ((Fin.ext (hv.trans h)) ▸ hk)
      have hy : ∃ k ∈ e::xs, k.val=t := ⟨e,by simp,h.symm⟩
      rw [List.map_cons,List.sum_cons,ite_eq_left h,ih ht,ite_eq_right hnot,ite_eq_left hy,Rat.add_zero,h]
    · simp [ih ht, h, Ne.symm h, Rat.zero_add]

/-- The expected new charge before the hinge for one previously compatible divisor. -/
def localLoad (K d : Nat) (b : PrimeStage) : Rat :=
  (((List.finRange (b.depth+1)).filter (fun e => K ≤ d*b.prime^(e.val+1))).map
    (fun e => b.u^(e.val+1))).sum

/-- An implicit representation of every padded future column. -/
def padded (K d : Nat) : (bs : List PrimeStage) → Index bs → Rat
  | [], i => nomatch i
  | b::_, none => localLoad K d b
  | b::bs, some (v,i) => if v < b.depth+2 then padded K (d*b.prime^v) bs i else 0

private theorem padded_eq (K d : Nat) (bs : List PrimeStage) (i : Index bs) :
    vector (allPatterns K d bs) i = padded K d bs i := by
  induction bs generalizing d with
  | nil => cases i
  | cons b bs ih =>
    cases i with
    | none =>
      simp only [allPatterns, vector, List.map_append, sum_append, List.map_map,Function.comp_def,
        sum_flat,column,sum_zero,Rat.add_zero,padded,localLoad]
    | some z =>
      rcases z with ⟨v,j⟩
      simp only [allPatterns, vector, List.map_append, sum_append, List.map_map,Function.comp_def,
        sum_flat,column,sum_zero,Rat.zero_add,padded]
      have block (e : Fin (b.depth+2)) :
          ((allPatterns K (d*b.prime^e.val) bs).map (fun c => if v=e.val then c.column j else 0)).sum =
            if v=e.val then padded K (d*b.prime^e.val) bs j else 0 := by
        by_cases h : v=e.val <;> simp [h,sum_zero,← ih,vector]
      simp only [block]
      rw [sum_single (List.nodup_finRange _) v (fun k => padded K (d*b.prime^k) bs j)]
      by_cases hv : v < b.depth+2
      · have : ∃ e ∈ List.finRange (b.depth+2), e.val=v := ⟨⟨v,hv⟩,List.mem_finRange _,rfl⟩
        rw [ite_eq_left this,ite_eq_left hv]
      · have hnot : ¬∃ e ∈ List.finRange (b.depth+2), e.val=v := by rintro ⟨e,_,he⟩; exact hv (he ▸ e.isLt)
        rw [ite_eq_right hnot,ite_eq_right hv]

def columns (K : Nat) (ds : List Nat) (bs : List PrimeStage) (i : Index bs) : Rat :=
  (ds.map (fun d => padded K d bs i)).sum

def extend (p : Nat) (ds : List Nat) : Nat → List Nat
  | 0 => ds
  | n+1 => extend p ds n ++ ds.map (· * p^(n+1))

private theorem columns_at_zero (K : Nat) (ds : List Nat) (b : PrimeStage) (bs : List PrimeStage) (i : Index bs) :
    columns K ds (b::bs) (some (0,i)) = columns K ds bs i := by simp [columns,padded]

private theorem columns_at_depth (K : Nat) (ds : List Nat) (b : PrimeStage) (bs : List PrimeStage) {v : Nat}
    (hv : v ≤ b.depth+1) : Columns.prefixSum (fun z => columns K ds (b::bs) (some z)) v = columns K (extend b.prime ds v) bs := by
  funext i
  induction v with
  | zero => simpa [Columns.prefixSum,Columns.extra,shift,Rat.add_zero,extend] using columns_at_zero K ds b bs i
  | succ v ih =>
    have h := ih (by omega)
    have he : v+1 < b.depth+2 := by omega
    change columns K ds (b::bs) (some (0,i)) + (Columns.extra _ v i + columns K ds (b::bs) (some (v+1,i))) = _
    rw [← Rat.add_assoc]
    change Columns.prefixSum (fun z => columns K ds (b::bs) (some z)) v i + _ = _
    rw [h]; simp only [extend,columns,List.map_append,sum_append,List.map_map,Function.comp_def,padded,ite_eq_left he]

def jointCost (K : Nat) : (bs : List PrimeStage) → List Nat → Rat
  | [], _ => 0
  | b::bs, ds => Bellman.joint b.δ ((ds.map (fun d => localLoad K d b)).sum) b.u
      (jointCost K bs ds) (mass (Exponent.positiveLaw b.u b.depth) (fun v => jointCost K bs (extend b.prime ds v)))

private theorem law_support (u : Rat) (n : Nat) : ∀ z ∈ Exponent.positiveLaw u n, z.1 ≤ n+1 := by
  induction n with
  | zero => intro z h; simp [Exponent.positiveLaw] at h; subst z; decide
  | succ n ih =>
    intro z h; rcases List.mem_cons.mp h with rfl | hz
    · change 1 ≤ n+1+1; omega
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz; exact Nat.succ_le_succ (ih y hy)

theorem jointCost_eq (K : Nat) (bs : List PrimeStage) (ds : List Nat) :
    potential bs (columns K ds bs) = jointCost K bs ds := by
  induction bs generalizing ds with
  | nil => rfl
  | cons b bs ih =>
    change Bellman.joint _ _ _ (potential bs (fun i => columns K ds (b::bs) (some (0,i)))) _ = _
    simp only [columns_at_zero, ih, jointCost]
    congr 1
    apply Exponent.mass_congr_on
    intro z hz
    rw [columns_at_depth K ds b bs (law_support _ _ z hz), ih]

/-- Necessary inequality for a genuine integer cover, in the divisor-state model alone. -/
theorem cover_forces_jointCost {S : List (Nat × Int)} (hm : ∀ p ∈ S, 1 < p.1)
    (hd : (S.map Prod.fst).Nodup) (hc : ∀ n : Int, ∃ p ∈ S, (p.1 : Int) ∣ n-p.2)
    {K H : Nat} (hk : ∀ p ∈ S, K ≤ p.1) (hH : ∀ p ∈ S, p.1 ≤ H) (caps : Schedule.Caps) :
    1 ≤ jointCost K (Schedule.stages H caps) [1] := by
  have he (bs : List PrimeStage) : vector (allPatterns K 1 bs) = columns K [1] bs := by
    funext i; simp [padded_eq,columns,Rat.add_zero]
  have high := Schedule.cover_forces_potential hm hd hc hk hH caps
  rwa [he,jointCost_eq] at high

end CoveringSystems.DivisorModel
