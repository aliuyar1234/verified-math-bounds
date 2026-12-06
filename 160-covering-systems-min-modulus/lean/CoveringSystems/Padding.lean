import CoveringSystems.Encoding

namespace CoveringSystems.Pattern
open PrimeStage PrimeIndex

/-- The residue choices disappear in the nested comparison. -/
def aligned {bs} : Pattern bs → Pattern bs
  | .here e _ => .here e 0
  | .later e _ c => .later e 0 c.aligned

private theorem aligned_modulus {bs} (c : Pattern bs) : c.aligned.modulus = c.modulus := by
  induction c with
  | here e r => rfl
  | later e r c ih => simp [aligned,modulus,ih]

private theorem aligned_column {bs} (c : Pattern bs) (i : Index bs) : c.aligned.column i = c.column i := by
  induction c with
  | here e r => cases i <;> rfl
  | later e r c ih => cases i with
    | none => rfl
    | some z => rcases z with ⟨v,j⟩; simp [aligned,column,ih]

/-- Exhaustive mathematical reference list for a finite depth and horizon. The numerical
certificate can majorize its potential without materializing this list. -/
def allPatterns (K d : Nat) : (bs : List PrimeStage) → List (Pattern bs)
  | [] => []
  | b::bs => ((List.finRange (b.depth+1)).filter (fun e => K ≤ d*b.prime^(e.val+1))).map
      (fun e => Pattern.here e 0) ++ (List.finRange (b.depth+2)).flatMap (fun e =>
        (allPatterns K (d*b.prime^e.val) bs).map (Pattern.later e 0))

private theorem aligned_mem {bs : List PrimeStage} (c : Pattern bs) {K d : Nat} (hk : K ≤ d*c.modulus) :
    c.aligned ∈ allPatterns K d bs := by
  induction c generalizing d with
  | here e r =>
    apply List.mem_append_left; exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hk⟩,rfl⟩
  | @later b bs e r c ih =>
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨e,List.mem_finRange _,List.mem_map.mpr ⟨c.aligned,ih (by simpa only [modulus,Nat.mul_assoc] using hk),rfl⟩⟩

private theorem mapped_nodup {xs : List α} {f : α → β} {g : α → γ} (hd : (xs.map f).Nodup)
    (inj : ∀ a b, g a = g b → f a = f b) : (xs.map g).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rcases List.nodup_cons.mp hd with ⟨hne,ht⟩
    refine List.nodup_cons.mpr ⟨?_,ih ht⟩
    intro h; obtain ⟨z,hz,he⟩ := List.mem_map.mp h; exact hne (List.mem_map.mpr ⟨z,hz,inj z a he⟩)

private theorem add_erased [DecidableEq α] (f : α → Rat) {a : α} (ys : List α) (h : a ∈ ys) :
    f a + ((ys.erase a).map f).sum = (ys.map f).sum := by
  induction ys with
  | nil => contradiction
  | cons b ys ih =>
    by_cases hh : b = a
    · subst b; simp
    · have ha : a ∈ ys := by simpa [Ne.symm hh] using h
      have H := ih ha
      simp [hh]; grind only

private theorem weight_mono (f : α → Rat) (hf : ∀ a, 0 ≤ f a) {xs ys : List α}
    (hd : xs.Nodup) (hs : xs ⊆ ys) : (xs.map f).sum ≤ (ys.map f).sum := by
  classical
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => exact Rat.le_refl
    | cons y ys ih => exact Rat.add_nonneg (hf y) (ih (by simp))
  | cons a xs ih =>
    have ⟨hn,ht⟩ := List.nodup_cons.mp hd
    have ha := hs (List.mem_cons_self ..)
    have sub : xs ⊆ ys.erase a := by
      intro x hx
      have hxa : x ≠ a := fun he => hn (he ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hs (List.mem_cons_of_mem _ hx))
    have h := ih ht sub
    have h1 := add_erased f ys ha
    simp only [List.map_cons,List.sum_cons]; grind only

theorem pad_distinct {bs : List PrimeStage} (cs : List (Pattern bs)) {K : Nat}
    (hd : (cs.map modulus).Nodup) (hk : ∀ c ∈ cs, K ≤ c.modulus) :
    potential bs (vector cs) ≤ potential bs (vector (allPatterns K 1 bs)) := by
  apply pad (vector_nonneg cs)
  intro i
  have hn : (cs.map aligned).Nodup := mapped_nodup hd (by
    intro a b he; have hh := congrArg modulus he; simpa only [aligned_modulus] using hh)
  have hs : cs.map aligned ⊆ allPatterns K 1 bs := by
    intro a ha; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha; exact aligned_mem c (by simpa using hk c hc)
  have h := weight_mono (fun c : Pattern bs => c.column i) (fun c => column_nonneg c i) hn hs
  simpa only [vector, List.map_map,Function.comp_def,aligned_column] using h

private theorem encode_list {bs : List PrimeStage} (S : List (Nat × Int))
    (h : ∀ p ∈ S, ∃ c : Pattern bs, c.modulus=p.1 ∧ ∀ n : Int, (p.1 : Int) ∣ n-p.2 → c.holds n) :
    ∃ cs : List (Pattern bs), cs.map modulus = S.map Prod.fst ∧
      ∀ p ∈ S, ∃ c ∈ cs, ∀ n : Int, (p.1 : Int) ∣ n-p.2 → c.holds n := by
  induction S with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons p ps ih =>
    obtain ⟨c,hm,hh⟩ := h p (by simp)
    obtain ⟨cs,hcs,ht⟩ := ih (fun q hq => h q (by simp [hq]))
    refine ⟨c::cs,by simp [hm,hcs],?_⟩
    intro q hq; rcases List.mem_cons.mp hq with rfl | hs
    · exact ⟨c,by simp,hh⟩
    · obtain ⟨z,hz,h⟩ := ht q hs; exact ⟨z,by simp [hz],h⟩

/-- The fully padded comparison for the original list of congruences. -/
theorem padded_bound_of_cover {bs : List PrimeStage} {S : List (Nat × Int)} {K : Nat}
    (hm : ∀ p ∈ S, 1 < p.1) (hd : (S.map Prod.fst).Nodup)
    (hc : ∀ n : Int, ∃ p ∈ S, (p.1 : Int) ∣ n-p.2) (hk : ∀ p ∈ S, K ≤ p.1)
    (sep : Separated 1 bs) (support : ∀ p ∈ S, ∀ q, IsPrime q → q ≤ p.1 → q ∈ bs.map prime)
    (depth : ∀ p ∈ S, ∀ b ∈ bs, p.1 ≤ b.depth+1) : 1 ≤ potential bs (vector (allPatterns K 1 bs)) := by
  obtain ⟨cs,hcs,ht⟩ := encode_list (bs := bs) S (fun p hp =>
    encode_modulus p.1 p.2 (hm p hp) (support p hp) (depth p hp))
  have hcov : CoversAt cs 1 0 := by
    intro n _; obtain ⟨p,hp,hn⟩ := hc n; obtain ⟨c,hh,h⟩ := ht p hp; exact ⟨c,hh,h n hn⟩
  apply Rat.le_trans (one_le_potential cs sep hcov) (pad_distinct cs (by rwa [hcs]) ?_)
  intro c hh
  have h : c.modulus ∈ cs.map modulus := List.mem_map.mpr ⟨c,hh,rfl⟩
  rw [hcs] at h; obtain ⟨p,hp,h⟩ := List.mem_map.mp h; exact h ▸ hk p hp

end CoveringSystems.Pattern
