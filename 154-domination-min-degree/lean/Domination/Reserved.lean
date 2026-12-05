import Domination.TerminalState

namespace Domination

def isolateRate (r : Row) (G : SimpleGraph n) (D : List (Fin n)) (x : Fin n) :=
  if whiteDegree G (white G D) x = 0 then r.params.rate 2 else r.params.rate 3

def touchesIsolate (G : SimpleGraph n) (D : List (Fin n)) (b : Fin n) :=
  (white G D).any fun x => G.adj b x && decide (whiteDegree G (white G D) x=0)

def blueRate (r : Row) (G : SimpleGraph n) (D : List (Fin n)) (b : Fin n) :=
  if touchesIsolate G D b then r.params.rate 2 else r.params.rate 3

def localCredit (r : Row) (G : SimpleGraph n) (D A : List (Fin n)) (x : Fin n) :=
  (r.params.w - r.params.b (whiteDegree G (white G (A++D)) x)) +
  (r.params.d-whiteDegree G (white G D) x)*isolateRate r G D x

theorem incidence_rate_le (r : Row) (G : SimpleGraph n) (D : List (Fin n)) {x b : Fin n}
    (hx : x ∈ white G D) (ha : G.adj b x = true) :
    isolateRate r G D x ≤ blueRate r G D b := by
  have ht : r.params.rate 3 ≤ r.params.rate 2 := by cases r <;> decide
  by_cases h : whiteDegree G (white G D) x=0
  · have hh : touchesIsolate G D b = true := List.any_eq_true.mpr ⟨x,hx,by simp [ha,h]⟩
    simp [isolateRate,blueRate,hh,h]
  · cases hh : touchesIsolate G D b <;> simp [isolateRate,blueRate,hh,h,ht]

namespace Terminal
variable {r : Row} {G : SimpleGraph n} {D : List (Fin n)}

theorem priced_blue (s : Terminal r G D) (A : List (Fin n)) (b : Fin n) (hb : covers G D b = true) :
    blueRate r G D b * whiteDegree G (newlyCovered G D A) b ≤
      r.params.b (whiteDegree G (white G D) b) - r.params.b (whiteDegree G (white G (A++D)) b) := by
  cases hh : touchesIsolate G D b
  · simp only [blueRate,hh,Bool.false_eq_true,↓reduceIte]
    exact rate_budget_of_cap r G D A b (by cases r <;> decide) (s.blue_cap b hb)
  · obtain ⟨x,hx,he⟩ := List.any_eq_true.mp hh
    simp only [Bool.and_eq_true,decide_eq_true_eq] at he
    simp only [blueRate,hh,↓reduceIte]
    exact rate_budget_of_cap r G D A b (by cases r <;> decide) (s.isolate_cap hb hx he.2 he.1)

/-- Reserve the complete old weights of the blues in E. Only their actual
    incidences at S are deducted, at the applicable isolate or ordinary rate. -/
theorem reserved_drop (s : Terminal r G D) (A S E : List (Fin n)) (hs : S.Nodup) (he : E.Nodup)
    (sub : S ⊆ newlyCovered G D A) (old : ∀ b ∈ E, covers G D b = true)
    (red : ∀ b ∈ E, whiteDegree G (white G (A++D)) b = 0) :
    potential r.params G (A++D) + sumOver S (localCredit r G D A) +
      sumOver E (fun b => r.params.b (whiteDegree G (white G D) b)) ≤ potential r.params G D +
      sumOver S (fun x => whiteDegree G E x * isolateRate r G D x) := by
  let B := dominatedVertices G D
  let U := newlyCovered G D A
  let rate (b : Fin n) := if b ∈ E then 0 else blueRate r G D b
  let bonus (b : Fin n) := if b ∈ E then r.params.b (whiteDegree G (white G D) b) else 0
  let pay (x : Fin n) := (r.params.w-r.params.b (whiteDegree G (white G (A++D)) x))+
    sumOver B (fun b => if G.adj b x then rate b else 0)
  have bd : B.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
  have ud : U.Nodup := List.filter_sublist.nodup (white_nodup G D)
  have subsetB : E ⊆ B := fun b hb => List.mem_filter.mpr ⟨by simp,old b hb⟩
  have hb := incidence_budget r G D A rate bonus (by
    intro b hb
    by_cases h : b ∈ E
    · simp only [rate,bonus,h,↓reduceIte,Nat.zero_mul,Nat.zero_add,red b h,r.blue_zero,Nat.sub_zero,Nat.le_refl]
    · simpa only [rate,bonus,h,↓reduceIte,Nat.add_zero] using s.priced_blue A b hb)
  change _ + sumOver U pay + sumOver B bonus ≤ _ at hb
  have hbonus := sumOver_subset E B he bd subsetB bonus
  rw [sumOver_congr E (fun b hb => show bonus b = r.params.b (whiteDegree G (white G D) b) by simp [bonus,hb])] at hbonus
  have hp := sumOver_subset S U hs ud sub pay
  have whiteCredit (x) (hx : x ∈ S) : localCredit r G D A x ≤ pay x+whiteDegree G E x * isolateRate r G D x := by
    let t := isolateRate r G D x
    let q (b : Fin n) := if G.adj b x then rate b else 0
    let excluded (b : Fin n) := decide (b ∈ E) && G.adj x b
    have hh := sumOver_le B (f := fun b => if G.adj x b then t else 0)
      (g := fun b => q b + (if excluded b then t else 0)) (by
        intro b _
        cases ha : G.adj x b
        · simp
        · have hab := (G.symm b x).trans ha
          have hr := incidence_rate_le r G D (List.mem_filter.mp (sub hx)).1 hab
          by_cases h : b ∈ E <;> simp [q,excluded,rate,h,ha,hab,t,hr])
    rw [sumOver_add,sumOver_indicator,sumOver_indicator] at hh
    have exsub : B.filter excluded ⊆ E.filter (G.adj x) := by
      intro b h
      have hh := (List.mem_filter.mp h).2
      simpa [excluded] using hh
    have exlen := (List.filter_sublist.nodup bd).length_le_of_subset exsub
    have hbound := Nat.mul_le_mul_right t exlen
    have hblue := Nat.mul_le_mul_right t (s.blue_count x)
    change (r.params.d-whiteDegree G (white G D) x)*t ≤ (B.filter (G.adj x)).length*t at hblue
    change _ + (r.params.d-whiteDegree G (white G D) x)*t ≤
      (_+sumOver B q)+(E.filter (G.adj x)).length*t
    omega
  have hz := sumOver_le S whiteCredit
  rw [sumOver_add] at hz
  omega

end Terminal
end Domination
