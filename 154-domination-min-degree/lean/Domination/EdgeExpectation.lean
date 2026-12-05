import Domination.Counting

namespace Domination.Profiles

def active (l : Profile) : Profile := l.filter fun q => q != (0,0)
def inactive (l : Profile) : Nat := l.count (0,0)

private theorem active_length (l : Profile) : l.length = inactive l + (active l).length := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    by_cases h : q=(0,0) <;> simp [active,inactive,h] at ih ⊢ <;> omega

theorem active_total (l : Profile) (f : Pair → Nat) (hf : f (0,0) = 0) :
    total (active l) f = total l f := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    by_cases he : q=(0,0) <;> simp [active,total,he,hf] at ih ⊢ <;> omega

private theorem active_choices (l : Profile) (d : Nat) (f : Pair → Nat) (hf : f (0,0) = d) :
    choices l f = d^inactive l * choices (active l) f := by
  induction l with
  | nil => simp [active,inactive,choices]
  | cons q qs ih =>
    by_cases he : q=(0,0)
    · subst q
      simp only [choices,List.map_cons,List.prod_cons] at ih ⊢
      simp [inactive,active,Nat.pow_succ,hf] at ih ⊢
      rw [ih]
      ac_rfl
    · simp [choices,active,inactive,he] at ih ⊢
      rw [ih]
      ac_rfl

theorem paid_including_inactive (r : Row) (l : Profile) (h : Admissible r.params.d (active l)) :
    paid r.params l := by
  have hp := (every_admissible_edge_paid r (active l) h).1
  let d := r.params.d
  let mult := d^inactive l
  have hm : miss d l = mult*miss d (active l) := by
    unfold miss
    rw [active_choices l d (fun q => d-q.1) (by simp), active_choices l d (fun q => d-q.2) (by simp),
        active_choices l d (fun q => d-q.1-q.2) (by simp), Nat.mul_sub, Nat.mul_add]
  have hs : size (active l) = size l := by
    unfold size
    rw [active_total l Prod.fst rfl, active_total l Prod.snd rfl]
  have hd : denominator d l = mult * denominator d (active l) := by
    unfold denominator mult
    rw [active_length l,Nat.pow_add]
  unfold paid at hp ⊢
  change _ * miss d l ≤ _ * denominator d l
  rw [hm,hd,← hs]
  have hh := Nat.mul_le_mul_left mult hp
  simpa only [Nat.mul_left_comm] using hh

end Domination.Profiles

namespace Domination.Counting

/-- For an edge and the entire family of isolate choices, including
    isolates which have no marked incidence at either endpoint, the summed
    repair cost is at most the summed edge charge. -/
theorem edge_expected_cost (r : Row) (rows : List (List α)) (left right : α → Bool)
    (hlen : ∀ row ∈ rows, row.length = r.params.d)
    (hdisj : ∀ row ∈ rows, ∀ x ∈ row, (left x && right x) = false)
    (hprofile : Profiles.Admissible r.params.d (Profiles.active (profileOf rows left right))) :
    let s := Profiles.size (profileOf rows left right)
    3*r.params.T*(outcomes rows).countP (fun σ => !(σ.any left) || !(σ.any right)) ≤
      (6*r.params.w + 3*s*(r.params.b 2-r.params.b 1) + (2*(r.params.d-1)-s)*r.params.b 3)*
      (outcomes rows).length := by
  simpa only [missed_edge_count rows _ left right hlen hdisj, number_outcomes rows _ hlen,
    Profiles.paid, Profiles.denominator, profileOf, List.length_map] using
    Profiles.paid_including_inactive r (profileOf rows left right) hprofile

end Domination.Counting
