import Domination.Accounting

namespace Domination

def newlyCovered (G : SimpleGraph n) (D A : List (Fin n)) :=
  (white G D).filter (covers G A)

theorem whiteDegree_partition (G : SimpleGraph n) (D A : List (Fin n)) (v : Fin n) :
    whiteDegree G (white G (A++D)) v + whiteDegree G (newlyCovered G D A) v =
    whiteDegree G (white G D) v := by
  rw [white_append]
  unfold whiteDegree newlyCovered
  generalize white G D = W
  induction W with
  | nil => rfl
  | cons u us ih => simp only [List.filter_filter] at ih; cases h : covers G A u <;> cases a : G.adj v u <;> simp [h,a] <;> omega

/-- Section 1 with no subtraction of signed quantities. Each old blue is
    counted once, even when it loses several white neighbors. -/
theorem residual_drop (r : Row) (G : SimpleGraph n) (D A : List (Fin n)) :
    potential r.params G (A++D) +
      sumOver (newlyCovered G D A) (fun u => r.params.w -
        r.params.b (whiteDegree G (white G (A++D)) u)) +
      sumOver ((List.finRange n).filter (covers G D)) (fun v =>
        r.params.b (whiteDegree G (white G D) v) -
        r.params.b (whiteDegree G (white G (A++D)) v)) = potential r.params G D := by
  rw [Nat.add_assoc]
  apply Eq.trans _ (exact_potential_drop r G D A)
  congr 1
  unfold newlyCovered white
  rw [List.filter_filter, sumOver_filter, sumOver_filter, ← sumOver_add]
  apply sumOver_congr
  intro u _
  unfold loss weight
  simp only [mem_white, covers_append]
  cases hd : covers G D u <;> cases ha : covers G A u <;>
    simp [white]

/-- The selected rate can vary by blue vertex. The paid total can be summed
    from the white ends, including all incidences of a shared blue vertex. -/
theorem incidence_budget (r : Row) (G : SimpleGraph n) (D A : List (Fin n))
    (rate bonus : Fin n → Nat)
    (budget : ∀ v, covers G D v = true →
      rate v*whiteDegree G (newlyCovered G D A) v + bonus v ≤
        r.params.b (whiteDegree G (white G D) v) - r.params.b (whiteDegree G (white G (A++D)) v)) :
    let B := (List.finRange n).filter (covers G D)
    let U := newlyCovered G D A
    potential r.params G (A++D) +
      sumOver U (fun u => (r.params.w - r.params.b (whiteDegree G (white G (A++D)) u)) +
        sumOver B (fun v => if G.adj v u then rate v else 0)) +
      sumOver B bonus ≤ potential r.params G D := by
  dsimp only
  let B := (List.finRange n).filter (covers G D)
  let U := newlyCovered G D A
  have incid (v : Fin n) : sumOver U (fun u => if G.adj v u then rate v else 0) =
      rate v*whiteDegree G U v := by rw [sumOver_indicator, Nat.mul_comm]; rfl
  have hb := sumOver_le B (fun v hv => budget v (List.mem_filter.mp hv).2)
  rw [sumOver_add] at hb
  have hf := residual_drop r G D A
  rw [sumOver_add, sumOver_swap U B, sumOver_congr B (fun v _ => incid v)]
  dsimp [B,U] at *
  omega

theorem rate_budget_of_cap (r : Row) (G : SimpleGraph n) (D A : List (Fin n))
    (v : Fin n) {cap : Nat} (hc : cap ≤ r.params.d) (hv : whiteDegree G (white G D) v ≤ cap) :
    r.params.rate cap * whiteDegree G (newlyCovered G D A) v ≤
      r.params.b (whiteDegree G (white G D) v) - r.params.b (whiteDegree G (white G (A++D)) v) := by
  have he := whiteDegree_partition G D A v
  have hr := r.incidence_rate hc hv
    (show whiteDegree G (newlyCovered G D A) v ≤ whiteDegree G (white G D) v by omega)
  have heq : whiteDegree G (white G D) v - whiteDegree G (newlyCovered G D A) v =
      whiteDegree G (white G (A++D)) v := by omega
  rw [heq, Nat.mul_comm] at hr
  omega

theorem blue_degree_at_white (G : SimpleGraph n) (D : List (Fin n)) (v : Fin n) :
    degree G v = whiteDegree G (white G D) v +
      (((List.finRange n).filter (covers G D)).filter (G.adj v)).length := by
  unfold degree whiteDegree white
  generalize List.finRange n = V
  induction V with
  | nil => rfl
  | cons u us ih => simp only [List.filter_filter] at ih; cases h : covers G D u <;> cases ha : G.adj v u <;> simp [h,ha] <;> omega

end Domination
