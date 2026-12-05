import HypergraphTransversal.SelectedIncidences

namespace HypergraphTransversal

theorem payment_losses {H : Hypergraph n} {S : List (Fin n)} {D p extra : Nat}
    {w : Nat → Nat} (hm : MaxDegree H D) (hs : S.Nodup)
    (hsd : ∀ x ∈ S, degree H x = D) (w0 : w 0 = 0)
    (marg : ∀ i j, i ≤ j → j ≤ D →
      w i + p*(j-i) + extra*(j-i) ≤ w j + (if i < j ∧ j = D then extra else 0)) :
    potential (residual H S) w + w D*S.length + p*outsideLoss H S + extra*outsideLoss H S ≤
      potential H w + extra*((List.finRange n).countP
        (fun v => decide (v ∉ S ∧ degree H v = D ∧ 0 < loss H S v))) := by
  let V := List.finRange n
  let R := residual H S
  let inside := fun v : Fin n => if v ∈ S then 1 else 0
  let outside := fun v : Fin n => if v ∈ S then 0 else loss H S v
  let cheap := fun v : Fin n => decide (v ∉ S ∧ degree H v = D ∧ 0 < loss H S v)
  have hc : mass V inside = S.length :=
    indicator_size (List.nodup_finRange _) hs (fun {_} _ => List.mem_finRange _)
  have point : ∀ v ∈ V,
      w (degree R v) + w D * inside v + p * outside v + extra * outside v ≤
        w (degree H v) + extra * (if cheap v then 1 else 0) := by
    intro v _
    by_cases hv : v ∈ S
    · simp [R, inside, outside, cheap, hv, hsd v hv, residual_degree_zero_of_mem H S hv,w0]
    · have h := marg (degree R v) (degree H v) (residual_degree_le H S v) (hm v)
      by_cases hd : degree H v = D
      · by_cases hl : degree (residual H S) v < D <;>
          simpa [R,inside,outside,cheap,hv,loss,Nat.sub_pos_iff_lt,hd,hl] using h
      · simpa [R,inside,outside,cheap,hv,loss,Nat.sub_pos_iff_lt,hd] using h
  have bulk := mass_mono V point
  rw [mass_add,mass_add,mass_add,mass_add,mass_mul,mass_mul,mass_mul,mass_mul,
    hc,mass_indicator] at bulk
  exact bulk

theorem payment_basic {H : Hypergraph n} {S : List (Fin n)} {k D p : Nat} {w : Nat → Nat}
    (hu : Uniform H k) (hm : MaxDegree H D) (hs : S.Nodup)
    (hsd : ∀ x ∈ S, degree H x = D) (w0 : w 0 = 0)
    (marg : ∀ i j, i ≤ j → j ≤ D → w i + p*(j-i) ≤ w j) :
    potential (residual H S) w + w D * S.length +
      p * (k*(H.edges.length-(residual H S).edges.length)-D*S.length) ≤ potential H w := by
  have h := payment_losses (p := p) (extra := 0) hm hs hsd w0 (by
    intro i j hij hj; simpa using marg i j hij hj)
  simpa [outsideLoss_eq hu hs hsd] using h

end HypergraphTransversal
