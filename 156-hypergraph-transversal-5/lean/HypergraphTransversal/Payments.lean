import HypergraphTransversal.PaymentCore
import HypergraphTransversal.NeighborLoss

namespace HypergraphTransversal

/-- Twice the price avoids division at a half-integral repeat threshold. -/
private theorem pay_arithmetic {cost w p M q extra s cheap before after : Nat}
    (price : 2*cost ≤ 2*(w+p*M) + q*extra)
    (discount : q*s+2*cheap ≤ 2*(M*s))
    (losses : after + w*s + p*(M*s) + extra*(M*s) ≤ before + extra*cheap) :
    cost*s + after ≤ before := by
  rw [Nat.two_mul,Nat.two_mul] at price discount
  have hp := Nat.mul_le_mul_right s price
  have hd := Nat.mul_le_mul_left extra discount
  simp only [Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm] at hp hd losses ⊢
  omega

private theorem pay_independent {r : Profiles.Row} {scale prev : Nat} {w : Nat → Nat}
    {H : Hypergraph n} {S : List (Fin n)} (hw : LiftWeights r scale prev w)
    (hu : Uniform H r.k) (hm : MaxDegree H r.D) (hs : S.Nodup)
    (hsd : ∀ x ∈ S, degree H x = r.D)
    (hi : ∀ e ∈ H.edges, ∀ x ∈ S, ∀ y ∈ S, x ∈ e → y ∈ e → x = y)
    (hq : (r.D*(r.k-1)+2-r.t)*S.length+2*cheapSites H r.D S ≤ 2*(r.D*(r.k-1)*S.length)) :
    (r.denom*scale)*S.length + potential (residual H S) w ≤ potential H w := by
  have hf := payment_losses hm hs hsd hw.zero hw.marginal
  rw [outsideLoss_independent hu hs hsd hi] at hf
  exact pay_arithmetic hw.price hq hf

theorem pay_repeat {r : Profiles.Row} {scale prev : Nat} {w : Nat → Nat} {H : Hypergraph n}
    (hw : LiftWeights r scale prev w) (hu : Uniform H r.k) (hm : MaxDegree H r.D)
    (x : Fin n) (hx : degree H x = r.D)
    (hrep : r.D*(r.k-1)+2-r.t ≤ 2*repeats H r.k r.D x) :
    r.denom*scale + potential (residual H [x]) w ≤ potential H w := by
  have hcheap := cheapSites_single_le_neighbors H r.D x
  have hslots := neighborCount_le_slots hu x
  rw [hx] at hslots
  unfold repeats at hrep
  have paid := pay_independent (S := [x]) hw hu hm (by simp) (by simpa using hx)
    (by intro e he a ha b hb; simp_all) (by simp; omega)
  simpa using paid

theorem pay_pack {r : Profiles.Row} {scale prev : Nat} {w : Nat → Nat} {H : Hypergraph n}
    (hw : LiftWeights r scale prev w) (hu : Uniform H r.k) (hm : MaxDegree H r.D)
    {S : List (Fin n)} (hs : S.Nodup) (hsd : S ⊆ highList H r.D)
    (hind : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → share H a b = false)
    (hb : 2*(highList H r.D).length ≤ (r.D*(r.k-1)+r.t)*S.length)
    (ht : r.t ≤ r.D*(r.k-1)+2) :
    (r.denom*scale)*S.length + potential (residual H S) w ≤ potential H w := by
  have hD : ∀ x ∈ S, degree H x = r.D := fun _ h => mem_highList.mp (hsd h)
  apply pay_independent hw hu hm hs hD
  · intro e he a ha b hb' hae hbe
    by_cases hab : a = b
    · exact hab
    · have hshare := share_eq_true.mpr ⟨hab,e,he,hae,hbe⟩
      simp [hind a ha b hb' hab] at hshare
  · have hcheap := cheapSites_le_high_sub hs hD
    have hlen := hs.length_le_of_subset hsd
    have hprod := Nat.mul_le_mul_right S.length ht
    rw [Nat.sub_mul,Nat.add_mul]
    rw [Nat.add_mul] at hb hprod
    omega

private theorem baseline_marginal {r : Profiles.Row} {scale prev : Nat} {w : Nat → Nat}
    (hw : LiftWeights r scale prev w) {i j : Nat} (hij : i ≤ j) (hj : j ≤ r.D) :
    w i + (r.step*scale)*(j-i) ≤ w j := by
  have h := hw.marginal i j hij hj
  split at h
  · rename_i hcheap
    have hl : 1 ≤ j-i := by omega
    have he := Nat.mul_le_mul_left (prev-r.step*scale) hl
    rw [Nat.mul_one] at he
    omega
  · omega

theorem pay_clique {r : Profiles.Row} {scale prev : Nat} {w : Nat → Nat} {H : Hypergraph n}
    (hw : LiftWeights r scale prev w) (hu : Uniform H r.k) (hm : MaxDegree H r.D)
    {C : List (Fin n)} (hs : C.Nodup) (hsd : C ⊆ highList H r.D) (ht : C.length = r.t)
    (cost : Nat) (hb : r.denom*cost ≤ r.t*r.weight +
      (r.k*(H.edges.length-(residual H C).edges.length)-r.D*r.t)*r.step) :
    (r.denom*scale)*cost + potential (residual H C) w ≤ potential H w := by
  have hf := payment_basic hu hm hs (fun _ hx => mem_highList.mp (hsd hx)) hw.zero
    (fun _ _ hij hj => baseline_marginal hw hij hj)
  rw [ht,hw.top] at hf
  have hp := Nat.mul_le_mul_right scale hb
  rw [Nat.add_mul] at hp
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at hp hf ⊢
  omega

end HypergraphTransversal
