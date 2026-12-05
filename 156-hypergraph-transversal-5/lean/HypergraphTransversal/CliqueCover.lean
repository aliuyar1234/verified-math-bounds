import HypergraphTransversal.CliqueAlternatives
import HypergraphTransversal.CliqueCounts
import HypergraphTransversal.CliqueSource
import HypergraphTransversal.CertificatePayment
import HypergraphTransversal.TraceLength

namespace HypergraphTransversal.Clique

open Profiles

theorem clique_cover (r : Row) (H : Hypergraph n) (C : List (Fin n)) {count gap : Nat}
    (cert : r.certificate count gap) (hu : Uniform H r.k) (hn : C.Nodup)
    (hs : C ⊆ highList H r.D) (ht : C.length = r.t)
    (hc : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → share H a b = true)
    (hr : ∀ x ∈ C, repeats H r.k r.D x ≤ (r.D*(r.k-1)+1-r.t)/2) :
    ∃ T : List (Fin n), T.Nodup ∧ T ⊆ C ∧
      (∀ e ∈ H.edges, (∃ x ∈ C, x ∈ e) → ∃ y ∈ T, y ∈ e) ∧
      r.denom*T.length ≤ r.t*r.weight+
        (r.k*(H.edges.length-(residual H C).edges.length)-r.D*r.t)*r.step := by
  let E := traces H C
  let p := tprofile r.k E
  let B := (r.D*(r.k-1)+1-r.t)/2
  have hd : ∀ v ∈ C, degree H v = r.D := fun _ h => mem_highList.mp (hs h)
  have cl : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → 0 < codeg H.edges u v := by
    intro u hum v hvm hne
    obtain ⟨e,he,hue,hve⟩ := (share_eq_true.mp (hc _ hum _ hvm hne)).2
    exact List.countP_pos_iff.mpr ⟨e,he,by simp [hue,hve]⟩
  have low : ∀ u ∈ C, reps E C u ≤ B := fun u hum =>
    Nat.le_trans (local_reps_le_repeats hu hn hum (hd _ hum)) (hr u hum)
  have hsum : mass C (reps E C) ≤ repeatBound r.k r.D r.t p :=
    total_repeats_le hu hn ht hd cl low
  have hsize := trace_sizes hu hn
  have hperm : (E.map List.length).Perm (expand p) := (tprofile_expand_perm hsize).symm
  have he : ∀ e ∈ E, e.Nodup ∧ e ≠ [] ∧ e ⊆ C := by
    intro e hem
    obtain ⟨h1,h2,h3⟩ := trace_properties hn hem
    exact ⟨h1,h3,h2⟩
  have hdeg : ∀ u ∈ C, E.countP (fun e => decide (u ∈ e)) = r.D :=
    fun u hum => (degree_traces hum).trans (hd u hum)
  have paid := Row.pays cert ((r.exhaustive p).mpr (feasible hu hn ht hd cl))
  have cover : CoverWithin C E (coverCost r.k r.D C.length p) := by
    apply alternatives _ _ _ _ _ hn he (tprofile_expand_sorted _ _) hperm
    intro j z hj hz
    obtain ⟨f,hf,hfj⟩ := tprofile_witness hj hz
    have hjp : 0 < j := hfj ▸ (hsize f hf).1
    have hcount : z = E.countP (fun e => decide (e.length = j)) := by
      simpa only [Bool.beq_eq_decide_eq] using tprofile_count hj
    have hsrc := CliqueSource.source_hits E C hn (fun e hem => (he e hem).1)
      (fun e hem => (he e hem).2.2) hdeg low hsum hjp (hcount ▸ hz)
    simpa only [ht,← hcount,B] using hsrc
  obtain ⟨T,htn,hts,hcov,htlen⟩ := cover
  refine ⟨T,htn,hts,?_,?_⟩
  · intro e he' hm
    obtain ⟨x,hx,hxe⟩ := hm
    have hx' := mem_trace.mpr ⟨hx,hxe⟩
    have hn' : trace C e ≠ [] := by intro h; rw [h] at hx'; exact List.not_mem_nil hx'
    have hm' := mem_traces.mpr ⟨⟨e,he',rfl⟩,hn'⟩
    obtain ⟨v,hv,hv'⟩ := hcov _ hm'
    exact ⟨v,hv,(mem_trace.mp hv').2⟩
  · rw [ht] at htlen
    have pay := Nat.le_trans (Nat.mul_le_mul_left r.denom htlen) (Nat.le_trans (Nat.le_add_right _ gap) paid)
    have hlen : (expand p).length = E.length := by simpa using hperm.length_eq.symm
    simpa only [Row.payment,hlen,E,traces_length] using pay

end HypergraphTransversal.Clique

