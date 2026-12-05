import HypergraphTransversal.ComponentDefs
import HypergraphTransversal.Counting
import HypergraphTransversal.Dedup

namespace HypergraphTransversal

private def edgePart (H : Hypergraph n) (flag : List (Fin n) → Bool) : Hypergraph n :=
  ⟨H.edges.filter flag, fun e he => H.nodup e (List.mem_filter.mp he).1⟩

private theorem edgePart_uniform {H : Hypergraph n} (flag) (h : Uniform H k) :
    Uniform (edgePart H flag) k := fun e he => h e (List.mem_filter.mp he).1

private theorem edgePart_degree {H : Hypergraph n} (flag) (h : MaxDegree H D) :
    MaxDegree (edgePart H flag) D :=
  fun x => Nat.le_trans List.filter_sublist.countP_le (h x)

private theorem edgePart_simple {H : Hypergraph n} (flag) (h : IsSimple H) :
    IsSimple (edgePart H flag) := List.Pairwise.filter flag h

private theorem weight_parts (H : Hypergraph n) (flag : List (Fin n) → Bool) (x : Fin n)
    (w : Nat → Nat) (w0 : w 0 = 0)
    (uniqueFlag : ∀ e ∈ H.edges, ∀ f ∈ H.edges, x ∈ e → x ∈ f → flag e = flag f) :
    w (degree H x) = w (degree (edgePart H flag) x) + w (degree (edgePart H (fun e => !flag e)) x) := by
  let L := edgePart H flag
  let R := edgePart H (fun e => !flag e)
  have sum : degree H x = degree L x + degree R x :=
    List.countP_eq_countP_filter_add H.edges _ flag
  change w (degree H x) = w (degree L x) + w (degree R x)
  by_cases h : degree L x = 0
  · rw [sum,h,Nat.zero_add,w0,Nat.zero_add]
  · have hp : 0 < L.edges.countP (fun e => x ∈ e) := Nat.zero_lt_of_ne_zero h
    obtain ⟨e,he,hx⟩ := List.countP_pos_iff.mp hp
    obtain ⟨he,hflag⟩ := List.mem_filter.mp he
    have hz : degree R x = 0 := by
      apply List.countP_eq_zero.mpr
      intro f hf hy
      obtain ⟨hf,hfalse⟩ := List.mem_filter.mp hf
      have hh := uniqueFlag e he f hf (by simpa using hx) (by simpa using hy)
      simp [← hh,hflag] at hfalse
    rw [sum,hz,Nat.add_zero,w0,Nat.add_zero]

private theorem join_parts (H : Hypergraph n) (p : Fin n → Prop) [DecidablePred p]
    (closed : Closed H p) (w : Nat → Nat) (w0 : w 0 = 0) (q : Nat)
    (left : ∃ T, T.Nodup ∧ IsTransversal (edgePart H (fun e => e.any (fun x => p x))) T ∧
        q*T.length ≤ potential (edgePart H (fun e => e.any (fun x => p x))) w)
    (right : ∃ T, T.Nodup ∧ IsTransversal (edgePart H (fun e => !(e.any (fun x => p x)))) T ∧
        q*T.length ≤ potential (edgePart H (fun e => !(e.any (fun x => p x)))) w) :
    ∃ T, T.Nodup ∧ IsTransversal H T ∧ q*T.length ≤ potential H w := by
  let flag (e : List (Fin n)) := e.any (fun x => p x)
  let L := edgePart H flag
  let R := edgePart H (fun e => !flag e)
  obtain ⟨S,_,hS,hpayS⟩ := left
  obtain ⟨T,_,hT,hpayT⟩ := right
  let U := (List.finRange n).filter (fun x => x ∈ S ++ T)
  have hU : U.Nodup := (List.nodup_finRange _).filter _
  have memU (x : Fin n) : x ∈ U ↔ x ∈ S ++ T := by simp [U,List.mem_finRange]
  have hlen : U.length ≤ (S ++ T).length := hU.length_le_of_subset (fun {_} hx => (memU _).mp hx)
  have hm : q * U.length ≤ q*S.length + q*T.length := by
    simpa [Nat.mul_add] using Nat.mul_le_mul_left q hlen
  have pay : potential H w = potential L w + potential R w := by
    change mass (List.finRange n) _ = mass (List.finRange n) _ + mass (List.finRange n) _
    rw [← mass_add]
    apply mass_congr
    intro x _
    apply weight_parts H flag x w w0
    intro e he f hf hxe hxf
    have eqFlag (f : List (Fin n)) (hf : f ∈ H.edges) (hxf : x ∈ f) : flag f = decide (p x) := by
      apply Bool.eq_iff_iff.mpr
      simp only [flag,List.any_eq_true,decide_eq_true_eq]
      exact ⟨fun ⟨v,hv,hp⟩ => closed f hf v hv x hxf hp,fun h => ⟨x,hxf,h⟩⟩
    rw [eqFlag e he hxe,eqFlag f hf hxf]
  refine ⟨U,hU,?_,?_⟩
  · intro e he
    by_cases h : flag e = true
    · obtain ⟨x,hx,hxe⟩ := hS e (List.mem_filter.mpr ⟨he,h⟩)
      exact ⟨x,(memU _).mpr (List.mem_append_left _ hx),hxe⟩
    · obtain ⟨x,hx,hxe⟩ := hT e (List.mem_filter.mpr ⟨he,by change (!flag e) = true; simpa using h⟩)
      exact ⟨x,(memU _).mpr (List.mem_append_right _ hx),hxe⟩
  · change q * S.length ≤ potential L w at hpayS
    change q * T.length ≤ potential R w at hpayT
    omega

/-- Add the cover bounds over all nontrivial components; isolated vertices have zero weight. -/
theorem bound_by_components {k D q : Nat} {w : Nat → Nat} (w0 : w 0 = 0)
    (base : ∀ {n} (K : Hypergraph n), Uniform K k → MaxDegree K D → IsSimple K →
      SupportConnected K → ∃ T, T.Nodup ∧ IsTransversal K T ∧ q*T.length ≤ potential K w)
    (H : Hypergraph n) (hu : Uniform H k) (hd : MaxDegree H D) (hs : IsSimple H) :
    ∃ T, T.Nodup ∧ IsTransversal H T ∧ q*T.length ≤ potential H w := by
  classical
  by_cases hempty : H.edges = []
  · exact ⟨[],by simp,by intro e he; simp [hempty] at he,by simp⟩
  by_cases hconn : SupportConnected H
  · exact base H hu hd hs hconn
  have bad : ¬ ∀ p : Fin n → Prop, Closed H p →
      (∀ x, Active H x → p x) ∨ (∀ x, Active H x → ¬ p x) := fun h => hconn ⟨hempty,h⟩
  obtain ⟨p,hp⟩ := Classical.not_forall.mp bad
  have closed := Classical.byContradiction (fun h => hp (fun hc => False.elim (h hc)))
  have split := fun h => hp (fun _ => h)
  have badL : ¬ ∀ x, Active H x → p x := fun h => split (Or.inl h)
  have badR : ¬ ∀ x, Active H x → ¬p x := fun h => split (Or.inr h)
  obtain ⟨x,hx⟩ := Classical.not_forall.mp badL
  obtain ⟨y,hy⟩ := Classical.not_forall.mp badR
  have hxact : Active H x := Classical.byContradiction fun h => hx (fun ha => False.elim (h ha))
  have hyact : Active H y := Classical.byContradiction fun h => hy (fun ha => False.elim (h ha))
  have hnx : ¬ p x := fun h => hx (fun _ => h)
  have hpy : p y := Classical.byContradiction fun h => hy (fun _ => h)
  obtain ⟨e,he,hxe⟩ := hxact
  obtain ⟨f,hf,hyf⟩ := hyact
  let flag (e : List (Fin n)) := e.any (fun v => p v)
  have fe : flag e ≠ true := by
    intro h
    obtain ⟨v,hve,hpv⟩ := List.any_eq_true.mp h
    exact hnx (closed e he v hve x hxe (of_decide_eq_true hpv))
  have ff : flag f = true := List.any_eq_true.mpr ⟨y,hyf,by simpa using hpy⟩
  have hlenL : (edgePart H flag).edges.length < H.edges.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨e,he,fe⟩
  have hlenR : (edgePart H (fun e => !flag e)).edges.length < H.edges.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨f,hf,by simp [ff]⟩
  apply join_parts H p closed w w0 q
  · exact bound_by_components w0 base (edgePart H flag) (edgePart_uniform _ hu)
      (edgePart_degree _ hd) (edgePart_simple _ hs)
  · exact bound_by_components w0 base (edgePart H (fun e => !flag e)) (edgePart_uniform _ hu)
      (edgePart_degree _ hd) (edgePart_simple _ hs)
termination_by H.edges.length

end HypergraphTransversal
