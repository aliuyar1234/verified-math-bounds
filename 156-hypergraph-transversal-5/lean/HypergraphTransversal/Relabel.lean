import HypergraphTransversal.ComponentDefs
import HypergraphTransversal.Dedup

namespace HypergraphTransversal
namespace Relabel

def support (H : Hypergraph n) : List (Fin n) :=
  (List.finRange n).filter (fun x => H.edges.any (fun e => x ∈ e))

theorem mem_support (H : Hypergraph n) (x : Fin n) :
    x ∈ support H ↔ ∃ e ∈ H.edges, x ∈ e := by
  simp [support, List.mem_finRange]

theorem support_nodup (H : Hypergraph n) : (support H).Nodup :=
  (List.nodup_finRange n).filter _

def pack (V : List (Fin n)) (x : Fin n) : Option (Fin V.length) :=
  if h : x ∈ V then some ⟨V.idxOf x, List.idxOf_lt_length_of_mem h⟩ else none

def encode (H : Hypergraph n) (e : List (Fin n)) := e.filterMap (pack (support H))

def decode (H : Hypergraph n) (i : Fin (support H).length) : Fin n := (support H)[i.val]

theorem decode_inj (H : Hypergraph n) {i j : Fin (support H).length}
    (h : decode H i = decode H j) : i = j :=
  Fin.ext ((support_nodup H).getElem_inj.mp h)

private theorem round_trip (H : Hypergraph n) (e : List (Fin n)) (hs : e ⊆ support H) :
    (encode H e).map (decode H) = e := by
  induction e with
  | nil => rfl
  | cons x e ih =>
    have hx := hs (List.mem_cons_self (a := x) (l := e))
    have ht := ih (fun {_} h => hs (List.mem_cons_of_mem _ h))
    simp [encode] at ht
    simp [encode,pack, hx, decode, ht, List.getElem_idxOf]

theorem decode_edge (H : Hypergraph n) {e} (he : e ∈ H.edges) :
    (encode H e).map (decode H) = e :=
  round_trip _ _ (fun {_} hx => (mem_support _ _).mpr ⟨e,he,hx⟩)

theorem mem_encode (H : Hypergraph n) {e} (he : e ∈ H.edges) (i) :
    i ∈ encode H e ↔ decode H i ∈ e := by
  constructor
  · intro h
    rw [← decode_edge H he]
    exact List.mem_map.mpr ⟨i,h,rfl⟩
  · intro h
    rw [← decode_edge H he] at h
    obtain ⟨j,hj,hji⟩ := List.mem_map.mp h
    simpa [decode_inj H hji] using hj

def compact (H : Hypergraph n) : Hypergraph (support H).length where
  edges := H.edges.map (encode H)
  nodup := by
    intro e he
    obtain ⟨e',he',rfl⟩ := List.mem_map.mp he
    have h := H.nodup e' he'
    rw [←decode_edge H he'] at h
    exact (List.pairwise_map.mp h).imp (fun hn eq => hn (congrArg (decode H) eq))

theorem uniform_compact (H : Hypergraph n) (hk : Uniform H k) : Uniform (compact H) k := by
  intro f hf
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
  have hh := congrArg List.length (decode_edge H he)
  simpa [hk e he] using hh

theorem degree_compact (H : Hypergraph n) (i) : degree (compact H) i = degree H (decode H i) := by
  unfold degree
  rw [show (compact H).edges = H.edges.map (encode H) by rfl, List.countP_map]
  apply List.countP_congr
  intro e he
  simpa using mem_encode H he i

theorem lift_transversal {H : Hypergraph n} {T : List (Fin (support H).length)}
    (ht : IsTransversal (compact H) T) : IsTransversal H (T.map (decode H)) := by
  intro e he
  obtain ⟨i,hi,hi'⟩ := ht (encode H e) (List.mem_map.mpr ⟨e,he,rfl⟩)
  exact ⟨decode H i,List.mem_map.mpr ⟨i,hi,rfl⟩,(mem_encode H he i).mp hi'⟩

private theorem all_indices (H : Hypergraph n) :
    (List.finRange (support H).length).map (decode H) = support H := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simp [decode]

private theorem filter_sum_le (l : List α) (p : α → Bool) (f : α → Nat) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : p a <;> simp [h] <;> omega

theorem potential_compact_le (H : Hypergraph n) (w : Nat → Nat) :
    potential (compact H) w ≤ potential H w := by
  unfold potential
  simp only [degree_compact]
  change ((List.finRange (support H).length).map ((fun x => w (degree H x)) ∘ decode H)).sum ≤ _
  rw [← List.map_map, all_indices]
  exact filter_sum_le _ _ _

theorem simple_compact {H : Hypergraph n} (hs : IsSimple H) : IsSimple (compact H) := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ hs
  intro e f he hf hne hp
  apply hne
  simpa only [decode_edge H he, decode_edge H hf] using hp.map (decode H)

theorem active_decode (H : Hypergraph n) (i) : Active H (decode H i) :=
  (mem_support _ _).mp (List.getElem_mem i.isLt)

theorem compact_connected {H : Hypergraph n} (hs : SupportConnected H) :
    Connected (compact H) := by
  have act : ∀ i, Active (compact H) i := by
    intro i
    obtain ⟨e,he,hx⟩ := active_decode H i
    exact ⟨encode H e,List.mem_map.mpr ⟨e,he,rfl⟩,(mem_encode H he i).mpr hx⟩
  refine ⟨⟨?_,?_⟩,act⟩
  · exact fun h => hs.1 (List.eq_nil_of_map_eq_nil h)
  · intro p hp
    let P := fun x => ∃ i, decode H i = x ∧ p i
    have hc : Closed H P := by
      intro e he x hx y hy hpx
      obtain ⟨i,rfl,hi⟩ := hpx
      rw [←decode_edge H he] at hy
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
      exact ⟨j,rfl,hp (encode H e) (List.mem_map.mpr ⟨e,he,rfl⟩)
        i ((mem_encode H he i).mpr hx) j hj hi⟩
    rcases hs.2 P hc with hall | hnone
    · left
      intro i _
      obtain ⟨j,hji,hj⟩ := hall (decode H i) (active_decode H i)
      simpa [decode_inj H hji] using hj
    · right
      intro i _ hi
      exact hnone _ (active_decode H i) ⟨i,rfl,hi⟩

end Relabel

theorem compact_connected_bound {k D q : Nat} {w : Nat → Nat}
    (hconn : ∀ {m} (K : Hypergraph m), Uniform K k → MaxDegree K D → IsSimple K → Connected K →
      ∃ T, T.Nodup ∧ IsTransversal K T ∧ q*T.length ≤ potential K w)
    (H : Hypergraph n) (hu : Uniform H k) (hm : MaxDegree H D)
    (hs : IsSimple H) (hc : SupportConnected H) :
    ∃ T, T.Nodup ∧ IsTransversal H T ∧ q*T.length ≤ potential H w := by
  obtain ⟨T,ht,hT,hb⟩ := hconn (Relabel.compact H) (Relabel.uniform_compact H hu)
    (fun i => by rw [Relabel.degree_compact]; exact hm _) (Relabel.simple_compact hs)
    (Relabel.compact_connected hc)
  refine ⟨T.map (Relabel.decode H),?_,Relabel.lift_transversal hT,?_⟩
  · exact List.pairwise_map.mpr (ht.imp fun hne he => hne (Relabel.decode_inj H he))
  · simpa only [List.length_map] using Nat.le_trans hb (Relabel.potential_compact_le H w)

end HypergraphTransversal
