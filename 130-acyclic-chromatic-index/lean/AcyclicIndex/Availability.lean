import AcyclicIndex.LastWrite
import AcyclicIndex.Hexagon
import Mathlib.Data.Finset.Card

namespace AcyclicIndex
open Finset

def Constraints.singleSquare (t : Constraints) : Bool :=
  match t.squarePaths with
  | [] => true
  | [(f,_,l)] => f != l && t.incident.contains f && t.incident.contains l
  | _ => false

private theorem available_count (t : Constraints) (s : State) (q : Nat)
    (ok : t.singleSquare = true) :
    q ≤ ((List.range q).filter (t.permits s)).length + t.incident.length := by
  let I := t.incident.toFinset
  let B := I.image (hue s)
  have hc : B.card ≤ t.incident.length := card_image_le.trans (List.toFinset_card_le _)
  have hI {l : Nat} (hl : l ∈ t.incident) : hue s l ∈ B := mem_image_of_mem _ (by simpa [I] using hl)
  have miss (c : Nat) (h : t.incident.all (fun f => hue s f != c+1) = false) : c+1 ∈ B := by
    obtain ⟨f,hf,he⟩ := List.all_eq_false.mp h
    have eq : hue s f = c+1 := by simpa using he
    exact eq ▸ hI hf
  have cover : ∃ Bad : Finset Nat, Bad.card ≤ t.incident.length ∧
      ∀ c, t.permits s c = false → c+1 ∈ Bad := by
    cases ht : t.squarePaths with
    | nil =>
      refine ⟨B,hc,?_⟩
      intro c h
      exact miss c (by simpa [Constraints.permits,ht] using h)
    | cons w tail =>
      obtain ⟨f,o,l⟩ := w
      cases tail with
      | cons w tail => simp [Constraints.singleSquare,ht] at ok
      | nil =>
        obtain ⟨⟨hne,hf⟩,hl⟩ : (f ≠ l ∧ f ∈ t.incident) ∧ l ∈ t.incident := by
          simpa [Constraints.singleSquare,ht] using ok
        by_cases hit : hue s f ≠ 0 ∧ hue s f = hue s l
        · have collide : ¬ Set.InjOn (hue s) (↑I) :=
            fun hinj => hne (hinj (by simpa [I] using hf) (by simpa [I] using hl) hit.2)
          have hlt : B.card < I.card := lt_of_le_of_ne card_image_le
            (fun he => collide (card_image_iff.mp he))
          have hsize := card_insert_le (hue s o) B
          refine ⟨insert (hue s o) B, by have hi : I.card ≤ t.incident.length := t.incident.toFinset_card_le; omega,?_⟩
          intro c h
          by_cases hco : hue s o = c+1
          · simp [hco]
          · apply mem_insert_of_mem
            exact miss c (by simpa [Constraints.permits,ht,hco] using h)
        · refine ⟨B,hc,?_⟩
          intro c h
          by_cases hz : hue s f = 0
          · exact miss c (by simpa [Constraints.permits,ht,hz] using h)
          · have hne' : hue s f ≠ hue s l := fun he => hit ⟨hz,he⟩
            exact miss c (by simpa [Constraints.permits,ht,hz,hne'] using h)
  obtain ⟨Bad,hnum,hbad⟩ := cover
  let R := Finset.range q
  let good := R.filter (fun c => t.permits s c)
  let bad := R.filter (fun c => ¬ t.permits s c)
  have hb : bad.card ≤ Bad.card := card_le_card_of_injOn (· + 1)
    (fun c hc => hbad c (by simpa using (mem_filter.mp hc).2)) (fun _ _ _ _ h => Nat.succ.inj h)
  have hsplit : good.card + bad.card = q := by
    simpa [good,bad,R] using R.card_filter_add_card_filter_not (fun c => t.permits s c)
  have hgood : good.card = ((List.range q).filter (t.permits s)).length := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter (t.permits s)),List.toFinset_filter]
    have hR : (List.range q).toFinset = Finset.range q := by ext x; simp
    rw [hR]
  omega

theorem legal_draw_capacity (table : List Constraints) (q d : Nat)
    (h : table.all (fun t => t.singleSquare && t.incident.length ≤ d) = true)
    (s : State) (e : Nat) (he : e < table.length) :
    q ≤ (choices table q s e).length + d := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp h) _ (List.getElem_mem he))
  have hc := available_count table[e] s q h1
  simp [choices,he] 
  exact hc.trans (Nat.add_le_add_left (of_decide_eq_true h2) _)

theorem hexagon_draw_capacity (s : State) (e : Nat) (he : e < 6) :
    2 ≤ (choices Hexagon.graph.table 4 s e).length := by
  have hc := legal_draw_capacity Hexagon.graph.table 4 2 (by decide +kernel) s e (by change e < 6; exact he)
  omega

theorem validator_draw_capacity (s : State) (e : Nat) (he : e < 17) :
    6 ≤ (choices LastWrite.graph.table 10 s e).length := by
  have hc := legal_draw_capacity LastWrite.graph.table 10 4 (by decide +kernel) s e (by change e < 17; exact he)
  omega

end AcyclicIndex
