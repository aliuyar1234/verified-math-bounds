import CoveringSystems.CensusShortfall
import CoveringSystems.AtomBank

namespace CoveringSystems.Census.Summary
open DivisorModel Rough HeightAtoms

def upTo (ds : List Nat) (m : Nat) := ds.countP (fun d => decide (d≤m))

private theorem upTo_scaled (ds : List Nat) (m t : Nat) (ht : 0<t) :
    upTo (ds.map (·*t)) m=upTo ds (m/t) := by
  simp only [upTo,List.countP_map,Function.comp_def,Nat.le_div_iff_mul_le ht]

theorem upTo_step (ds : List Nat) (m q e : Nat) (hq : 0<q) :
    upTo (extend q ds (e+1)) m=upTo (extend q ds e) m+upTo ds (m/q^(e+1)) := by
  change upTo (_++_) _=_
  unfold upTo; rw [List.countP_append]; congr 1
  exact upTo_scaled ds m _ (Nat.pow_pos hq)

private theorem clippedCount (ds : List Nat) (p : Nat) (hp : 0<p) :
    count ds p=upTo ds (13224/p) := by
  unfold count upTo
  congr 1; funext d; congr 1
  apply propext; rw [Nat.le_div_iff_mul_le hp]; unfold cutoff; omega

structure Point where
  height : Nat
  first : Nat
  second : Nat
  small : Nat

def Point.count (x : Point) (t : Nat) := field 8 x.small t

structure Matches (p m : Nat) (x : Point) (ds : List Nat) : Prop where
  height : x.height=ds.length
  first : x.first=upTo ds (13224/p)
  second : x.second=upTo ds (13224/p^2)
  small : ∀ t, t≤m → x.count t=upTo ds t

def addLayers (x : Point) (base q t : Nat) : Nat → Nat
  | 0 => base
  | e+1 => addLayers x base q t e+x.count (t/q^(e+1))

theorem layers_count {p m : Nat} {x : Point} {ds : List Nat} (h : Matches p m x ds)
    (q t : Nat) (hq : 0<q) (low : t/q≤m) (base : Nat) (hb : base=upTo ds t) (e : Nat) :
    addLayers x base q t e=upTo (extend q ds e) t := by
  induction e with
  | zero => exact hb
  | succ e ih =>
    rw [addLayers,upTo_step ds _ _ _ hq,ih]
    congr 1; apply h.small
    apply Nat.le_trans _ low
    apply Nat.div_le_div_left _ hq
    simpa using Nat.pow_le_pow_right hq (by omega : 1≤e+1)

structure Child where
  height : Nat
  first : Nat
  second : Nat
  count : Nat → Nat

def evolve (p q : Nat) (x : Point) (e : Nat) : Child :=
  ⟨x.height*(e+1), addLayers x x.first q (13224/p) e,
   addLayers x x.second q (13224/p^2) e, fun t => addLayers x (x.count t) q t e⟩

def same (v : Child) (x : Point) (m : Nat) : Bool :=
  x.height==v.height && x.first==v.first && x.second==v.second &&
    (List.range (m+1)).all (fun t => x.count t==v.count t)

theorem evolve_counts {p m : Nat} {x : Point} {ds : List Nat} (h : Matches p m x ds) (q e : Nat)
    (hq : 0<q) (j : 13224/p/q≤m) (k : 13224/p^2/q≤m) :
    let v := evolve p q x e
    let es := extend q ds e
    v.height=es.length ∧ v.first=upTo es (13224/p) ∧ v.second=upTo es (13224/p^2) ∧
      ∀ t,t≤m → v.count t=upTo es t := by
  refine ⟨?_,layers_count h q _ hq j _ h.first _,layers_count h q _ hq k _ h.second _,?_⟩
  · rw [length_extend,← h.height]; rfl
  · exact fun t ht => layers_count h q t hq (Nat.le_trans (Nat.div_le_self ..) ht) _ (h.small t ht) _

theorem same_sound {p m n : Nat} {x y : Point} {ds : List Nat} (h : Matches p m x ds)
    (q e : Nat) (hq : 0<q) (j : 13224/p/q≤m) (k : 13224/p^2/q≤m) (le : n≤m)
    (ok : same (evolve p q x e) y n=true) : Matches p n y (extend q ds e) := by
  obtain ⟨hh,hf,hs,hm⟩ := evolve_counts h q e hq j k
  simp only [same,Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨ok.1.1.1.trans hh,ok.1.1.2.trans hf,ok.1.2.trans hs,fun t ht =>
    (beq_iff_eq.mp (List.all_eq_true.mp ok.2 t (List.mem_range.mpr (by omega)))).trans (hm t (by omega))⟩

def missing (p first second : Nat) := (p-1)*(p*first+second)
def remaining (p a h f s : Nat) := a*den p-δScale*(h*p^2-missing p f s)

theorem remaining_eq {p : Nat} (hp : 1<p) (a : Nat) (ds : List Nat) :
    remaining p a ds.length (upTo ds (13224/p)) (upTo ds (13224/p^2))=Census.room p a ds := by
  have E := load_add_excluded (ds:=ds) (Nat.le_of_lt hp)
  rw [← clippedCount ds p (by omega),← clippedCount ds (p^2) (Nat.pow_pos (by omega))]
  change _ - δScale*(ds.length*p^2-excluded p ds)=_
  rw [← E,Nat.add_sub_cancel]; rfl

theorem loss_eq {p : Nat} (hp : 1<p) (a : Nat) (ds : List Nat) :
    loss p a ds=min (δScale*missing p (upTo ds (13224/p)) (upTo ds (13224/p^2)))
      (remaining p a ds.length (upTo ds (13224/p)) (upTo ds (13224/p^2))) := by
  rw [remaining_eq hp,← clippedCount ds p (by omega),← clippedCount ds (p^2) (Nat.pow_pos (by omega))]; rfl

end CoveringSystems.Census.Summary
