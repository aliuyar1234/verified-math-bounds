import Domination.Reserved

namespace Domination

theorem red_of_covered_neighbors (G : SimpleGraph n) (D A : List (Fin n)) (b : Fin n)
    (all : ∀ u ∈ (white G D).filter (G.adj b), covers G A u = true) :
    whiteDegree G (white G (A++D)) b = 0 := by
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro u hu hbu
  have hh := all u (List.mem_filter.mpr ⟨(white_sublist G A D).subset hu,hbu⟩)
  have hc := (mem_white G (A++D) u).mp hu
  simp [hh] at hc

def bridges (G : SimpleGraph n) (D : List (Fin n)) (x y : Fin n) :=
  (blueNeighbors G D x).filter (fun b => G.adj b y)

theorem mem_bridges (G : SimpleGraph n) (D : List (Fin n)) (x y b : Fin n) :
    b ∈ bridges G D x y ↔ covers G D b = true ∧ G.adj b x = true ∧ G.adj b y = true := by
  simp only [bridges,List.mem_filter,mem_blueNeighbors,G.symm x b, and_assoc]

namespace Terminal
variable {r : Row} {G : SimpleGraph n} {D : List (Fin n)}

theorem bridge_white (s : Terminal r G D) {b x y : Fin n} (hx : x ∈ white G D) (hy : y ∈ white G D)
    (kx : whiteDegree G (white G D) x=0) (hne : x≠y) (hb : b ∈ bridges G D x y) :
    whiteDegree G (white G D) b=2 ∧ ∀ u ∈ (white G D).filter (G.adj b), u=x ∨ u=y := by
  obtain ⟨hd,hbx,hby⟩ := (mem_bridges G D x y b).mp hb
  have bound := s.isolate_cap hd hx kx hbx
  let L := (white G D).filter (G.adj b)
  have xl : x ∈ L := List.mem_filter.mpr ⟨hx,hbx⟩
  have yl : y ∈ L := List.mem_filter.mpr ⟨hy,hby⟩
  have lo := (show [x,y].Nodup by simp [hne]).length_le_of_subset (show [x,y] ⊆ L by simpa using And.intro xl yl)
  exact ⟨by change L.length≤2 at bound; change L.length=2; simp at lo; omega,
    fun u hu => two_only L bound xl yl hne hu⟩

theorem parallel_bound (s : Terminal r G D) {x y : Fin n} (hx : x ∈ white G D) (hy : y ∈ white G D)
    (kx : whiteDegree G (white G D) x=0) (ky : whiteDegree G (white G D) y=1) :
    (bridges G D x y).length < (r.params.d+1)/2 := by
  let cut := (r.params.d+1)/2
  let E := (bridges G D x y).take cut
  have hne : x≠y := by intro he; subst y; omega
  by_cases lt : (bridges G D x y).length<cut
  · exact lt
  have len : E.length=cut := by simp [E,List.length_take]; omega
  have pos : 0<cut := by unfold cut; cases r <;> decide
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil E (List.length_pos_iff.mp (by omega))
  have sub : E ⊆ bridges G D x y := List.take_subset _ _
  have info (b) (hb : b ∈ E) := (mem_bridges G D x y b).mp (sub hb)
  have vinfo := info v hv
  have covx : covers G [v] x = true := (covers_one G v x).mpr (Or.inr vinfo.2.1)
  have covy : covers G [v] y = true := (covers_one G v y).mpr (Or.inr vinfo.2.2)
  have bridge (b) (hb : b ∈ E) := s.bridge_white hx hy kx hne (sub hb)
  have en : E.Nodup := (List.take_sublist _ _).nodup (List.filter_sublist.nodup (blueNeighbors_nodup G D x))
  have hd := s.reserved_drop [v] [x,y] E (by simp [hne]) en
    (by simpa using And.intro (batch_companion G D [v] x hx covx) (batch_companion G D [v] y hy covy))
    (fun b hb => (info b hb).1) (fun b hb => red_of_covered_neighbors G D [v] b (by
      intro u hu
      obtain eq | eq := (bridge b hb).2 u hu
      · exact eq ▸ covx
      · exact eq ▸ covy))
  have dx : whiteDegree G E x=cut := by
    unfold whiteDegree
    rw [List.filter_eq_self.mpr (fun b hb => (G.symm x b).trans (info b hb).2.1),len]
  have dy : whiteDegree G E y=cut := by
    unfold whiteDegree
    rw [List.filter_eq_self.mpr (fun b hb => (G.symm y b).trans (info b hb).2.2),len]
  have old := sumOver_congr E (fun b hb => congrArg r.params.b (bridge b hb).1)
  rw [sumOver_const,len] at old
  have x0 : whiteDegree G (white G ([v]++D)) x=0 := by have := residual_degree_le G D [v] x; omega
  have y1 : whiteDegree G (white G ([v]++D)) y≤1 := by have := residual_degree_le G D [v] y; omega
  have hxrate : isolateRate r G D x = r.params.rate 2 := by simp [isolateRate,kx]
  have hyrate : isolateRate r G D y = r.params.rate 3 := by simp [isolateRate,ky]
  rw [old] at hd
  simp only [sumOver_cons,sumOver_nil,Nat.add_zero,localCredit,x0,kx,ky,r.blue_zero,Nat.sub_zero,
    dx,dy,hxrate,hyrate] at hd
  have blue := r.blue_mono y1
  have price : r.params.T+cut*r.params.rate 2+cut*r.params.rate 3 ≤
      (r.params.w+r.params.d*r.params.rate 2) +
      (r.params.w-r.params.b 1+(r.params.d-1)*r.params.rate 3) + r.params.b 2*cut := by
    unfold cut
    cases r <;> decide +kernel
  have fresh := white_incident G D v (by have := (bridge v hv).1; omega)
  apply False.elim (s.stuck [v] ?_)
  refine ⟨by simp,by simpa using List.nodup_cons.mpr ⟨fresh,s.distinct⟩,?_⟩
  simp only [List.length_singleton,Nat.mul_one]
  omega

end Terminal
end Domination
