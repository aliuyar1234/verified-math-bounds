import ES7.Obstructions

/-! A direct two-endpoint reduction. Once the second endpoint has a later point,
three arbitrary points to its right are impossible. A positive triple gives the
last-gap pattern, and a negative one gives one of the two trailing patterns. -/
noncomputable section
namespace ES7.Frame
open Finset
variable {S : Finset Point} {F : Frame S} {K R : Finset ℝ}
  {a b d e f g z i j k l x y p u v r s t : ℝ}

def Falls (F : Frame S) (x y : ℝ) : Prop :=
  ∀ i ∈ F.Q, y < i → F.turn false x y i

theorem Witnesses.finishes (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (hy : y ∈ R) (xy : x < y) (fall : F.Falls x y)
    (path : F.Path6 true x b d e f g) (gk : g ∈ K) : g < y := by
  rcases lt_trichotomy g y with lt | eq | gt
  · exact lt
  · exact (disjoint_left.mp w.disj gk (eq.symm ▸ hy)).elim
  exact ((path.inside gp avoid (w.sub hy) xy gt).flip (fall g path.mg gt)).elim

theorem Witnesses.separate (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (ea : a ∈ F.endpoints R) (hy : y ∈ R)
    (hu : u ∈ R) (hz : z ∈ R) (ay : a < y) (yu : y < u) (uz : u < z)
    (fall : F.Falls y u) : False := by
  obtain ⟨ha,endA⟩ := mem_endpoints.mp ea
  obtain ⟨x,_,i,_,j,_,k,_,p,hp,cup⟩ := end_path w.sub endA
  obtain ⟨_,_,_,_,_,_,_,_,_,hk,cp⟩ := w.path hp
  obtain ⟨_,_,_,_,_,_,_,_,_,hk',cy⟩ := w.path hy
  obtain ⟨_,_,_,_,_,_,_,_,_,_,cz⟩ := w.path hz
  have pa := w.finishes gp avoid ha cup.lfg (fun _ => cup.after gp avoid) cp hk
  have yb := w.finishes gp avoid hu yu fall cy hk'
  exact four_cups gp avoid cup cp cy cz (w.sub hu) pa ay yb uz (fall z (w.sub hz) uz)

/-- A single five-point prefix witnesses the cups to both a and b. -/
def Twin (F : Frame S) (R : Finset ℝ) (a b : ℝ) : Prop :=
  ∃ x ∈ R, ∃ i ∈ R, ∃ j ∈ R, ∃ k ∈ R, ∃ p ∈ R,
    F.Path6 true x i j k p a ∧ F.Path6 true x i j k p b

theorem Witnesses.transfer (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (ea : a ∈ F.endpoints R) (eb : b ∈ F.endpoints R)
    (hz : z ∈ R) (ab : a < b) (bz : b < z) : F.Twin R a b := by
  obtain ⟨ha,endA⟩ := mem_endpoints.mp ea
  obtain ⟨hb,endB⟩ := mem_endpoints.mp eb
  obtain ⟨x,hx,i,hi,j,hj,k,hk,p,hp,cup⟩ := end_path w.sub endB
  have pbz := cup.after gp avoid (w.sub hz) bz
  have abz := w.root_turn gp avoid endA hb hz ab bz
  have pa : p < a := by
    rcases lt_trichotomy p a with lt | rfl | gt
    · exact lt
    · exact (abz.flip pbz).elim
    exact (w.separate gp avoid ea hp hb hz gt cup.lfg bz (fun _ => cup.after gp avoid)).elim
  have pab : F.turn false p a b := by
    rcases turn_cases gp true cup.mf (w.sub ha) cup.mg pa ab with pos | neg
    · exact ((join cup.mf (w.sub ha) cup.mg (w.sub hz) pa ab bz pos abz).2.flip pbz).elim
    exact neg
  exact ⟨x,hx,i,hi,j,hj,k,hk,p,hp,cup.replace gp (w.sub ha) pa ab pab,cup⟩

theorem Witnesses.falls (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (p6 : F.Path6 true x i j k p b)
    (hx : x ∈ R) (hi : i ∈ R) (hj : j ∈ R) (hk : k ∈ R) (hp : p ∈ R)
    (hy : y ∈ R) (py : p ≤ y) (yb : y < b) (ordinary : y ∉ F.endpoints R) :
    F.Falls y b := by
  rcases py.eq_or_lt with rfl | py
  · exact fun _ => p6.after gp avoid
  have yy := w.sub hy
  have pyb : F.turn true p y b := by
    rcases turn_cases gp true p6.mf yy p6.mg py yb with pos | neg
    · exact pos
    exact (ordinary (mem_endpoints.mpr ⟨hy,(p6.replace gp yy py yb neg).toEnd hx hi hj hk hp hy⟩)).elim
  intro t ht bt
  rcases turn_cases gp true yy p6.mg ht yb bt with pos | neg
  · exact ((join p6.mf yy p6.mg ht py yb bt pyb pos).2.flip (p6.after gp avoid ht bt)).elim
  exact neg

theorem Witnesses.no_middle (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (ea : a ∈ F.endpoints R) (eb : b ∈ F.endpoints R)
    (hz : z ∈ R) (ab : a < b) (bz : b < z)
    (hy : y ∈ R) (ay : a < y) (yb : y < b) : y ∈ F.endpoints R := by
  by_contra hn
  obtain ⟨x,hx,i,hi,j,hj,k,hk,p,hp,pa,pb⟩ := w.transfer gp avoid ea eb hz ab bz
  have fall := w.falls gp avoid pb hx hi hj hk hp hy (pa.lfg.trans ay).le yb hn
  exact w.separate gp avoid ea hy (mem_endpoints.mp eb).1 hz ay yb bz fall

theorem Witnesses.no_three_later (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (ea : a ∈ F.endpoints R) (eb : b ∈ F.endpoints R)
    (hr : r ∈ R) (hs : s ∈ R) (ht : t ∈ R)
    (ab : a < b) (br : b < r) (rs : r < s) (st : s < t) : False := by
  obtain ⟨ha,endA⟩ := mem_endpoints.mp ea
  obtain ⟨hb,endB⟩ := mem_endpoints.mp eb
  obtain ⟨x,_,i,_,j,_,k,_,p,hp,ca,cb⟩ := w.transfer gp avoid ea eb hr ab br
  obtain ⟨_,_,_,_,_,_,_,_,_,pk,cp⟩ := w.path hp
  have pa := w.finishes gp avoid ha ca.lfg (fun _ => ca.after gp avoid) cp pk
  have xa := ca.lab.trans (ca.lbd.trans (ca.lde.trans (ca.lef.trans ca.lfg)))
  have xab := cb.inside gp avoid ca.mg xa ab
  have bs := br.trans rs
  have abr := w.root_turn gp avoid endA hb hr ab br
  have abs' := w.root_turn gp avoid endA hb hs ab bs
  have brs := w.root_turn gp avoid endB hr hs br rs
  have brt := w.root_turn gp avoid endB hr ht br (rs.trans st)
  have bst := w.root_turn gp avoid endB hs ht bs st
  have prs : F.Path5 true x a b r s :=
    ⟨ca.ma,ca.mg,cb.mg,w.sub hr,w.sub hs,xa,ab,br,rs,xab,abr,brs⟩
  have prt : F.Path5 true x a b r t :=
    ⟨ca.ma,ca.mg,cb.mg,w.sub hr,w.sub ht,xa,ab,br,rs.trans st,xab,abr,brt⟩
  have pst : F.Path5 true x a b s t :=
    ⟨ca.ma,ca.mg,cb.mg,w.sub hs,w.sub ht,xa,ab,bs,st,xab,abs',bst⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ct⟩ := w.path ht
  rcases turn_cases gp true (w.sub hr) (w.sub hs) (w.sub ht) rs st with pos | neg
  · have full : F.Path6 true x a b r s t :=
      ⟨ca.ma,ca.mg,cb.mg,w.sub hr,w.sub hs,w.sub ht,xa,ab,br,rs,st,xab,abr,brs,pos⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,sk,cs⟩ := w.path hs
    have sep := w.finishes gp avoid ht st (fun _ => full.after gp avoid) cs sk
    exact last_gap gp avoid ca cb cp cs ct pst pa sep (full.after gp avoid ct.mb ct.lab)
  obtain ⟨_,_,_,_,m,mk,_,_,_,_,cr⟩ := w.path hr
  rcases lt_trichotomy m t with mt | eq | tm
  · exact trailing_late gp avoid ca cb cp cr ct prs prt pst pa mt neg
  · exact disjoint_left.mp w.disj mk (eq.symm ▸ ht)
  exact trailing_early gp avoid ca cb cp cr ct prs prt pst pa tm neg

end ES7.Frame
