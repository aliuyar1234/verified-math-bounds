import ES7.Paths

noncomputable section
namespace ES7.Frame
open Finset
variable {S : Finset Point} {F : Frame S} {c : Bool} {K R T : Finset ℝ}
  {a b d e f g z i j k l x : ℝ}

theorem clash7 (avoid : ¬ HasHeptagon S) (p : F.Path7 true a b d e f g z) : False := by
  have h := single_bound avoid p.sub p.chain
  rw [p.card] at h
  omega

theorem clash6 (avoid : ¬ HasHeptagon S) (p : F.Path6 false a b d e f g) : False := by
  have h := cap_bound avoid p.sub p.chain
  rw [p.card] at h
  omega

theorem clash63 (avoid : ¬ HasHeptagon S) (p : F.Path6 true a b d e f g)
    (q : F.Path3 false a i g) : False := by
  have h := polygon_bound avoid p.sub q.sub p.span q.span p.chain q.chain (q.lab.trans q.lbd)
  rw [p.card,q.card] at h
  omega

theorem clash54 (avoid : ¬ HasHeptagon S) (p : F.Path5 c a b d e f)
    (q : F.Path4 (!c) a i j f) : False := by
  have h := polygon_bound avoid p.sub q.sub p.span q.span p.chain q.chain
    (q.lab.trans (q.lbd.trans q.lde))
  rw [p.card,q.card] at h
  omega

theorem Path6.after (p : F.Path6 true a b d e f g)
    (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    (hz : z ∈ F.Q) (gz : g < z) : F.turn false f g z :=
  nonextension gp avoid p.sub p.card p.chain (by simp) (by simp) hz p.lfg gz p.last

theorem Path6.before (p : F.Path6 true a b d e f g)
    (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    (hz : z ∈ F.Q) (za : z < a) : F.turn false z a b := by
  rcases turn_cases gp true hz p.ma p.mb za p.lab with h | h
  · exact (clash7 avoid (show F.Path7 true z a b d e f g from
      ⟨hz,p.ma,p.mb,p.md,p.me,p.mf,p.mg,za,p.lab,p.lbd,p.lde,p.lef,p.lfg,
       h,p.tabd,p.tbde,p.tdef,p.tefg⟩)).elim
  exact h

theorem Path6.inside (p : F.Path6 true a b d e f g)
    (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    (hz : z ∈ F.Q) (az : a < z) (zg : z < g) : F.turn true a z g :=
  chord gp avoid p.sub p.card p.chain p.span hz az zg

theorem Path6.toEnd (p : F.Path6 true a b d e f g)
    (ha : a ∈ R) (hb : b ∈ R) (hd : d ∈ R) (he : e ∈ R) (hf : f ∈ R) (hg : g ∈ R) :
    F.Ends true R 6 g :=
  ⟨_,insert_subset ha (insert_subset hb (insert_subset hd (insert_subset he (insert_subset hf
    (singleton_subset_iff.mpr hg))))),p.card,p.chain,p.span.2.1,fun i hi => (p.span.2.2 i hi).2⟩

theorem Path6.replace (p : F.Path6 true a b d e f g)
    (gp : GeneralPosition S) (hx : x ∈ F.Q) (fx : f < x) (xg : x < g)
    (h : F.turn false f x g) : F.Path6 true a b d e f x := by
  refine ⟨p.ma,p.mb,p.md,p.me,p.mf,hx,p.lab,p.lbd,p.lde,p.lef,fx,p.tabd,p.tbde,p.tdef,?_⟩
  rcases turn_cases gp true p.me p.mf hx p.lef fx with pos | neg
  · exact pos
  exact (p.tefg.flip (join p.me p.mf hx p.mg p.lef fx xg neg h).1).elim

theorem Witnesses.path (w : F.Witnesses K R) (hx : x ∈ R) :
    ∃ b ∈ K, ∃ d ∈ K, ∃ e ∈ K, ∃ f ∈ K, ∃ g ∈ K, F.Path6 true x b d e f g := by
  obtain ⟨T,ts,tl,tc,xt,mn⟩ := w.cup _ hx
  obtain ⟨a,b,d,e,f,g,p,rfl⟩ := unpack6 (Subset.trans ts (insert_subset (w.sub hx) w.bal.1)) tl tc
  have ax := (p.span.2.2 x xt).1.antisymm (mn _ p.span.1)
  subst a
  have mem : ∀ i ∈ ({x,b,d,e,f,g} : Finset ℝ), x < i → i ∈ K :=
    fun _ hi xi => (mem_insert.mp (ts hi)).resolve_left xi.ne'
  exact ⟨b,mem b (by simp) p.lab,d,mem d (by simp) (p.lab.trans p.lbd),
    e,mem e (by simp) (p.lab.trans (p.lbd.trans p.lde)),
    f,mem f (by simp) (p.lab.trans (p.lbd.trans (p.lde.trans p.lef))),
    g,mem g (by simp) (p.lab.trans (p.lbd.trans (p.lde.trans (p.lef.trans p.lfg)))),p⟩

theorem end_path (sub : R ⊆ F.Q) (e : F.Ends true R 6 x) :
    ∃ a ∈ R, ∃ b ∈ R, ∃ d ∈ R, ∃ y ∈ R, ∃ f ∈ R, F.Path6 true a b d y f x := by
  obtain ⟨T,ts,tl,tc,xt,mx⟩ := e
  obtain ⟨a,b,d,y,f,g,p,rfl⟩ := unpack6 (Subset.trans ts sub) tl tc
  have eq := (p.span.2.2 x xt).2.antisymm (mx _ p.span.2.1)
  subst g
  exact ⟨a,ts (by simp),b,ts (by simp),d,ts (by simp),y,ts (by simp),f,ts (by simp),p⟩

theorem Witnesses.third_last (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (p : F.Path6 true a b d e f g) (hg : g ∈ R)
    (ee : F.Ends true R 6 e) : False := by
  obtain ⟨q,_,r,_,s,_,t,_,u,_,h⟩ := w.path hg
  have ag := p.lab.trans (p.lbd.trans (p.lde.trans (p.lef.trans p.lfg)))
  have gu := h.lab.trans (h.lbd.trans (h.lde.trans (h.lef.trans h.lfg)))
  have fq := p.lfg.trans h.lab
  have efq : F.turn false e f q := by
    rcases turn_cases gp true p.me p.mf h.mb p.lef fq with pos | neg
    · exact (clash63 avoid
        (show F.Path6 true a b d e f q from ⟨p.ma,p.mb,p.md,p.me,p.mf,h.mb,p.lab,
          p.lbd,p.lde,p.lef,fq,p.tabd,p.tbde,p.tdef,pos⟩)
        (show F.Path3 false a g q from ⟨p.ma,p.mg,h.mb,ag,h.lab,h.before gp avoid p.ma ag⟩)).elim
    exact neg
  have fqr : F.turn false f q r := by
    rcases turn_cases gp true p.mf h.mb h.md fq h.lbd with pos | neg
    · exact (clash63 avoid
        (show F.Path6 true f q r s t u from ⟨p.mf,h.mb,h.md,h.me,h.mf,h.mg,fq,
          h.lbd,h.lde,h.lef,h.lfg,pos,h.tbde,h.tdef,h.tefg⟩)
        (show F.Path3 false f g u from ⟨p.mf,p.mg,h.mg,p.lfg,gu,p.after gp avoid h.mg gu⟩)).elim
    exact neg
  have j : F.Path4 false e f q r := ⟨p.me,p.mf,h.mb,h.md,p.lef,fq,h.lbd,efq,fqr⟩
  exact w.no_start_four gp avoid ee
    ⟨_,j.sub,j.card,j.chain,j.span.1,fun i hi => (j.span.2.2 i hi).1⟩

end ES7.Frame
