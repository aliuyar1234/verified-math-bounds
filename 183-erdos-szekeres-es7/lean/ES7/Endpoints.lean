import ES7.Bridge

noncomputable section
namespace ES7.Frame
open Finset
variable {S : Finset Point} {F : Frame S} {K R T V W : Finset ℝ}
  {a b d x y z s u t v f q r : ℝ}

/-- The retained cup, with its endpoint made explicit. -/
theorem Witnesses.retained (w : F.Witnesses K R) (hx : x ∈ R) :
    ∃ V ⊆ insert x K, ∃ t ∈ K, V.card = 6 ∧ F.chain true V ∧ Between V x t := by
  obtain ⟨V,hv,sz,ch,xv,mn⟩ := w.cup _ hx
  obtain ⟨t,ht,mt⟩ := exists_max_image V id (card_pos.mp (by omega))
  obtain ⟨a,ha,xa,_⟩ := second xv (by omega) mn
  have xt := xa.trans_le (show a ≤ t from mt a ha)
  exact ⟨V,hv,t,(mem_insert.mp (hv ht)).resolve_left xt.ne',sz,ch,xv,ht,
    fun i hi => ⟨mn i hi,mt i hi⟩⟩

theorem Witnesses.no_prepend (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (hx : x ∈ R) (ha : a ∈ F.Q) (ax : a < x) :
    ∃ q ∈ K, x < q ∧ F.turn false a x q := by
  obtain ⟨V,hv,sz,ch,xv,mn⟩ := w.cup _ hx
  obtain ⟨q,hq,xq,hfirst⟩ := second xv (by omega) mn
  have vq := Subset.trans hv (insert_subset (w.sub hx) w.bal.1)
  refine ⟨q,(mem_insert.mp (hv hq)).resolve_left xq.ne',xq,?_⟩
  rcases turn_cases gp true ha (w.sub hx) (vq hq) ax xq with pos | neg
  · have le := single_bound avoid (insert_subset ha vq) (ch.prepend vq ha xv hq ax xq hfirst pos)
    rw [card_insert_of_notMem (fun h => ax.not_ge (mn a h)),sz] at le
    omega
  exact neg

theorem Witnesses.no_start_four (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (endp : F.Ends true R 6 x) : ¬ F.Starts false F.Q 4 x := by
  obtain ⟨U,hu,ul,uc,xu,mx⟩ := endp
  obtain ⟨p,hp,px,last⟩ := penultimate xu (by omega) mx
  have ps := w.sub (hu hp)
  have xs := w.sub (hu xu)
  have us := Subset.trans hu w.sub
  have incoming : F.Ends true F.Q 5 p :=
    ⟨U.erase x, Subset.trans (erase_subset _ _) us,by rw [card_erase_of_mem xu,ul],
      uc.subset (erase_subset _ _),mem_erase.mpr ⟨px.ne,hp⟩,
      fun i hi => last _ (mem_of_mem_erase hi) (mem_erase.mp hi).1⟩
  rintro ⟨J,js,jl,jc,xj,mn⟩
  obtain ⟨q,hq,xq,first⟩ := second xj (by omega) mn
  have neg := nonextension gp avoid us ul uc hp xu (js hq) px xq last
  have cp := jc.prepend js ps xj hq px xq first neg
  obtain ⟨V,vs,t,tk,vl,vc,span⟩ := w.retained (hu hp)
  have pn : p ∉ J := fun h => px.not_ge (mn _ h)
  have xt : x ≠ t := fun e => disjoint_left.mp w.disj tk (e ▸ hu xu)
  exact bridge gp avoid incoming (Subset.trans vs (insert_subset ps w.bal.1)) vl vc span
    (insert_subset ps js) (by rw [card_insert_of_notMem pn,jl]) cp (mem_insert_self _ _)
    (mem_insert_of_mem xj) px (fun i hi ne => mn _ ((mem_insert.mp hi).resolve_left ne)) xt

theorem Witnesses.root_turn (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (endp : F.Ends true R 6 x)
    (hy : y ∈ R) (hz : z ∈ R) (xy : x < y) (yz : y < z) : F.turn true x y z := by
  have xx : x ∈ F.Q := by
    obtain ⟨_,hs,_,_,hm,_⟩ := endp
    exact w.sub (hs hm)
  have yy := w.sub hy
  have zz := w.sub hz
  rcases turn_cases gp true xx yy zz xy yz with pos | neg
  · exact pos
  obtain ⟨q,hq,zq,h⟩ := w.no_prepend gp avoid hz yy yz
  have qq := w.bal.1 hq
  have tr := triple xx yy zz xy yz neg
  have st := insert_subset xx (insert_subset yy (singleton_subset_iff.mpr zz))
  have ch := tr.append st (by simp : y ∈ ({x,y,z} : Finset ℝ)) (by simp) qq yz zq
    (by intro i hi ne; simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> first | contradiction | linarith) h
  apply (w.no_start_four gp avoid endp _).elim
  refine ⟨_,insert_subset qq st,?_,ch,by simp,?_⟩
  · rw [card_insert_of_notMem (by simp [zq.ne', (yz.trans zq).ne', (xy.trans (yz.trans zq)).ne']),
      card_insert_of_notMem (by simp [xy.ne, (xy.trans yz).ne]),card_pair yz.ne]
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> linarith

def endpoints (F : Frame S) (R : Finset ℝ) : Finset ℝ := by
  classical
  exact R.filter (F.Ends true R 6)

theorem mem_endpoints : x ∈ F.endpoints R ↔ x ∈ R ∧ F.Ends true R 6 x := by
  classical
  exact mem_filter

theorem Witnesses.endpoint_chain (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) : F.chain true (F.endpoints R) :=
  fun _ hi _ hj _ hk => w.root_turn gp avoid (mem_endpoints.mp hi).2
    (mem_endpoints.mp hj).1 (mem_endpoints.mp hk).1

theorem remaining (F : Frame S) (R : Finset ℝ) :
    ¬ F.Has true (R \ F.endpoints R) 6 := by
  intro h
  obtain ⟨x,hx,e⟩ := h.ends (by decide)
  exact (mem_sdiff.mp hx).2 (mem_endpoints.mpr ⟨(mem_sdiff.mp hx).1,e.mono sdiff_subset⟩)

theorem Witnesses.endpoint_count (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) : (F.endpoints R).card ≤ 6 :=
  single_bound avoid (fun _ h => w.sub (mem_endpoints.mp h).1) (w.endpoint_chain gp avoid)

theorem Witnesses.rejected_count (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) : R.card ≤ 41 := by
  have he := w.endpoint_count gp avoid
  have ss : F.endpoints R ⊆ R := fun _ h => (mem_endpoints.mp h).1
  have sz : (R \ F.endpoints R).card ≤ 35 :=
    cup_cap gp (Subset.trans sdiff_subset w.sub) 4 3 (F.remaining R)
      (fun h => w.no_cap gp avoid (h.mono sdiff_subset))
  rw [card_sdiff_of_subset ss] at sz
  omega

end ES7.Frame
