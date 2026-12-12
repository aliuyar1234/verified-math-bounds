import ES7.Truncate

/-! The three-chain bridge. The second vertex of the outgoing cap must
differ from the end of the outgoing six-cup. -/
noncomputable section
namespace ES7.Frame
open Finset
variable {S : Finset Point} {F : Frame S} {K R T V J W : Finset ℝ}
  {a b d x y z s u t v f q r : ℝ} {c : Bool}

theorem triple (ha : a ∈ F.Q) (hb : b ∈ F.Q) (hd : d ∈ F.Q)
    (ab : a < b) (bd : b < d) (h : F.turn c a b d) :
    F.chain c {a,b,d} := by
  have two : F.chain c {b,d} := by
    intro i hi j hj k hk ij jk
    simp only [mem_insert,mem_singleton] at hi hj hk
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      rcases hk with h' | h' <;> linarith
  apply two.prepend (insert_subset hb (singleton_subset_iff.mpr hd)) ha
    (mem_insert_self _ _) (by simp) ab bd _ h
  simp_all

theorem chord (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    (sub : T ⊆ F.Q) (sz : T.card = 6) (ch : F.chain true T)
    (tt : Between T a d) (hb : b ∈ F.Q) (ab : a < b) (bd : b < d) :
    F.turn true a b d := by
  rcases turn_cases gp true (sub tt.1) hb (sub tt.2.1) ab bd with pos | neg
  · exact pos
  have ht : Between {a,b,d} a d := by
    refine ⟨by simp,by simp,?_⟩
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> constructor <;> linarith
  have small := polygon_bound avoid sub
    (insert_subset (sub tt.1) (insert_subset hb (singleton_subset_iff.mpr (sub tt.2.1))))
    tt ht ch (triple (sub tt.1) hb (sub tt.2.1) ab bd neg) (ab.trans bd)
  rw [card_insert_of_notMem (by simp [ab.ne, (ab.trans bd).ne]), card_pair bd.ne, sz] at small
  omega

private theorem double_append (avoid : ¬ HasHeptagon S)
    (sub : T ⊆ F.Q) (sz : T.card = 5) (ch : F.chain true T)
    (hf : f ∈ T) (hs : s ∈ T) (fs : f < s) (last : ∀ i ∈ T, i ≠ s → i ≤ f)
    (mx : ∀ i ∈ T, i ≤ s) (ha : a ∈ F.Q) (hb : b ∈ F.Q)
    (sa : s < a) (ab : a < b) (h : F.turn true f s a) (h' : F.turn true s a b) : False := by
  have c1 := ch.append sub hf hs ha fs sa last h
  have an : a ∉ T := fun ht => sa.not_ge (mx a ht)
  have bn : b ∉ insert a T := by
    intro hm
    exact (sa.trans ab).not_ge (mx b ((mem_insert.mp hm).resolve_left ab.ne'))
  have c2 := c1.append (insert_subset ha sub) (mem_insert_of_mem hs)
    (mem_insert_self _ _) hb sa ab
    (fun i hi ne => mx i ((mem_insert.mp hi).resolve_left ne)) h'
  have le := single_bound avoid (insert_subset hb (insert_subset ha sub)) c2
  rw [card_insert_of_notMem bn,card_insert_of_notMem an,sz] at le
  omega

private theorem double_prepend (avoid : ¬ HasHeptagon S)
    (sub : T ⊆ F.Q) (sz : T.card = 4) (ch : F.chain false T)
    (hq : q ∈ T) (hr : r ∈ T) (qr : q < r) (first : ∀ i ∈ T, i ≠ q → r ≤ i)
    (mn : ∀ i ∈ T, q ≤ i) (ha : a ∈ F.Q) (hb : b ∈ F.Q)
    (ab : a < b) (bq : b < q) (h : F.turn false a b q) (h' : F.turn false b q r) : False := by
  have c1 := ch.prepend sub hb hq hr bq qr first h'
  have bn : b ∉ T := fun ht => bq.not_ge (mn b ht)
  have an : a ∉ insert b T := by
    intro hm
    exact (ab.trans bq).not_ge (mn a ((mem_insert.mp hm).resolve_left ab.ne))
  have c2 := c1.prepend (insert_subset hb sub) ha (mem_insert_self _ _)
    (mem_insert_of_mem hq) ab bq (fun i hi ne => mn i ((mem_insert.mp hi).resolve_left ne)) h
  have le := cap_bound avoid (insert_subset ha (insert_subset hb sub)) c2
  rw [card_insert_of_notMem an,card_insert_of_notMem bn,sz] at le
  omega

theorem bridge (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    (incoming : F.Ends true F.Q 5 s)
    (vs : V ⊆ F.Q) (vl : V.card = 6) (vc : F.chain true V) (span : Between V s t)
    (js : J ⊆ F.Q) (jl : J.card = 5) (jc : F.chain false J)
    (sj : s ∈ J) (qj : q ∈ J) (sq : s < q) (first : ∀ i ∈ J, i ≠ s → q ≤ i)
    (diff : q ≠ t) : False := by
  obtain ⟨T,ts,tl,tc,st,mx⟩ := incoming
  obtain ⟨f,ft,fs,last⟩ := penultimate st (by omega) mx
  have ff := ts ft
  have ss := ts st
  have qq := js qj
  have tt := vs span.2.1
  have fsq : F.turn true f s q := by
    rcases turn_cases gp true ff ss qq fs sq with pos | neg
    · exact pos
    have fn : f ∉ J := fun h => (fs.trans sq).not_ge (first _ h fs.ne)
    have le := cap_bound avoid (insert_subset ff js) (jc.prepend js ff sj qj fs sq first neg)
    rw [card_insert_of_notMem fn,jl] at le
    omega
  have append := fun {a b} => double_append (a := a) (b := b) avoid ts tl tc ft st fs last mx
  rcases diff.lt_or_gt with qt | tq
  · exact append qq tt sq qt fsq (chord gp avoid vs vl vc span qq sq qt)
  obtain ⟨u,uv,ut,lastU⟩ := penultimate span.2.1 (by omega) (fun i hi => (span.2.2 i hi).2)
  have uu := vs uv
  have utq := nonextension gp avoid vs vl vc uv span.2.1 qq ut tq lastU
  have qj' := mem_erase.mpr ⟨sq.ne',qj⟩
  have mn : ∀ i ∈ J.erase s, q ≤ i := fun i hi => first i (mem_of_mem_erase hi) (mem_erase.mp hi).1
  have jl' : (J.erase s).card = 4 := by rw [card_erase_of_mem sj,jl]
  obtain ⟨r,hr,qr,secondR⟩ := second qj' (by omega) mn
  have rr := js (mem_of_mem_erase hr)
  have sqr := jc s sj q qj r (mem_of_mem_erase hr) sq qr
  have prepend := fun {a b} => double_prepend (a := a) (b := b) avoid (Subset.trans (erase_subset _ _) js)
    jl' (jc.subset (erase_subset _ _)) qj' hr qr secondR mn
  have negqr : ∀ i ∈ F.Q, s < i → i < q → F.turn true s i q → F.turn false i q r := by
    intro i hi si iq siq
    rcases turn_cases gp true hi qq rr iq qr with pos | neg
    · exact ((join ss hi qq rr si iq qr siq pos).2.flip sqr).elim
    exact neg
  have ue := mem_erase.mpr ⟨ut.ne,uv⟩
  have vl' : (V.erase t).card = 5 := by rw [card_erase_of_mem span.2.1,vl]
  have mxu : ∀ i ∈ V.erase t, i ≤ u := fun i hi => lastU i (mem_of_mem_erase hi) (mem_erase.mp hi).1
  obtain ⟨v,hv,vu,lastV⟩ := penultimate ue (by omega) mxu
  have vv := vs (mem_of_mem_erase hv)
  have su := (span.2.2 _ (mem_of_mem_erase hv)).1.trans_lt vu
  have sT := su.trans ut
  rcases turn_cases gp true ss tt qq sT tq with stq | stq
  · exact prepend uu tt ut tq utq (negqr t tt sT tq stq)
  have uq := ut.trans tq
  rcases turn_cases gp true ss uu qq su uq with suq | suq
  · rcases turn_cases gp true vv uu qq vu uq with vuq | vuq
    · have ve := Subset.trans (erase_subset t V) vs
      have c6 := (vc.subset (erase_subset _ _)).append ve hv ue qq vu uq lastV vuq
      have qn : q ∉ V.erase t := fun h => uq.not_ge (mxu _ h)
      have span' : Between (insert q (V.erase t)) s q := by
        refine ⟨mem_insert_of_mem (mem_erase.mpr ⟨sT.ne,span.1⟩),mem_insert_self _ _,?_⟩
        intro i hi
        rcases mem_insert.mp hi with rfl | he
        · exact ⟨sq.le,le_rfl⟩
        exact ⟨(span.2.2 _ (mem_of_mem_erase he)).1,(mxu _ he).trans uq.le⟩
      exact (chord gp avoid (insert_subset qq ve) (by rw [card_insert_of_notMem qn,vl'])
        c6 span' tt sT tq).flip stq
    exact prepend vv uu vu uq vuq (negqr u uu su uq suq)
  rcases turn_cases gp true ff ss uu fs su with fsu | fsu
  · exact append uu tt su ut fsu (vc s span.1 u uv t span.2.1 su ut)
  exact fsq.flip (join ff ss uu qq fs su uq fsu suq).1

end ES7.Frame
