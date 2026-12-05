import AmbidextrousSofa.CoreBankAreas

namespace AmbidextrousSofa.Radix
open Set Ordered Ordered.Reference Schedule

def tq (i : Fin 44) := si (retainedIndex i)/co (retainedIndex i)
def nq (i : Fin 44) := co (retainedIndex i)/si (retainedIndex i)
@[simp] theorem cast_tq (i : Fin 44) : (tq i:ℝ)=coreSlope i := by simp [tq,coreSlope]
@[simp] theorem cast_nq (i : Fin 44) : (nq i:ℝ)=coreCot i := by simp [nq,coreCot]
def bVar (i : Fin 44) := Affine.var (1+2*i.val)
def cVar (i : Fin 44) := Affine.var (2+2*i.val)
def zVar := Affine.var 0

/-- The normalized rational value is stored once for repeated integer-row checks. -/
def coreKq : ℚ := 78031729214662054491362159077/27356236133364865362754156500
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem coreKq_exact : coreKq=coreNraw.rational-413/250 := by decide +kernel

theorem cast_coreKq : (coreKq:ℝ)=2*D coreSlope coreCot coreF coreG-413/250 := by
  simp [coreKq_exact,Frac.cast_rational,coreN_value]

def derivativeExpr {α} (s d : α → ℚ) (v : α → Affine) : List α → Affine
  | [] => .cn 0
  | [_] => .cn 0
  | a::b::t => (((v b).sub (v a)).mult ((d b-d a)/(s b-s a))).plus (derivativeExpr s d v (b::t))

theorem derivativeExpr_val {α} (s d : α → ℚ) (v : α → Affine) (x : Nat → ℝ) (ls : List α) :
    (derivativeExpr s d v ls).val x=firstVariation (fun i => (s i:ℝ)) (fun i => (v i).val x) (fun i => (d i:ℝ)) ls := by
  induction ls using List.twoStepInduction with
  | nil => simp [derivativeExpr,firstVariation]
  | singleton a => simp [derivativeExpr,firstVariation]
  | cons_cons a b t _ ih =>
    simp only [derivativeExpr,firstVariation,Affine.eval_plus,Affine.eval_mult,Affine.eval_sub,ih b,
      Rat.cast_div,Rat.cast_sub]
    ring

def ellExprRaw := derivativeExpr (Sum.elim (fun i => -(nq i)) tq)
  (Sum.elim coreGq coreFq) (Sum.elim cVar bVar) (nodes 43)

noncomputable def coreEll (ps : List PoseSupport) := edgeGradient coreSlope coreCot (coreLeft ps) (coreRight ps) coreF coreG

theorem ellExprRaw_val (ps : List PoseSupport) (z : ℝ) : ellExprRaw.val (coreColumn ps z)=coreEll ps := by
  rw [ellExprRaw,derivativeExpr_val]
  have hs : (fun i => ((Sum.elim (fun j => -(nq j)) tq i:ℚ):ℝ))=Sum.elim (fun j => -(coreCot j)) coreSlope := by
    funext j
    cases j <;> simp [nq,tq,coreCot,coreSlope]
  have hv : (fun i => (Sum.elim cVar bVar i).val (coreColumn ps z))=Sum.elim (coreRight ps) (coreLeft ps) := by
    funext j
    cases j <;> simp [bVar,cVar,core_B,core_C]
  have hg : (fun i => ((Sum.elim coreGq coreFq i:ℚ):ℝ))=Sum.elim coreG coreF := by
    funext j
    cases j <;> simp [cast_coreGq,cast_coreFq]
  rw [hs,hv,hg]
  rfl

/-- Coalesced exact edge coefficients, checked against the derivative of the full
88-node support path. This avoids repeating rational summation on every box. -/
def ellExpr : Affine := ⟨0,[
  (85,-46/2937),
  (87,85/89),
  (83,-32/2739),
  (81,-60/6059),
  (79,-252/23579),
  (77,-99/9367),
  (75,-15/1537),
  (73,-44/4293),
  (71,-95/9072),
  (69,-99/9296),
  (67,-21/1577),
  (65,-15/1349),
  (63,-260/25347),
  (61,-400/29631),
  (59,-150/13861),
  (57,-1700/186873),
  (55,-455/34689),
  (53,-11/775),
  (51,-36/2975),
  (49,-26/1785),
  (47,-8/495),
  (45,-238/23661),
  (43,-80/7887),
  (41,-14/825),
  (39,-48/2975),
  (37,-33/2380),
  (35,-21/1240),
  (33,-1521/92504),
  (31,-737/62291),
  (29,-200/13861),
  (27,-11/581),
  (25,-15/994),
  (23,-91/5396),
  (21,-135/6308),
  (19,-3/166),
  (17,-1/54),
  (15,-55/2862),
  (13,-589/30740),
  (11,-243/11020),
  (9,-33/1387),
  (7,-144/6059),
  (5,-247/8217),
  (3,-805/17622),
  (1,-53/178),
  (88,-53/178),
  (86,-805/17622),
  (84,-247/8217),
  (82,-144/6059),
  (80,-33/1387),
  (78,-243/11020),
  (76,-589/30740),
  (74,-55/2862),
  (72,-1/54),
  (70,-3/166),
  (68,-135/6308),
  (66,-91/5396),
  (64,-15/994),
  (62,-11/581),
  (60,-200/13861),
  (58,-737/62291),
  (56,-1521/92504),
  (54,-21/1240),
  (52,-33/2380),
  (50,-48/2975),
  (48,-14/825),
  (46,-80/7887),
  (44,-238/23661),
  (42,-8/495),
  (40,-26/1785),
  (38,-36/2975),
  (36,-11/775),
  (34,-455/34689),
  (32,-1700/186873),
  (30,-150/13861),
  (28,-400/29631),
  (26,-260/25347),
  (24,-15/1349),
  (22,-21/1577),
  (20,-99/9296),
  (18,-95/9072),
  (16,-44/4293),
  (14,-15/1537),
  (12,-99/9367),
  (10,-252/23579),
  (8,-60/6059),
  (6,-32/2739),
  (4,-46/2937),
  (2,85/89)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem ellExpr_exact : ellExpr.constant=ellExprRaw.constant ∧ ellExpr.terms=Affine.combine ellExprRaw.terms := by
  decide +kernel

theorem ellExpr_val (ps : List PoseSupport) (z : ℝ) : ellExpr.val (coreColumn ps z)=coreEll ps := by
  rw [← ellExprRaw_val,Affine.val,Affine.val,ellExpr_exact.1,ellExpr_exact.2,Affine.eval_combine]

def deltaExpr := (bVar 0).sub (cVar (Fin.last 43))
def hExpr := ellExpr.plus (zVar.mult coreKq)
def coreApexExpr (i : Fin 44) :=
  let w := 1/(tq i+nq i)
  ((Affine.cn (nq i*w)).plus (((bVar i).sub (cVar i)).mult w)).plus
    (zVar.mult ((coreFq i-coreGq i)*w))

theorem coreApexExpr_val (ps : List PoseSupport) (z : ℝ) (i : Fin 44) :
    (coreApexExpr i).val (coreColumn ps z)=apex (coreSlope i) (coreCot i)
      (coreLeft ps i+z*coreF i) (coreRight ps i+z*coreG i) := by
  simp only [coreApexExpr,bVar,cVar,zVar,Affine.eval_plus,Affine.eval_sub,Affine.eval_mult,Affine.eval_var,
    Affine.eval_cn,core_z,core_B,core_C,Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_sub,
    cast_coreFq,cast_coreGq,cast_tq,cast_nq]
  change ((coreCot i)*(1/(coreSlope i+coreCot i))+
    (1/(coreSlope i+coreCot i))*(coreLeft ps i-coreRight ps i))+
    (coreF i-coreG i)*(1/(coreSlope i+coreCot i))*z=_
  unfold apex
  ring

def retainedApex : List (Fin 44) := (List.finRange 44).filter (fun k =>
  k.val=0 || k.val=43 || k.val%4=2 || (43-k.val)%4=2)
def coreForms : List Affine := retainedApex.map coreApexExpr++[hExpr,deltaExpr,zVar,ellExpr,bVar 0,cVar (Fin.last 43)]

end AmbidextrousSofa.Radix
