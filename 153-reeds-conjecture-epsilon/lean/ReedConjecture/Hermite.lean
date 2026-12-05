import Init
namespace Reed.Hermite
open Std Lean.Grind
inductive Node where
  | n0 | n1 | n2 | n3 | n4 | n5 | n6 | n7
deriving DecidableEq, Repr
structure Data (K : Type) where
  a : K
  b : K
  c : K
  p0 : K
  p1 : K
  p2 : K
  p3 : K
  p4 : K
  t0 : K
  t1 : K
  t2 : K
  t3 : K
  k0 : K
  k1 : K
  k2 : K
  u0 : K
  v0 : K
  v1 : K
  w0 : K
  w1 : K
  w2 : K
variable {K : Type} [Field K]
def data : Node → Data K
  | .n0 => ⟨(3/10),(1/2),(9/20),1,(11648/24025),(8416/24025),(-512/4805),(256/961),1,(1676/343),(-5940/343),(14400/343),1,(-28/75),(716/75),(128/961),(16500/343),(6900/343),(229/25),(817/180),(1037/450)⟩
  | .n1 => ⟨(7/20),(1/2),(1/2),1,(12/25),(28/75),(-32/225),(64/225),1,(14684/2197),(-56080/2197),(110400/2197),1,(-28/75),(716/75),(32/225),(126000/2197),(52400/2197),(229/25),(817/180),(1037/450)⟩
  | .n2 => ⟨(1/4),(2/5),(2/5),1,(391/800),(529/1600),(-3/40),(1/4),1,(100/27),(-304/27),(320/9),1,(78805/94864),(1307675/189728),(1/8),(368/9),(464/27),(7726325/1138368),(10370175/3035648),(8051275/4553472)⟩
  | .n3 => ⟨(1/5),(3/10),(3/10),1,(3572/7225),(2164/7225),(-32/1445),(64/289),1,(47/16),(-215/32),(975/32),1,(402640/277729),(12847900/2499561),(32/289),(1125/32),(475/32),(38902175/7498683),(26486725/9998244),(20927675/14997366)⟩
  | .n4 => ⟨(1/10),(3/20),(1/5),1,(112/225),(187/675),(8/405),(16/81),1,(1588/729),(-460/729),(5600/243),1,(3077142040/1676974347),(17490979600/5030923041),(8/81),(6500/243),(8300/729),(54823516700/15092769123),(9516878725/5030923041),(15395990350/15092769123)⟩
  | .n5 => ⟨(2/5),(3/5),(11/20),1,(9968/21025),(8416/21025),(-768/4205),(256/841),1,(254/27),(-995/27),(550/9),1,(-433610/160083),(6609025/480249),(128/841),(625/9),(775/27),(74043575/5762988),(6871075/1097712),(35859575/11525976)⟩
  | .n6 => ⟨(9/20),(7/10),(13/20),1,(928/2025),(2848/6075),(-1024/3645),(256/729),1,(18052/1331),(-70320/1331),(100800/1331),1,(-448865/61009),(1272850/61009),(128/729),(114000/1331),(46800/1331),(3464075/183027),(2209275/244036),(804475/183027)⟩
  | .n7 => ⟨(8/25),(11/20),(1/2),1,(12/25),(28/75),(-32/225),(64/225),1,(27106/4913),(-99725/4913),(221250/4913),1,(-903616760/670654609),(7644451600/670654609),(32/225),(253125/4913),(105625/4913),(21709468700/2011963827),(3556126725/670654609),(5360630350/2011963827)⟩

def pair (d : Data K) (x : K) := d.p0+x*(d.p1+x*(d.p2+x*(d.p3+x*d.p4)))
def triple (d : Data K) (x : K) := d.t0+x*(d.t1+x*(d.t2+x*d.t3))
def quartet (d : Data K) (x : K) := d.k0+x*(d.k1+x*d.k2)
def linear (d : Data K) (x : K) := d.v0*(1-3*x/2)+d.v1*(3*x/2)
def quadratic (d : Data K) (x : K) := d.w0*(1-x)^2+2*d.w1*x*(1-x)+d.w2*x^2

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem identities (n : Node) (x : K) :
    let d := data (K := K) n
    1-pair d x*(1-x/2) = d.u0*x*(x-d.c)^2*(x-3/4)^2 ∧
    triple d x*(1-x)^2-1 = x*(x-d.a)^2*(2/3-x)*linear d x ∧
    1-quartet d x*(1-x/2)*(1-2*x/3)*(1-3*x/4) = x*(x-d.b)^2*quadratic d x := by
  cases n <;> simp only [data,pair,triple,quartet,linear,quadratic] <;> grind

theorem positiveCoefficients (n : Node) :
    let d := data (K := K) n
    0 < d.u0 ∧ 0 ≤ d.v0 ∧ 0 ≤ d.v1 ∧ 0 ≤ d.w0 ∧ 0 ≤ d.w1 ∧ 0 ≤ d.w2 := by
  cases n <;> simp only [data] <;> grind

theorem remainderSigns (n : Node) (x : K) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    let d := data (K := K) n
    pair d x*(1-x/2) ≤ 1 ∧
    (x ≤ 2/3 → 1 ≤ triple d x*(1-x)^2) ∧
    quartet d x*(1-x/2)*(1-2*x/3)*(1-3*x/4) ≤ 1 := by
  let d := data (K := K) n
  obtain ⟨hp, ht, hk⟩ := identities n x
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := positiveCoefficients (K := K) n
  change 0 < d.u0 at ha
  change 0 ≤ d.v0 at hb
  change 0 ≤ d.v1 at hc
  change 0 ≤ d.w0 at hd
  change 0 ≤ d.w1 at he
  change 0 ≤ d.w2 at hf
  have pos := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (show 0 ≤ d.u0 by grind) hx)
    (OrderedRing.sq_nonneg (a := x-d.c))) (OrderedRing.sq_nonneg (a := x-3/4))
  refine ⟨?_, ?_, ?_⟩
  · grind
  · intro hu
    have hl : 0 ≤ linear d x := by
      unfold linear
      have := OrderedRing.mul_nonneg hb (show 0 ≤ 1-3*x/2 by grind)
      have := OrderedRing.mul_nonneg hc (show 0 ≤ 3*x/2 by grind)
      grind
    have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg hx (OrderedRing.sq_nonneg (a := x-d.a)))
      (show 0 ≤ 2/3-x by grind)) hl
    grind
  · have hq : 0 ≤ quadratic d x := by
      unfold quadratic
      have := OrderedRing.mul_nonneg hd (OrderedRing.sq_nonneg (a := 1-x))
      have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg he hx) (show 0 ≤ 1-x by grind)
      have := OrderedRing.mul_nonneg hf (OrderedRing.sq_nonneg (a := x))
      grind
    have := OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg hx (OrderedRing.sq_nonneg (a := x-d.b))) hq
    grind
end Reed.Hermite
