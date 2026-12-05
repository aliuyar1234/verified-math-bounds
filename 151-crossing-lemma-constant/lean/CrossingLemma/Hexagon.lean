import CrossingLemma.RatTools
namespace CrossingLemma.Hexagon

abbrev Point := Q × Q
abbrev Segment := Point × Point

def orient (a b c : Point) := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
def crosses (s t : Segment) := decide (orient s.1 s.2 t.1 * orient s.1 s.2 t.2 < 0 ∧
  orient t.1 t.2 s.1 * orient t.1 t.2 s.2 < 0)

def u : Point := (-3,0)
def v : Point := (3,0)
def a : Point := (-2,3)
def b : Point := (2,3)
def c : Point := (2,-3)
def d : Point := (-2,-3)
def w : Point := (-1/10,1/8)

def old : List Segment := [(u,v),(u,b),(a,v),(u,c),(d,v)]
def star : List Segment := [(w,u),(w,v),(w,a),(w,b),(w,c)]

theorem auxiliary_hexagon_insertion :
    old.map (fun e => old.countP (crosses e)) = [0,1,1,1,1] ∧
    star.map (fun e => old.countP (crosses e)) = [0,0,1,1,2] ∧
    (old++star).all (fun e => (old++star).countP (crosses e) ≤ 2) = true := by decide +kernel
end CrossingLemma.Hexagon
