import Rota.Repair.Rules
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/- Gate meanings for isolated-four.z. The indices of omitted true
   premises are interpreted via the marked independent sets. -/
namespace Rota.Fifteen.Repair.IsolatedFour
def g4834 (I : Test) : Prop  := ¬ I 2078 ∨ ¬ I 1054
def g4835 (I : Test) : Prop  := I 1054 ∨ I 2078
def g4836 (I : Test) : Prop  := ¬ I 4126 ∨ g4834 I
def g4837 (I : Test) : Prop  := ¬ g4835 I ∨ ¬ I 4126
def g4838 (I : Test) : Prop  := ¬ g4837 I ∨ ¬ g4834 I
def g4839 (I : Test) : Prop  := I 4126 ∨ g4835 I
def g4840 (I : Test) : Prop  := ¬ g4838 I ∨ ¬ I 8222
def g4841 (I : Test) : Prop  := ¬ g4840 I ∨ ¬ g4836 I
def g4842 (I : Test) : Prop  := ¬ g4839 I ∨ ¬ I 8222
def g4843 (I : Test) : Prop  := ¬ g4842 I ∨ g4838 I
def g4844 (I : Test) : Prop  := I 8222 ∨ g4839 I
def g4845 (I : Test) : Prop  := ¬ g4843 I ∨ ¬ I 16414
def g4846 (I : Test) : Prop  := ¬ g4845 I ∨ g4841 I
def g4847 (I : Test) : Prop  := ¬ g4844 I ∨ ¬ I 16414
def g4848 (I : Test) : Prop  := ¬ g4847 I ∨ g4843 I
def g4849 (I : Test) : Prop  := I 16414 ∨ g4844 I
def a4834 (I : Test) (i : Nat) : Prop := (if i < 4842 then (if i < 4838 then (if i < 4836 then (if i < 4835 then g4834 I else g4835 I) else (if i < 4837 then g4836 I else g4837 I)) else (if i < 4840 then (if i < 4839 then g4838 I else g4839 I) else (if i < 4841 then g4840 I else g4841 I))) else (if i < 4846 then (if i < 4844 then (if i < 4843 then g4842 I else g4843 I) else (if i < 4845 then g4844 I else g4845 I)) else (if i < 4848 then (if i < 4847 then g4846 I else g4847 I) else (if i < 4849 then g4848 I else g4849 I))))
def aux (I : Test) (i : Nat) : Prop := a4834 I i

def e0 (I : Test) : Prop := ¬ I 15 ∨ False
def e1 (I : Test) : Prop := ¬ I 31 ∨ False
def e2 (I : Test) : Prop := I 46 ∨ False
def e3 (I : Test) : Prop := ¬ I 62 ∨ False
def e4 (I : Test) : Prop := I 78 ∨ False
def e5 (I : Test) : Prop := ¬ I 94 ∨ False
def e6 (I : Test) : Prop := I 142 ∨ False
def e7 (I : Test) : Prop := ¬ I 158 ∨ False
def e8 (I : Test) : Prop := I 270 ∨ False
def e9 (I : Test) : Prop := ¬ I 286 ∨ False
def e10 (I : Test) : Prop := I 526 ∨ False
def e11 (I : Test) : Prop := I 542 ∨ False
def e12 (I : Test) : Prop := g4846 I ∨ False
def e13 (I : Test) : Prop := ¬ I 2078 ∨ I 1054 ∨ False
def e14 (I : Test) : Prop := ¬ I 4126 ∨ I 2078 ∨ False
def e15 (I : Test) : Prop := ¬ I 8222 ∨ I 4126 ∨ False

def Special (I : Test) :=
  e0 I ∧
  e1 I ∧
  e2 I ∧
  e3 I ∧
  e4 I ∧
  e5 I ∧
  e6 I ∧
  e7 I ∧
  e8 I ∧
  e9 I ∧
  e10 I ∧
  e11 I ∧
  e12 I ∧
  e13 I ∧
  e14 I ∧
  e15 I

end Rota.Fifteen.Repair.IsolatedFour
