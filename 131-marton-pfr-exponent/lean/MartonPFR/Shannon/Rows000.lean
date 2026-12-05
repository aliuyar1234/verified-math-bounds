import MartonPFR.BinaryRows

open Convexity

namespace MartonPFR.BinaryRows.Rows000

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def rows : Array RowWitness := #[
  ⟨#[2],
   #[4],
   #[],
   #[4,2],
   #[],
   #[],
   #[[],[0]],
   #[[0],[]]⟩,
  ⟨#[2],
   #[12],
   #[],
   #[12,2],
   #[],
   #[],
   #[[],[0]],
   #[[0],[]]⟩,
  ⟨#[2],
   #[28],
   #[],
   #[28,2],
   #[],
   #[],
   #[[],[0]],
   #[[0],[]]⟩,
  ⟨#[2],
   #[60],
   #[],
   #[60,2],
   #[],
   #[],
   #[[],[0]],
   #[[0],[]]⟩,
  ⟨#[4,2],
   #[5,3],
   #[6],
   #[4,2,1],
   #[[0,1]],
   #[[0,1]],
   #[[0],[1],[0]],
   #[[],[],[0]]⟩,
  ⟨#[6],
   #[24],
   #[],
   #[24,6],
   #[],
   #[],
   #[[],[0]],
   #[[0],[]]⟩,
  ⟨#[9,2],
   #[11,4],
   #[11],
   #[9,4,2],
   #[[0,1]],
   #[[0]],
   #[[0],[],[1]],
   #[[],[1],[]]⟩,
  ⟨#[9,4,2],
   #[8,5,3],
   #[11,6],
   #[8,4,2,1],
   #[[0,2],[1,2]],
   #[[0,2],[1,2]],
   #[[],[1],[2],[0]],
   #[[0],[],[],[0]]⟩,
  ⟨#[9,5,3],
   #[17,9,3],
   #[9,3],
   #[17,9,5,3],
   #[[0],[2]],
   #[[1],[2]],
   #[[],[0],[1],[2]],
   #[[0],[],[],[]]⟩,
  ⟨#[12,2],
   #[13,3],
   #[14],
   #[12,2,1],
   #[[0,1]],
   #[[0,1]],
   #[[0],[1],[0]],
   #[[],[],[0]]⟩,
]

theorem checked : ∀ j : Fin rows.size, rows[j].valid := by decide +kernel

theorem holds (j : Fin rows.size) {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    [Fintype G] {n : ℕ} (P : StdSimplex ℝ (Fin n → G)) (t : ℝ) :
    (entropyOf P rows[j].u - rows[j].u.size*t) + (entropyOf P rows[j].i - rows[j].i.size*t) ≤
      (entropyOf P rows[j].w - rows[j].w.size*t) + (entropyOf P rows[j].z - rows[j].z.size*t) :=
  rows[j].sound (checked j) P t

end MartonPFR.BinaryRows.Rows000
