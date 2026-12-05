import AcyclicIndex.KLS

namespace AcyclicIndex.KLS.Petals

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def graph : Graph := ⟨36, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (0, 11), (1, 12), (12, 13), (13, 14), (14, 15), (0, 15), (3, 16), (16, 17), (17, 18), (18, 19), (2, 19), (5, 20), (20, 21), (21, 22), (22, 23), (4, 23), (7, 24), (24, 25), (25, 26), (26, 27), (6, 27), (9, 28), (28, 29), (29, 30), (30, 31), (8, 31), (11, 32), (32, 33), (33, 34), (34, 35), (10, 35)]⟩
def initial : State := [1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 3, 4, 3, 4, 3, 3, 4, 3, 4, 3, 3, 4, 3, 4, 3, 3, 4, 3, 4, 3, 3, 4, 3, 4, 3, 3, 4, 3, 4, 3]
private def enumerated : List Cycle := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 36, 35, 34, 33, 32, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 36, 35, 34, 33, 32, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 2, 3, 4, 5, 31, 30, 29, 28, 27, 7, 8, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 31, 30, 29, 28, 27, 7, 8, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 2, 3, 4, 5, 31, 30, 29, 28, 27, 7, 36, 35, 34, 33, 32, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 31, 30, 29, 28, 27, 7, 36, 35, 34, 33, 32, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 2, 3, 26, 25, 24, 23, 22, 5, 6, 7, 8, 9, 10, 11],
  [0, 1, 2, 3, 26, 25, 24, 23, 22, 5, 6, 7, 8, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 2, 3, 26, 25, 24, 23, 22, 5, 6, 7, 36, 35, 34, 33, 32, 9, 10, 11],
  [0, 1, 2, 3, 26, 25, 24, 23, 22, 5, 6, 7, 36, 35, 34, 33, 32, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 2, 3, 26, 25, 24, 23, 22, 5, 31, 30, 29, 28, 27, 7, 8, 9, 10, 11],
  [0, 1, 2, 3, 26, 25, 24, 23, 22, 5, 31, 30, 29, 28, 27, 7, 8, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 2, 3, 26, 25, 24, 23, 22, 5, 31, 30, 29, 28, 27, 7, 36, 35, 34, 33, 32, 9, 10, 11],
  [0, 1, 2, 3, 26, 25, 24, 23, 22, 5, 31, 30, 29, 28, 27, 7, 36, 35, 34, 33, 32, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 4, 5, 6, 7, 8, 9, 10, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 4, 5, 6, 7, 8, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 4, 5, 6, 7, 36, 35, 34, 33, 32, 9, 10, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 4, 5, 6, 7, 36, 35, 34, 33, 32, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 4, 5, 31, 30, 29, 28, 27, 7, 8, 9, 10, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 4, 5, 31, 30, 29, 28, 27, 7, 8, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 4, 5, 31, 30, 29, 28, 27, 7, 36, 35, 34, 33, 32, 9, 10, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 4, 5, 31, 30, 29, 28, 27, 7, 36, 35, 34, 33, 32, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 26, 25, 24, 23, 22, 5, 6, 7, 8, 9, 10, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 26, 25, 24, 23, 22, 5, 6, 7, 8, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 26, 25, 24, 23, 22, 5, 6, 7, 36, 35, 34, 33, 32, 9, 10, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 26, 25, 24, 23, 22, 5, 6, 7, 36, 35, 34, 33, 32, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 26, 25, 24, 23, 22, 5, 31, 30, 29, 28, 27, 7, 8, 9, 10, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 26, 25, 24, 23, 22, 5, 31, 30, 29, 28, 27, 7, 8, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 26, 25, 24, 23, 22, 5, 31, 30, 29, 28, 27, 7, 36, 35, 34, 33, 32, 9, 10, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 26, 25, 24, 23, 22, 5, 31, 30, 29, 28, 27, 7, 36, 35, 34, 33, 32, 9, 41, 40, 39, 38, 37, 11],
  [0, 12, 13, 14, 15, 16],
  [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 8, 7, 6, 5, 4, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 8, 7, 6, 5, 22, 23, 24, 25, 26, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 8, 7, 6, 5, 22, 23, 24, 25, 26, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 8, 7, 27, 28, 29, 30, 31, 5, 4, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 8, 7, 27, 28, 29, 30, 31, 5, 4, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 8, 7, 27, 28, 29, 30, 31, 5, 22, 23, 24, 25, 26, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 8, 7, 27, 28, 29, 30, 31, 5, 22, 23, 24, 25, 26, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 32, 33, 34, 35, 36, 7, 6, 5, 4, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 32, 33, 34, 35, 36, 7, 6, 5, 4, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 32, 33, 34, 35, 36, 7, 6, 5, 22, 23, 24, 25, 26, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 32, 33, 34, 35, 36, 7, 6, 5, 22, 23, 24, 25, 26, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 32, 33, 34, 35, 36, 7, 27, 28, 29, 30, 31, 5, 4, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 32, 33, 34, 35, 36, 7, 27, 28, 29, 30, 31, 5, 4, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 32, 33, 34, 35, 36, 7, 27, 28, 29, 30, 31, 5, 22, 23, 24, 25, 26, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 32, 33, 34, 35, 36, 7, 27, 28, 29, 30, 31, 5, 22, 23, 24, 25, 26, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 8, 7, 6, 5, 4, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 8, 7, 6, 5, 4, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 8, 7, 6, 5, 22, 23, 24, 25, 26, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 8, 7, 6, 5, 22, 23, 24, 25, 26, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 8, 7, 27, 28, 29, 30, 31, 5, 4, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 8, 7, 27, 28, 29, 30, 31, 5, 4, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 8, 7, 27, 28, 29, 30, 31, 5, 22, 23, 24, 25, 26, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 8, 7, 27, 28, 29, 30, 31, 5, 22, 23, 24, 25, 26, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 32, 33, 34, 35, 36, 7, 6, 5, 4, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 32, 33, 34, 35, 36, 7, 6, 5, 4, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 32, 33, 34, 35, 36, 7, 6, 5, 22, 23, 24, 25, 26, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 32, 33, 34, 35, 36, 7, 6, 5, 22, 23, 24, 25, 26, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 32, 33, 34, 35, 36, 7, 27, 28, 29, 30, 31, 5, 4, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 32, 33, 34, 35, 36, 7, 27, 28, 29, 30, 31, 5, 4, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 32, 33, 34, 35, 36, 7, 27, 28, 29, 30, 31, 5, 22, 23, 24, 25, 26, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 32, 33, 34, 35, 36, 7, 27, 28, 29, 30, 31, 5, 22, 23, 24, 25, 26, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [2, 17, 18, 19, 20, 21],
  [4, 22, 23, 24, 25, 26],
  [6, 27, 28, 29, 30, 31],
  [8, 32, 33, 34, 35, 36],
  [10, 37, 38, 39, 40, 41]]
def orientations : List Cycle := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
  [0, 12, 13, 14, 15, 16],
  [2, 17, 18, 19, 20, 21],
  [4, 22, 23, 24, 25, 26],
  [6, 27, 28, 29, 30, 31],
  [8, 32, 33, 34, 35, 36],
  [10, 37, 38, 39, 40, 41],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 36, 35, 34, 33, 32, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 36, 35, 34, 33, 32, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 2, 3, 4, 5, 31, 30, 29, 28, 27, 7, 8, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 31, 30, 29, 28, 27, 7, 8, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 2, 3, 4, 5, 31, 30, 29, 28, 27, 7, 36, 35, 34, 33, 32, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 31, 30, 29, 28, 27, 7, 36, 35, 34, 33, 32, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 2, 3, 26, 25, 24, 23, 22, 5, 6, 7, 8, 9, 10, 11],
  [0, 1, 2, 3, 26, 25, 24, 23, 22, 5, 6, 7, 8, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 2, 3, 26, 25, 24, 23, 22, 5, 6, 7, 36, 35, 34, 33, 32, 9, 10, 11],
  [0, 1, 2, 3, 26, 25, 24, 23, 22, 5, 6, 7, 36, 35, 34, 33, 32, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 2, 3, 26, 25, 24, 23, 22, 5, 31, 30, 29, 28, 27, 7, 8, 9, 10, 11],
  [0, 1, 2, 3, 26, 25, 24, 23, 22, 5, 31, 30, 29, 28, 27, 7, 8, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 2, 3, 26, 25, 24, 23, 22, 5, 31, 30, 29, 28, 27, 7, 36, 35, 34, 33, 32, 9, 10, 11],
  [0, 1, 2, 3, 26, 25, 24, 23, 22, 5, 31, 30, 29, 28, 27, 7, 36, 35, 34, 33, 32, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 4, 5, 6, 7, 8, 9, 10, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 4, 5, 6, 7, 8, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 4, 5, 6, 7, 36, 35, 34, 33, 32, 9, 10, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 4, 5, 6, 7, 36, 35, 34, 33, 32, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 4, 5, 31, 30, 29, 28, 27, 7, 8, 9, 10, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 4, 5, 31, 30, 29, 28, 27, 7, 8, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 4, 5, 31, 30, 29, 28, 27, 7, 36, 35, 34, 33, 32, 9, 10, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 4, 5, 31, 30, 29, 28, 27, 7, 36, 35, 34, 33, 32, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 26, 25, 24, 23, 22, 5, 6, 7, 8, 9, 10, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 26, 25, 24, 23, 22, 5, 6, 7, 8, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 26, 25, 24, 23, 22, 5, 6, 7, 36, 35, 34, 33, 32, 9, 10, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 26, 25, 24, 23, 22, 5, 6, 7, 36, 35, 34, 33, 32, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 26, 25, 24, 23, 22, 5, 31, 30, 29, 28, 27, 7, 8, 9, 10, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 26, 25, 24, 23, 22, 5, 31, 30, 29, 28, 27, 7, 8, 9, 41, 40, 39, 38, 37, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 26, 25, 24, 23, 22, 5, 31, 30, 29, 28, 27, 7, 36, 35, 34, 33, 32, 9, 10, 11],
  [0, 1, 21, 20, 19, 18, 17, 3, 26, 25, 24, 23, 22, 5, 31, 30, 29, 28, 27, 7, 36, 35, 34, 33, 32, 9, 41, 40, 39, 38, 37, 11],
  [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 8, 7, 6, 5, 4, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 8, 7, 6, 5, 22, 23, 24, 25, 26, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 8, 7, 6, 5, 22, 23, 24, 25, 26, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 8, 7, 27, 28, 29, 30, 31, 5, 4, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 8, 7, 27, 28, 29, 30, 31, 5, 4, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 8, 7, 27, 28, 29, 30, 31, 5, 22, 23, 24, 25, 26, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 8, 7, 27, 28, 29, 30, 31, 5, 22, 23, 24, 25, 26, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 32, 33, 34, 35, 36, 7, 6, 5, 4, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 32, 33, 34, 35, 36, 7, 6, 5, 4, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 32, 33, 34, 35, 36, 7, 6, 5, 22, 23, 24, 25, 26, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 32, 33, 34, 35, 36, 7, 6, 5, 22, 23, 24, 25, 26, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 32, 33, 34, 35, 36, 7, 27, 28, 29, 30, 31, 5, 4, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 32, 33, 34, 35, 36, 7, 27, 28, 29, 30, 31, 5, 4, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 32, 33, 34, 35, 36, 7, 27, 28, 29, 30, 31, 5, 22, 23, 24, 25, 26, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 10, 9, 32, 33, 34, 35, 36, 7, 27, 28, 29, 30, 31, 5, 22, 23, 24, 25, 26, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 8, 7, 6, 5, 4, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 8, 7, 6, 5, 4, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 8, 7, 6, 5, 22, 23, 24, 25, 26, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 8, 7, 6, 5, 22, 23, 24, 25, 26, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 8, 7, 27, 28, 29, 30, 31, 5, 4, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 8, 7, 27, 28, 29, 30, 31, 5, 4, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 8, 7, 27, 28, 29, 30, 31, 5, 22, 23, 24, 25, 26, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 8, 7, 27, 28, 29, 30, 31, 5, 22, 23, 24, 25, 26, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 32, 33, 34, 35, 36, 7, 6, 5, 4, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 32, 33, 34, 35, 36, 7, 6, 5, 4, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 32, 33, 34, 35, 36, 7, 6, 5, 22, 23, 24, 25, 26, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 32, 33, 34, 35, 36, 7, 6, 5, 22, 23, 24, 25, 26, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 32, 33, 34, 35, 36, 7, 27, 28, 29, 30, 31, 5, 4, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 32, 33, 34, 35, 36, 7, 27, 28, 29, 30, 31, 5, 4, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 32, 33, 34, 35, 36, 7, 27, 28, 29, 30, 31, 5, 22, 23, 24, 25, 26, 3, 2, 1, 12, 13, 14, 15, 16],
  [11, 37, 38, 39, 40, 41, 9, 32, 33, 34, 35, 36, 7, 27, 28, 29, 30, 31, 5, 22, 23, 24, 25, 26, 3, 17, 18, 19, 20, 21, 1, 12, 13, 14, 15, 16]]
private def table : List Constraints := [
  ⟨[1, 11, 12, 16],[]⟩,
  ⟨[0, 2, 12, 21],[]⟩,
  ⟨[1, 3, 17, 21],[]⟩,
  ⟨[2, 4, 17, 26],[]⟩,
  ⟨[3, 5, 22, 26],[]⟩,
  ⟨[4, 6, 22, 31],[]⟩,
  ⟨[5, 7, 27, 31],[]⟩,
  ⟨[6, 8, 27, 36],[]⟩,
  ⟨[7, 9, 32, 36],[]⟩,
  ⟨[8, 10, 32, 41],[]⟩,
  ⟨[9, 11, 37, 41],[]⟩,
  ⟨[0, 10, 16, 37],[]⟩,
  ⟨[0, 1, 13],[]⟩,
  ⟨[12, 14],[]⟩,
  ⟨[13, 15],[]⟩,
  ⟨[14, 16],[]⟩,
  ⟨[0, 11, 15],[]⟩,
  ⟨[2, 3, 18],[]⟩,
  ⟨[17, 19],[]⟩,
  ⟨[18, 20],[]⟩,
  ⟨[19, 21],[]⟩,
  ⟨[1, 2, 20],[]⟩,
  ⟨[4, 5, 23],[]⟩,
  ⟨[22, 24],[]⟩,
  ⟨[23, 25],[]⟩,
  ⟨[24, 26],[]⟩,
  ⟨[3, 4, 25],[]⟩,
  ⟨[6, 7, 28],[]⟩,
  ⟨[27, 29],[]⟩,
  ⟨[28, 30],[]⟩,
  ⟨[29, 31],[]⟩,
  ⟨[5, 6, 30],[]⟩,
  ⟨[8, 9, 33],[]⟩,
  ⟨[32, 34],[]⟩,
  ⟨[33, 35],[]⟩,
  ⟨[34, 36],[]⟩,
  ⟨[7, 8, 35],[]⟩,
  ⟨[10, 11, 38],[]⟩,
  ⟨[37, 39],[]⟩,
  ⟨[38, 40],[]⟩,
  ⟨[39, 41],[]⟩,
  ⟨[9, 10, 40],[]⟩]
def machine : Machine := ⟨graph,8,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41],orientations⟩

private theorem cycles_eq : graph.cycles = enumerated := by decide +kernel
theorem wellFormed : machine.wellFormed = true := by
  unfold Machine.wellFormed machine
  simp only [cycles_eq]
  decide +kernel

theorem geometry : graph.valid = true ∧ graph.edges.length = 42 ∧
    graph.maxDegree = 3 := by decide +kernel

private theorem table_eq : graph.table = table := by
  decide +kernel

theorem initialization : paint graph.table 8 initial machine.priority (List.replicate 42 0) = some initial := by
  rw [table_eq]
  decide +kernel

def center (p : Fin 6) : Mark := (2*p.val, List.range 12)
def petal (p : Fin 6) : Mark :=
  let j := 12+5*p.val
  (2*p.val,[2*p.val,j,j+1,j+2,j+3,j+4])
def active (p : Fin 6) := initial.set (2*p.val) 4
def finished (p : Fin 6) := initial.set (2*p.val) 5
def next (p : Fin 6) (i : Fin 5) : Fin 6 := ⟨(p.val+i.val)%6, Nat.mod_lt _ (by decide)⟩

private theorem initial_bad : machine.bad initial = [(center 0).2] := by decide +kernel
private theorem active_bad : ∀ p : Fin 6, machine.bad (active p) = [(petal p).2] := by decide +kernel
private theorem terminal_bad : ∀ p : Fin 6, machine.bad (finished p) = [] := by decide +kernel

private theorem change_center : ∀ p i, machine.recolor initial (center p) (active (next p i)) = some (active (next p i)) := by
  unfold Machine.recolor
  change ∀ p i, paint graph.table _ _ _ _ = _
  rw [table_eq]
  decide +kernel

private theorem change_petal : ∀ p, machine.recolor (active p) (petal p) initial = some initial := by
  unfold Machine.recolor
  change ∀ p, paint graph.table _ _ _ _ = _
  rw [table_eq]
  decide +kernel

private theorem finish_center : ∀ p, machine.recolor initial (center p) (finished p) = some (finished p) := by
  unfold Machine.recolor
  change ∀ p, paint graph.table _ _ _ _ = _
  rw [table_eq]
  decide +kernel

private theorem select_petal : ∀ p i, select machine.priority (scope (center p))
    [(petal (next p i)).2] = some (petal (next p i)) := by decide +kernel
private theorem select_center : ∀ p, select machine.priority (scope (petal p))
    [(center 0).2] = some (center p) := by decide +kernel
private theorem select_none (a : List Nat) : select machine.priority a [] = none := by
  unfold select
  generalize machine.priority = l
  induction l with
  | nil => rfl
  | cons e l ih => simp [List.findSome?]

def trace (p : Fin 6) : List (Fin 5) → Forest
  | [] => .cons (center p) (finished p) .nil .nil
  | i::is =>
    let f := next p i
    .cons (center p) (active f) (.cons (petal f) initial (trace f is) .nil) .nil

def lastPivot (p : Fin 6) : List (Fin 5) → Fin 6
  | [] => p
  | i::is => lastPivot (next p i) is

private theorem runs (p : Fin 6) (w : List (Fin 5)) (allowed : List Nat)
    (entry : select machine.priority allowed [(center 0).2] = some (center p)) :
    Forest.Runs machine allowed initial (trace p w) (finished (lastPivot p w)) := by
  induction w generalizing p allowed with
  | nil =>
    apply Forest.Runs.call (after := finished p) (initial_bad ▸ entry) (finish_center p)
    · exact .stop (by rw [terminal_bad]; apply select_none)
    · exact .stop (by rw [terminal_bad]; apply select_none)
  | cons i w ih =>
    let f := next p i
    apply Forest.Runs.call (after := finished (lastPivot f w)) (initial_bad ▸ entry) (change_center p i)
    · apply Forest.Runs.call (after := finished (lastPivot f w)) (by rw [active_bad]; exact select_petal p i) (change_petal f)
      · exact ih f _ (select_center f)
      · exact .stop (by rw [terminal_bad]; apply select_none)
    · exact .stop (by rw [terminal_bad]; apply select_none)

private theorem verify_center : ∀ p, ([(center 0).2].filter (fun c =>
    c.contains (center p).1 && triple ((center p).1,c) == triple (center p))) = [(center p).2] := by decide +kernel
private theorem verify_petal : ∀ p, ([(petal p).2].filter (fun c =>
    c.contains (petal p).1 && triple ((petal p).1,c) == triple (petal p))) = [(petal p).2] := by decide +kernel

private theorem validateCenter (p : Fin 6) (t : State) :
    Forest.validateStep machine initial (triple (center p)) t = machine.recolor initial (center p) t := by
  unfold Forest.validateStep
  rw [initial_bad]
  change (match ([(center 0).2].filter (fun c => c.contains (center p).1 && triple ((center p).1,c) == triple (center p))) with
    | [c] => machine.recolor initial ((center p).1,c) t | _ => none) = _
  rw [verify_center]

private theorem validatePetal (p : Fin 6) :
    Forest.validateStep machine (active p) (triple (petal p)) initial = some initial := by
  unfold Forest.validateStep
  rw [active_bad]
  change (match ([(petal p).2].filter (fun c => c.contains (petal p).1 && triple ((petal p).1,c) == triple (petal p))) with
    | [c] => machine.recolor (active p) ((petal p).1,c) initial | _ => none) = _
  rw [verify_petal]
  exact change_petal p

private theorem replay (p : Fin 6) (w : List (Fin 5)) :
    Forest.validate machine initial (trace p w).record = some (finished (lastPivot p w)) := by
  induction w generalizing p with
  | nil => simp [trace, Forest.record, Forest.validate, validateCenter, finish_center, lastPivot]
  | cons i w ih =>
    simp [trace, Forest.record, Forest.validate, validateCenter, change_center, validatePetal, ih, lastPivot]

private theorem calls (p : Fin 6) (w : List (Fin 5)) : (trace p w).inputs.length = 2*w.length+1 := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih => simp [trace, Forest.inputs, ih]; omega

private theorem same_shape (p q : Fin 6) (w v : List (Fin 5)) (h : w.length = v.length) :
    (trace p w).shapes = (trace q v).shapes := by
  induction w generalizing p q v with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp h.symm
    subst v
    rfl
  | cons i w ih =>
    cases v with
    | nil => simp at h
    | cons j v =>
      have he := ih (next p i) (next q j) v (by simpa using h)
      simp only [trace, Forest.shapes, he]
      rfl

private def findChoice (p : Fin 6) (e : Nat) :=
  (List.finRange 5).find? fun i => 2*(next p i).val == e
private theorem find_next : ∀ p i, findChoice p (2*(next p i).val) = some i := by decide +kernel

private def decode (p : Fin 6) : List (Nat × Nat × Nat) → List (Fin 5)
  | _::(e,_,_)::rest =>
    match findChoice p e with
    | some i => i::decode (next p i) rest
    | none => []
  | _ => []

private theorem decode_trace (p : Fin 6) (w : List (Fin 5)) : decode p (trace p w).inputs = w := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih =>
    change decode p (triple (center p) :: ((triple (petal (next p i)) :: ((trace (next p i) w).inputs ++ [])) ++ [])) = _
    simp only [List.append_nil, decode, triple, petal, find_next, ih]

theorem five_choices (r : Nat) :
    ∃ f : (Fin r → Fin 5) → Forest, Function.Injective f ∧
      Function.Injective (fun w => (f w).inputs) ∧
      (∀ w v, (f w).shapes = (f v).shapes) ∧
      ∀ w, (f w).inputs.length = 2*r+1 ∧ ∃ final,
        Forest.Runs machine machine.priority initial (f w) final ∧
        Forest.validate machine initial (f w).record = some final := by
  let f := fun w : Fin r → Fin 5 => trace 0 (List.ofFn w)
  have hi : Function.Injective (fun w => (f w).inputs) := by
    intro w v eq
    have hh := congrArg (decode 0) eq
    simpa [f, decode_trace] using hh
  refine ⟨f, fun h => ?_, hi, ?_, ?_⟩
  · intro j eq
    exact hi (congrArg Forest.inputs eq)
  · intro w v
    exact same_shape _ _ _ _ (by simp)
  · intro w
    refine ⟨by simp [f,calls], _, runs _ _ _ (by decide), replay ..⟩

end AcyclicIndex.KLS.Petals
