import MartonPFR.KLSemantics.Klstep9.Data

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry121 : CheckedKLRow := ⟨121, 1, (.bridge ⟨#[1921,66,34,18,10,6], #[1921,66,34,18,10,6], #[66,34,18,10,6], 3, 3, #[[0],[1],[2],[3],[4],[5]], #[[1],[2],[3],[4],[5]], []⟩ d556 d1286 d1288 d561)⟩
theorem checked121 : entry121.valid table rows columns.size = true := by decide +kernel

def entry122 : CheckedKLRow := ⟨122, 1, (.bridge ⟨#[2041,6], #[2041,6], #[6], 3, 3, #[[0],[1]], #[[1]], []⟩ d12 d1289 d1291 d17)⟩
theorem checked122 : entry122.valid table rows columns.size = true := by decide +kernel

def entry123 : CheckedKLRow := ⟨123, 1, (.bridge ⟨#[2050,1026,514,258,130,66,34,18,10,6], #[2050,1026,514,258,130,66,34,18,10,6], #[2050,1026,514,258,130,66,34,18,10,6], 3, 3, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]], []⟩ d1292 d1293 d1296 d1296)⟩
theorem checked123 : entry123.valid table rows columns.size = true := by decide +kernel

def entry124 : CheckedKLRow := ⟨124, 1, (.bridge ⟨#[135,120], #[255], #[135], 15, 15, #[[0,1]], #[[0]], []⟩ d1297 d1298 d1301 d1305)⟩
theorem checked124 : entry124.valid table rows columns.size = true := by decide +kernel

def entry125 : CheckedKLRow := ⟨125, 1, (.bridge ⟨#[3], #[3], #[], 1, 1, #[[0]], #[], []⟩ d1306 d1307 d1310 d1314)⟩
theorem checked125 : entry125.valid table rows columns.size = true := by decide +kernel

def entry126 : CheckedKLRow := ⟨126, 1, (.bridge ⟨#[31], #[31], #[], 1, 1, #[[0]], #[], []⟩ d1315 d1316 d1319 d1323)⟩
theorem checked126 : entry126.valid table rows columns.size = true := by decide +kernel

def entry127 : CheckedKLRow := ⟨127, 1, (.bridge ⟨#[322,129,34,18,10,6], #[322,129,34,18,10,6], #[322,34,18,10,6], 3, 3, #[[0],[1],[2],[3],[4],[5]], #[[0],[2],[3],[4],[5]], []⟩ d1324 d1325 d1328 d1332)⟩
theorem checked127 : entry127.valid table rows columns.size = true := by decide +kernel

def entry128 : CheckedKLRow := ⟨128, 1, (.bridge ⟨#[3221225472,536870913,268435457,134217729,67108865,33554433,16777217,8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[3221225472,536870913,268435457,134217729,67108865,33554433,16777217,8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[536870913,268435457,134217729,67108865,33554433,16777217,8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 1073741825, 1073741825, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22],[23],[24],[25],[26],[27],[28],[29]], #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22],[23],[24],[25],[26],[27],[28],[29]], []⟩ d1333 d1334 d1337 d1341)⟩
theorem checked128 : entry128.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic
