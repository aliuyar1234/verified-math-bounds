import MartonPFR.KLSemantics.Klstep28.Data

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry197 : CheckedKLRow := ⟨197, 1, (.bridge ⟨#[138752,130560,271,255], #[138752,130560,271,255], #[139023,130560,255], 15, 138767, #[[0],[1],[2],[3]], #[[0,2],[1],[3]], [0]⟩ d1876 d1883 d1880 d1884)⟩
theorem checked197 : entry197.valid table rows columns.size = true := by decide +kernel

def entry198 : CheckedKLRow := ⟨198, 1, (.bridge ⟨#[144,76,48,2,1], #[144,76,48,2,1], #[144,77,48,3], 29, 29, #[[0],[1],[2],[3],[4]], #[[0],[1,4],[2],[3,4]], []⟩ d1895 d1380 d1896 d1892)⟩
theorem checked198 : entry198.valid table rows columns.size = true := by decide +kernel

def entry199 : CheckedKLRow := ⟨199, 1, (.bridge ⟨#[1536,385,17,9,5,3], #[1536,385,17,9,5,3], #[1536,17,9,5,3], 97, 97, #[[0],[1],[2],[3],[4],[5]], #[[0],[2],[3],[4],[5]], []⟩ d881 d1902 d1899 d878)⟩
theorem checked199 : entry199.valid table rows columns.size = true := by decide +kernel

def entry200 : CheckedKLRow := ⟨200, 1, (.bridge ⟨#[16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[16385,8193,4097,2049,1025,513,384,65,33,17,9,5,3], 32769, 32769, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13]], #[[0],[1],[2],[3],[4],[5],[6,7],[8],[9],[10],[11],[12],[13]], []⟩ d1903 d1909 d1906 d1911)⟩
theorem checked200 : entry200.valid table rows columns.size = true := by decide +kernel

def entry201 : CheckedKLRow := ⟨201, 1, (.bridge ⟨#[192,53,12,3], #[192,53,12,3], #[192,53,3], 833, 833, #[[0],[1],[2],[3]], #[[0],[1],[3]], []⟩ d1616 d1912 d1916 d1920)⟩
theorem checked201 : entry201.valid table rows columns.size = true := by decide +kernel

def entry202 : CheckedKLRow := ⟨202, 1, (.bridge ⟨#[2051,1027,515,387,96,19,11,7], #[2051,1027,515,387,96,19,11,7], #[1027,515,387,19,11,7], 35, 35, #[[0],[1],[2],[3],[4],[5],[6],[7]], #[[1],[2],[3],[5],[6],[7]], []⟩ d1921 d1922 d1925 d1930)⟩
theorem checked202 : entry202.valid table rows columns.size = true := by decide +kernel

def entry203 : CheckedKLRow := ⟨203, 1, (.bridge ⟨#[2051,1027,515,387,96,19,11,7], #[2051,1027,515,387,96,19,11,7], #[2051,1027,515,19,11,7], 35, 35, #[[0],[1],[2],[3],[4],[5],[6],[7]], #[[0],[1],[2],[5],[6],[7]], []⟩ d1921 d1931 d1934 d1930)⟩
theorem checked203 : entry203.valid table rows columns.size = true := by decide +kernel

def entry204 : CheckedKLRow := ⟨204, 1, (.bridge ⟨#[2051,1027,515,387,96,19,11,7], #[2051,1027,515,387,96,19,11,7], #[2051,1027,515,387,19,11,7], 35, 35, #[[0],[1],[2],[3],[4],[5],[6],[7]], #[[0],[1],[2],[3],[5],[6],[7]], []⟩ d1921 d1935 d1937 d1930)⟩
theorem checked204 : entry204.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic
