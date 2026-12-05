import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key1920 : Flags.Key := .sparse 2 0 50
theorem row1920_agrees : matchesRow row1920 key1920 = true := by decide +kernel
def key1921 : Flags.Key := .sparse 2 1 50
theorem row1921_agrees : matchesRow row1921 key1921 = true := by decide +kernel
def key1922 : Flags.Key := .sparse 3 7 50
theorem row1922_agrees : matchesRow row1922 key1922 = true := by decide +kernel
def key1923 : Flags.Key := .sparse 4 3 50
theorem row1923_agrees : matchesRow row1923 key1923 = true := by decide +kernel
def key1924 : Flags.Key := .sparse 4 7 50
theorem row1924_agrees : matchesRow row1924 key1924 = true := by decide +kernel
def key1925 : Flags.Key := .sparse 4 11 50
theorem row1925_agrees : matchesRow row1925 key1925 = true := by decide +kernel
def key1926 : Flags.Key := .sparse 4 15 50
theorem row1926_agrees : matchesRow row1926 key1926 = true := by decide +kernel
def key1927 : Flags.Key := .sparse 4 31 50
theorem row1927_agrees : matchesRow row1927 key1927 = true := by decide +kernel
end Reed.Bitmap
