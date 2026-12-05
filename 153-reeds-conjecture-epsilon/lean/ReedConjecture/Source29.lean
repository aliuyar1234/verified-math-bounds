import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key1856 : Flags.Key := .hereditary (.pattern 4 31 31231) 12
theorem row1856_agrees : matchesRow row1856 key1856 = true := by decide +kernel
def key1857 : Flags.Key := .hereditary (.pattern 4 30 32767) 16
theorem row1857_agrees : matchesRow row1857 key1857 = true := by decide +kernel
def key1858 : Flags.Key := .square 2 0 1000 [0,-299,121,299,0,0,-116,-121,116,0,0,443,431,-443,0,0,-21,-431,21,0]
theorem row1858_agrees : matchesRow row1858 key1858 = true := by decide +kernel
def key1859 : Flags.Key := .square 2 1 1000 [447,54,5,54,-354,78,-183,5,-183,183,280,-277,38,-277,-231,-482,79,38,79,174]
theorem row1859_agrees : matchesRow row1859 key1859 = true := by decide +kernel
def key1860 : Flags.Key := .hereditary (.pattern 4 31 12287) 12
theorem row1860_agrees : matchesRow row1860 key1860 = true := by decide +kernel
def key1861 : Flags.Key := .square 2 0 1000 [-86,6,371,6,152,80,-182,371,-182,-139,209,-138,43,-138,-3,570,-309,43,-309,-18]
theorem row1861_agrees : matchesRow row1861 key1861 = true := by decide +kernel
def key1862 : Flags.Key := .hereditary (.pattern 4 63 27647) 10
theorem row1862_agrees : matchesRow row1862 key1862 = true := by decide +kernel
def key1863 : Flags.Key := .hereditary (.pattern 4 63 28431) 8
theorem row1863_agrees : matchesRow row1863 key1863 = true := by decide +kernel
def key1864 : Flags.Key := .hereditary (.pattern 4 13 26623) 14
theorem row1864_agrees : matchesRow row1864 key1864 = true := by decide +kernel
def key1865 : Flags.Key := .hereditary (.pattern 4 30 26511) 10
theorem row1865_agrees : matchesRow row1865 key1865 = true := by decide +kernel
def key1866 : Flags.Key := .square 2 0 1000 [221,-70,-359,-70,-69,-6,-74,-359,-74,236,-532,170,-60,170,-393,106,219,-60,219,-42]
theorem row1866_agrees : matchesRow row1866 key1866 = true := by decide +kernel
def key1867 : Flags.Key := .hereditary (.pattern 4 31 15605) 10
theorem row1867_agrees : matchesRow row1867 key1867 = true := by decide +kernel
def key1868 : Flags.Key := .hereditary (.pattern 4 15 12271) 12
theorem row1868_agrees : matchesRow row1868 key1868 = true := by decide +kernel
def key1869 : Flags.Key := .hereditary (.pattern 4 3 65535) 16
theorem row1869_agrees : matchesRow row1869 key1869 = true := by decide +kernel
def key1870 : Flags.Key := .hereditary (.pattern 4 11 48747) 8
theorem row1870_agrees : matchesRow row1870 key1870 = true := by decide +kernel
def key1871 : Flags.Key := .hereditary (.pattern 4 31 15613) 10
theorem row1871_agrees : matchesRow row1871 key1871 = true := by decide +kernel
def key1872 : Flags.Key := .hereditary (.pattern 4 15 28603) 12
theorem row1872_agrees : matchesRow row1872 key1872 = true := by decide +kernel
def key1873 : Flags.Key := .hereditary (.pattern 4 13 64855) 12
theorem row1873_agrees : matchesRow row1873 key1873 = true := by decide +kernel
def key1874 : Flags.Key := .hereditary (.pattern 4 15 57263) 14
theorem row1874_agrees : matchesRow row1874 key1874 = true := by decide +kernel
def key1875 : Flags.Key := .hereditary (.pattern 4 13 58295) 10
theorem row1875_agrees : matchesRow row1875 key1875 = true := by decide +kernel
def key1876 : Flags.Key := .square 2 1 1000 [-317,-150,87,-150,330,202,-34,87,-34,240,-234,323,-122,323,165,440,95,-122,95,-311]
theorem row1876_agrees : matchesRow row1876 key1876 = true := by decide +kernel
def key1877 : Flags.Key := .hereditary (.pattern 4 15 16023) 10
theorem row1877_agrees : matchesRow row1877 key1877 = true := by decide +kernel
def key1878 : Flags.Key := .hereditary (.pattern 4 7 2995) 8
theorem row1878_agrees : matchesRow row1878 key1878 = true := by decide +kernel
def key1879 : Flags.Key := .hereditary (.pattern 4 13 30463) 14
theorem row1879_agrees : matchesRow row1879 key1879 = true := by decide +kernel
def key1880 : Flags.Key := .hereditary (.pattern 4 63 27135) 10
theorem row1880_agrees : matchesRow row1880 key1880 = true := by decide +kernel
def key1881 : Flags.Key := .square 2 1 1000 [-329,-70,-77,-70,340,-35,98,-77,98,-1,366,-50,174,-50,-383,596,2,174,2,-178]
theorem row1881_agrees : matchesRow row1881 key1881 = true := by decide +kernel
def key1882 : Flags.Key := .hereditary (.pattern 4 30 8177) 10
theorem row1882_agrees : matchesRow row1882 key1882 = true := by decide +kernel
def key1883 : Flags.Key := .hereditary (.pattern 4 31 63295) 12
theorem row1883_agrees : matchesRow row1883 key1883 = true := by decide +kernel
def key1884 : Flags.Key := .hereditary (.pattern 4 3 60375) 12
theorem row1884_agrees : matchesRow row1884 key1884 = true := by decide +kernel
def key1885 : Flags.Key := .hereditary (.pattern 4 3 64383) 14
theorem row1885_agrees : matchesRow row1885 key1885 = true := by decide +kernel
def key1886 : Flags.Key := .square 2 1 1000 [-229,-96,-103,-96,202,2,336,-103,336,-109,107,96,92,96,-417,561,-213,92,-213,52]
theorem row1886_agrees : matchesRow row1886 key1886 = true := by decide +kernel
def key1887 : Flags.Key := .hereditary (.pattern 4 30 8183) 12
theorem row1887_agrees : matchesRow row1887 key1887 = true := by decide +kernel
def key1888 : Flags.Key := .hereditary (.pattern 4 12 43503) 10
theorem row1888_agrees : matchesRow row1888 key1888 = true := by decide +kernel
def key1889 : Flags.Key := .hereditary (.pattern 4 13 29663) 12
theorem row1889_agrees : matchesRow row1889 key1889 = true := by decide +kernel
def key1890 : Flags.Key := .hereditary (.pattern 4 3 49023) 14
theorem row1890_agrees : matchesRow row1890 key1890 = true := by decide +kernel
def key1891 : Flags.Key := .hereditary (.pattern 4 15 51069) 10
theorem row1891_agrees : matchesRow row1891 key1891 = true := by decide +kernel
def key1892 : Flags.Key := .hereditary (.pattern 4 31 46421) 10
theorem row1892_agrees : matchesRow row1892 key1892 = true := by decide +kernel
def key1893 : Flags.Key := .hereditary (.pattern 4 11 43887) 10
theorem row1893_agrees : matchesRow row1893 key1893 = true := by decide +kernel
def key1894 : Flags.Key := .hereditary (.pattern 4 3 45015) 12
theorem row1894_agrees : matchesRow row1894 key1894 = true := by decide +kernel
def key1895 : Flags.Key := .offer .first
theorem row1895_agrees : matchesRow row1895 key1895 = true := by decide +kernel
def key1896 : Flags.Key := .offer .second
theorem row1896_agrees : matchesRow row1896 key1896 = true := by decide +kernel
def key1897 : Flags.Key := .square 4 1 100 [0,-40,40,0,0,0,0,0,0,0,0,0,0,58,-58,0]
theorem row1897_agrees : matchesRow row1897 key1897 = true := by decide +kernel
def key1898 : Flags.Key := .square 4 3 100 [-70,46,36,0,36,0,0,0,0,15,0,9,0,9,0,0]
theorem row1898_agrees : matchesRow row1898 key1898 = true := by decide +kernel
def key1899 : Flags.Key := .square 4 3 100 [-59,-1,8,22,8,22,-42,60,0,0,0,0,0,0,0,0]
theorem row1899_agrees : matchesRow row1899 key1899 = true := by decide +kernel
def key1900 : Flags.Key := .square 4 3 100 [-52,0,0,60,0,60,0,6,0,0,0,0,0,0,0,0]
theorem row1900_agrees : matchesRow row1900 key1900 = true := by decide +kernel
def key1901 : Flags.Key := .square 4 12 100 [-83,0,0,0,0,0,40,0,0,40,0,0,0,0,0,5]
theorem row1901_agrees : matchesRow row1901 key1901 = true := by decide +kernel
def key1902 : Flags.Key := .square 4 15 100 [-71,0,0,0,0,0,0,71,0,0,0,0,0,0,0,0]
theorem row1902_agrees : matchesRow row1902 key1902 = true := by decide +kernel
def key1903 : Flags.Key := .square 4 30 100 [71,0,0,2,0,0,0,0,0,0,0,0,2,0,0,-70]
theorem row1903_agrees : matchesRow row1903 key1903 = true := by decide +kernel
def key1904 : Flags.Key := .sparse 3 0 28
theorem row1904_agrees : matchesRow row1904 key1904 = true := by decide +kernel
def key1905 : Flags.Key := .sparse 3 3 28
theorem row1905_agrees : matchesRow row1905 key1905 = true := by decide +kernel
def key1906 : Flags.Key := .sparse 3 7 28
theorem row1906_agrees : matchesRow row1906 key1906 = true := by decide +kernel
def key1907 : Flags.Key := .sparse 4 1 28
theorem row1907_agrees : matchesRow row1907 key1907 = true := by decide +kernel
def key1908 : Flags.Key := .sparse 4 3 28
theorem row1908_agrees : matchesRow row1908 key1908 = true := by decide +kernel
def key1909 : Flags.Key := .sparse 4 11 28
theorem row1909_agrees : matchesRow row1909 key1909 = true := by decide +kernel
def key1910 : Flags.Key := .sparse 4 13 28
theorem row1910_agrees : matchesRow row1910 key1910 = true := by decide +kernel
def key1911 : Flags.Key := .sparse 4 15 28
theorem row1911_agrees : matchesRow row1911 key1911 = true := by decide +kernel
def key1912 : Flags.Key := .sparse 4 30 28
theorem row1912_agrees : matchesRow row1912 key1912 = true := by decide +kernel
def key1913 : Flags.Key := .sparse 4 31 28
theorem row1913_agrees : matchesRow row1913 key1913 = true := by decide +kernel
def key1914 : Flags.Key := .square 2 1 1000 [0,0,-238,0,0,0,0,238,0,0,0,0,0,0,0,0,666,0,-666,0]
theorem row1914_agrees : matchesRow row1914 key1914 = true := by decide +kernel
def key1915 : Flags.Key := .square 0 0 100 [38,-78,-43,26]
theorem row1915_agrees : matchesRow row1915 key1915 = true := by decide +kernel
def key1916 : Flags.Key := .square 4 3 100 [14,-81,0,-36,0,-36,0,24,0,0,0,0,0,0,0,-7]
theorem row1916_agrees : matchesRow row1916 key1916 = true := by decide +kernel
def key1917 : Flags.Key := .square 4 13 100 [63,16,16,-74,0,0,0,0,0,0,0,0,0,0,0,0]
theorem row1917_agrees : matchesRow row1917 key1917 = true := by decide +kernel
def key1918 : Flags.Key := .square 4 15 100 [-58,0,0,0,0,0,0,3,11,75,9,0,9,0,0,25]
theorem row1918_agrees : matchesRow row1918 key1918 = true := by decide +kernel
def key1919 : Flags.Key := .square 4 30 100 [0,0,0,10,0,0,0,50,0,0,0,50,-10,-50,-50,0]
theorem row1919_agrees : matchesRow row1919 key1919 = true := by decide +kernel
end Reed.Bitmap
