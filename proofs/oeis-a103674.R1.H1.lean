import OMAReductions.R_oeis_a103674_R1
import Mathlib

/-! # A103674, step R1.H1: the binary of 720 lies in the binary of n! for 802 < n ≤ 1500

Reversing both lists, the step asks that the binary digits of 720, least significant first,
form an infix of those of n!. A window `n! / 2 ^ i % 1024 = 720` gives that infix (`infix_of`).
A script found, for each n, the lowest such offset i; the checker `chk` tests them along a
running product proved equal to `Nat.factorial` (`facc_eq`). The range is cut into pieces,
each a definition closed by `decide +kernel`, glued by `R_glue`. -/

namespace A103674H1

theorem digits_suffix (j x : ℕ) : ∃ L, Nat.digits 2 x = L ++ Nat.digits 2 (x / 2 ^ j) := by
  induction j with
  | zero => exact ⟨[], by simp⟩
  | succ j ih =>
    obtain ⟨L, hL⟩ := ih
    rcases Nat.eq_zero_or_pos (x / 2 ^ j) with h | h
    · refine ⟨L, ?_⟩
      rw [hL, pow_succ, ← Nat.div_div_eq_div_mul, h]
    · refine ⟨L ++ [x / 2 ^ j % 2], ?_⟩
      rw [hL, Nat.digits_def' (by norm_num) h, pow_succ, ← Nat.div_div_eq_div_mul]
      simp

/-- A ten-bit window equal to 720 puts the binary of 720 inside the binary of `x`. -/
theorem infix_of (x i : ℕ) (h : x / 2 ^ i % 1024 = 720) :
    (Nat.digits 2 720).reverse <:+: (Nat.digits 2 x).reverse := by
  rw [List.reverse_infix]
  obtain ⟨L, hL⟩ := digits_suffix i x
  generalize x / 2 ^ i = y at h hL
  have hy : y = 720 + 2 ^ (Nat.digits 2 720).length * (y / 1024) := by
    have hl : (Nat.digits 2 720).length = 10 := by norm_num
    rw [hl]
    omega
  rw [hL, hy, ← Nat.digits_append_digits (by norm_num)]
  exact ⟨L, Nat.digits 2 (y / 1024), by simp⟩

/-- `chk n f is b`: with `f = n!`, the `k`-th entry of `is` is a window of 720 in `(n + k)!`,
and the list ends at `b`. -/
def chk : ℕ → ℕ → List ℕ → ℕ → Bool
  | n, _, [], b => n == b
  | n, f, i :: is, b => (f / 2 ^ i % 1024 == 720) && chk (n + 1) (f * (n + 1)) is b

def Q (n : ℕ) : Prop := (Nat.digits 2 720).reverse <:+: (Nat.digits 2 n.factorial).reverse

theorem chk_sound : ∀ (is : List ℕ) (a b : ℕ), chk a a.factorial is b = true →
    ∀ n, a ≤ n → n < b → Q n := by
  intro is
  induction is with
  | nil =>
    intro a b h n h1 h2
    simp [chk] at h
    omega
  | cons i is ih =>
    intro a b h n h1 h2
    simp only [chk, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e
      exact infix_of _ i h.1
    · have e2 : a.factorial * (a + 1) = (a + 1).factorial := by
        rw [Nat.factorial_succ, Nat.mul_comm]
      rw [e2] at h
      exact ih (a + 1) b h.2 n (by omega) h2

/-- Factorials by a running product. -/
def facc : ℕ → ℕ → ℕ → ℕ
  | 0, _, f => f
  | c + 1, n, f => facc c (n + 1) (f * (n + 1))

theorem facc_eq : ∀ c n, facc c n n.factorial = (n + c).factorial := by
  intro c
  induction c with
  | zero => intro n; rfl
  | succ c ih =>
    intro n
    have e2 : n.factorial * (n + 1) = (n + 1).factorial := by
      rw [Nat.factorial_succ, Nat.mul_comm]
    simp only [facc, e2]
    rw [ih (n + 1)]
    congr 1
    omega

def check (a : ℕ) (is : List ℕ) (b : ℕ) : Bool := chk a (facc a 0 1) is b

def R (a b : ℕ) : Prop := ∀ n, a ≤ n → n < b → Q n

theorem R_of {a b : ℕ} (is : List ℕ) (h : PLift (check a is b = true)) : R a b := by
  have h := h.down
  have e := facc_eq a 0
  simp only [Nat.factorial_zero, Nat.zero_add] at e
  unfold check at h
  rw [e] at h
  exact chk_sound is a b h

theorem R_glue {a b c : ℕ} (h1 : R a b) (h2 : R b c) : R a c := by
  intro k ha hc
  by_cases hb : k < b
  · exact h1 k ha hb
  · exact h2 k (by omega) hc

def t803 : PLift (check 803 [1452, 1303, 1420, 927, 1198, 4636, 1049, 1502, 2220, 3119, 2068, 830, 1168, 2684, 1376, 3044, 1771, 2032, 1510, 1969, 1105, 1205, 1465, 942, 893, 1483, 4074, 1225, 1107, 1215, 3185, 1961, 857, 1570, 1613, 1082, 1228, 1156, 2131, 2081, 6515, 923, 1695, 1093, 949, 1158, 917, 1399, 1040, 2004, 843, 3010, 2541, 1596, 1155, 1509, 2401, 3384, 1747, 4761, 2052, 856, 1084, 1016, 1788, 1661, 3773, 991, 1701, 3736, 2445, 3309, 2143, 1111, 939, 867, 2293, 1368, 2537, 872, 919, 1643, 3144, 875, 897, 1848, 889, 2694, 1177, 3096, 1111, 1465, 3753, 2323, 1413, 2389, 1607, 892, 2152, 4631, 3845, 1062, 1176, 1276, 1581, 1360, 3609, 1601, 2959, 904, 983, 1247, 1776, 1189, 2513, 2950, 2246, 3401, 4123, 1093, 4516, 1053, 1502, 955, 3345, 2303, 1457, 2282, 2806, 2787, 1550, 2829, 1078, 2875, 1475, 1135, 2827, 3992, 1279, 1444, 1522, 5490, 3215, 936, 1700, 3309, 2617, 1246, 982, 942, 2035, 1796, 1241, 1829, 1030, 1410, 1601, 1166, 1110, 1592, 1181, 955, 2483, 1181, 2591, 959, 1208, 1116, 1950, 993, 1910, 1203, 1921, 1350, 1673] 978 = true) := ⟨by decide +kernel⟩

def t978 : PLift (check 978 [1463, 3487, 1141, 2816, 5363, 988, 1216, 3185, 7014, 2676, 2121, 1017, 1034, 988, 2876, 2982, 1931, 984, 1604, 1309, 2370, 2536, 1121, 2356, 1092, 1011, 1004, 1220, 1498, 1540, 2048, 1738, 1129, 1182, 1503, 4414, 1450, 1422, 2536, 2593, 1074, 1224, 3868, 1737, 2480, 1371, 1381, 3205, 1053, 1025, 2701, 2850, 2162, 1234, 2319, 1044, 1122, 4921, 1504, 1354, 2076, 1704, 3515, 1218, 3329, 4378, 4343, 2378, 1852, 1685, 2352, 2523, 1400, 3768, 1323, 2238, 1139, 1539, 1260, 4006, 1091, 1276, 1734, 2936, 1054, 1480, 3053, 1356, 2347, 2018, 3205, 1261, 1399, 1218, 1260, 1201, 4954, 1226, 1710, 1577, 1490, 1089, 3074, 1072, 2818, 2381, 1075, 1497, 2078, 3867, 1207, 1461, 1644, 1282, 1530, 4015, 3518, 2220, 1184, 2114, 2028, 1652, 1485, 2756, 1486, 1857, 2934, 2630, 1396, 1395, 1898, 4174, 1535, 1866, 2253, 2664, 1128, 2114, 1794, 4480, 4553, 1710, 1113, 1457, 3425, 3239, 4582, 3085, 4934, 2052, 1485, 1288, 1594, 1314, 3809, 2765, 1440, 2244, 1168, 1204, 2405, 3070, 1857, 1882, 1521, 1351, 3195, 1135, 1345, 1252, 1197, 3287, 2776, 1289, 1722] 1153 = true) := ⟨by decide +kernel⟩

def t1153 : PLift (check 1153 [2152, 4948, 1369, 5316, 1351, 1366, 2502, 1687, 2611, 1752, 1471, 2155, 1487, 1612, 2131, 1624, 4268, 1380, 4754, 1351, 2885, 1386, 1203, 4658, 1208, 2643, 3178, 6378, 1799, 5390, 1490, 2151, 1386, 1922, 1262, 2059, 1636, 2019, 2120, 1698, 1337, 1185, 1815, 2827, 4201, 3675, 2032, 2446, 2270, 1527, 1218, 1883, 1315, 3443, 1196, 1290, 1364, 1502, 2858, 3317, 2317, 2988, 1637, 1418, 1703, 2010, 1749, 3237, 1455, 2242, 2138, 1852, 2386, 1502, 2027, 1807, 2534, 2205, 1368, 2022, 1235, 2208, 1420, 1587, 1868, 4589, 2874, 2220, 3128, 2366, 2769, 1377, 1888, 2384, 2049, 1240, 1916, 1504, 2248, 3168, 1620, 2055, 2080, 1575, 1591, 2923, 5095, 3213, 1812, 1307, 3939, 1491, 3999, 3271, 1590, 1429, 2187, 1326, 1958, 1975, 3146, 1368, 1561, 1492, 1987, 4125, 3559, 3433, 1554, 5753, 1289, 1649, 2309, 1581, 1441, 1541, 1726, 1630, 1490, 2032, 2328, 1565, 2891, 2683, 1366, 1780, 2703, 1894, 4216, 3840, 1506, 2088, 1623, 1810, 2758, 2150, 1885, 1349, 2708, 3620, 1752, 3788, 2661, 2446, 3442, 2929, 1309, 3907, 1337, 1328, 3386, 1545, 2442, 1486, 2337] 1328 = true) := ⟨by decide +kernel⟩

def t1328 : PLift (check 1328 [1435, 1818, 2832, 3055, 1396, 1548, 1693, 1455, 2678, 1421, 1476, 2164, 4350, 1757, 1404, 1339, 5028, 4770, 1453, 1876, 1376, 1767, 2157, 2288, 4133, 3670, 1772, 5486, 1347, 6677, 4809, 1668, 2766, 2128, 3305, 1899, 1820, 4374, 1607, 2407, 1378, 1704, 1495, 2645, 2519, 1362, 1523, 2124, 4836, 2772, 1811, 3401, 2588, 1746, 1452, 2355, 1543, 1469, 1938, 1461, 3597, 2257, 3299, 1908, 2213, 2385, 1951, 4140, 1610, 5849, 1479, 3824, 1755, 2033, 1725, 2607, 1629, 4744, 4532, 1846, 2524, 1460, 2257, 1439, 1505, 1463, 1673, 6844, 1863, 2307, 2916, 1449, 1925, 1705, 3153, 3496, 5055, 2025, 1818, 2422, 1659, 1740, 3366, 1641, 4396, 1482, 1521, 1812, 1747, 1524, 4542, 2786, 2275, 5326, 1926, 2328, 1780, 1498, 2412, 3396, 2895, 2717, 1552, 2523, 1442, 1585, 1569, 4133, 3146, 2070, 4488, 1484, 4061, 4869, 4649, 3137, 1966, 1568, 2148, 2249, 2074, 1647, 1663, 1498, 1898, 3294, 2816, 1817, 3108, 1987, 5031, 1487, 2644, 3204, 2726, 2242, 4099, 1810, 1989, 2052, 1831, 1764, 1546, 1944, 2191, 1482, 2741, 4623, 1519, 1778, 2656, 1520, 1646] 1501 = true) := ⟨by decide +kernel⟩

theorem all_range : R 803 1501 :=
  R_glue (R_glue (R_glue (R_of _ t803)
    (R_of _ t978))
    (R_of _ t1153))
    (R_of _ t1328)

end A103674H1

theorem OMA.solution : OMA.R_oeis_a103674_R1.H1 :=
  fun n h1 h2 => A103674H1.all_range n (by omega) (by omega)
