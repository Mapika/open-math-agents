import Unsolved.Direct.BoydLargeFloor

/-!
STATUS: NEW

Uniform strengthening of the counterexample in `BoydLargeFloor`. At every parameter
`a ≥ 9`, the printed rational generating function fails by degree 18.
Integer polynomial identities and the defining floor inequality suffice.
-/

namespace BoydLargeFloor

/-- The true floor orbit has nonnegative adjacent determinants, including at a zero seed. -/
theorem floor_log_concave (a n : ℕ) :
    (window a n).1 * (window a (n + 2)).1 ≤ (window a (n + 1)).1 ^ 2 := by
  change (window a n).1 * ((window a n).2 ^ 2 / (window a n).1) ≤ (window a n).2 ^ 2
  simpa only [Nat.mul_comm] using Nat.div_mul_le_self ((window a n).2 ^ 2) (window a n).1

/-- For every parameter at least nine there is a failed coefficient identity by degree 18. -/
theorem uniform_counterexample (a : ℕ) (ha : 9 ≤ a) : ∃ n ≤ 18, residual a n ≠ 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ha
  by_contra! h
  let z : ℤ := t
  let v (i : ℕ) : ℤ := (window (9 + t) i).1
  have hz : 0 ≤ z := Int.natCast_nonneg t
  have e0 : v 0 = 9 + 1 * z := by
    have h0 := h 0 (by decide)
    norm_num [residual, shift, numerator] at h0
    dsimp only [v, z]
    linear_combination h0
  have e1 : v 1 = 73 + 17 * z + 1 * z ^ 2 := by
    have h1 := h 1 (by decide)
    norm_num [residual, shift, numerator] at h1
    dsimp only [v, z]
    linear_combination h1 + (8 + (t : ℤ)) * e0
  have e2 : v 2 = 592 + 210 * z + 25 * z ^ 2 + 1 * z ^ 3 := by
    have h2 := h 2 (by decide)
    norm_num [residual, shift, numerator] at h2
    dsimp only [v, z]
    linear_combination h2 + (8 + (t : ℤ)) * e1 + e0
  have e3 : v 3 = 4800 + 2288 * z + 411 * z ^ 2 + 33 * z ^ 3 + 1 * z ^ 4 := by
    have h3 := h 3 (by decide)
    norm_num [residual, shift, numerator] at h3
    dsimp only [v, z]
    linear_combination h3 + (8 + (t : ℤ)) * e2 + e1 - e0
  have e4 : v 4 = 38918 + 23297 * z + 5600 * z ^ 2 + 676 * z ^ 3 + 41 * z ^ 4 + 1 * z ^ 5 := by
    have h4 := h 4 (by decide)
    norm_num [residual, shift, numerator] at h4
    dsimp only [v, z]
    linear_combination h4 + (8 + (t : ℤ)) * e3 + e2 - e1
  have e5 : v 5 = 315543 + 227371 * z + 68483 * z ^ 2 + 11040 * z ^ 3 + 1005 * z ^ 4 + 49 * z ^ 5 + 1 * z ^ 6 := by
    have h5 := h 5 (by decide)
    norm_num [residual, shift, numerator] at h5
    dsimp only [v, z]
    linear_combination h5 + (8 + (t : ℤ)) * e4 + e3 - e2 - e0
  have e6 : v 6 = 2558389 + 2155503 * z + 780423 * z ^ 2 + 157446 * z ^ 3 + 19120 * z ^ 4 + 1398 * z ^ 5 + 57 * z ^ 6 + 1 * z ^ 7 := by
    have h6 := h 6 (by decide)
    norm_num [residual, shift, numerator] at h6
    dsimp only [v, z]
    linear_combination h6 + (8 + (t : ℤ)) * e5 + e4 - e3 - e1
  have e7 : v 7 = 20743145 + 20006277 * z + 8461745 * z ^ 2 + 2050354 * z ^ 3 + 311370 * z ^ 4 + 30352 * z ^ 5 + 1855 * z ^ 6 + 65 * z ^ 7 + 1 * z ^ 8 := by
    have h7 := h 7 (by decide)
    norm_num [residual, shift, numerator] at h7
    dsimp only [v, z]
    linear_combination h7 + (8 + (t : ℤ)) * e6 + e5 - e4 - e2
  have e8 : v 8 = 168183206 + 182719205 * z + 88411766 * z ^ 2 + 25010950 * z ^ 3 + 4559428 * z ^ 4 + 555535 * z ^ 5 + 45248 * z ^ 6 + 2376 * z ^ 7 + 73 * z ^ 8 + 1 * z ^ 9 := by
    have h8 := h 8 (by decide)
    norm_num [residual, shift, numerator] at h8
    dsimp only [v, z]
    linear_combination h8 + (8 + (t : ℤ)) * e7 + e6 - e5 - e3
  have e9 : v 9 = 1363611486 + 1647764323 * z + 897689055 * z ^ 2 + 290391598 * z ^ 3 + 61778583 * z ^ 4 + 9032661 * z ^ 5 + 919317 * z ^ 6 + 64320 * z ^ 7 + 2961 * z ^ 8 + 81 * z ^ 9 + 1 * z ^ 10 := by
    have h9 := h 9 (by decide)
    norm_num [residual, shift, numerator] at h9
    dsimp only [v, z]
    linear_combination h9 + (8 + (t : ℤ)) * e8 + e7 - e6 - e4
  have e10 : v 10 = 11056016406 + 14708211627 * z + 8909158301 * z ^ 2 + 3243771395 * z ^ 3 + 788867315 * z ^ 4 + 134565005 * z ^ 5 + 16430589 * z ^ 6 + 1436188 * z ^ 7 + 88080 * z ^ 8 + 3610 * z ^ 9 + 89 * z ^ 10 + 1 * z ^ 11 := by
    have h10 := h 10 (by decide)
    norm_num [residual, shift, numerator] at h10
    dsimp only [v, z]
    linear_combination h10 + (8 + (t : ℤ)) * e9 + e8 - e7 - e5
  have e11 : v 11 = 89641001139 + 130184599037 * z + 86789974901 * z ^ 2 + 35124552663 * z ^ 3 + 9611909950 * z ^ 4 + 1873863083 * z ^ 5 + 266883729 * z ^ 6 + 27982036 * z ^ 7 + 2143716 * z ^ 8 + 117040 * z ^ 9 + 4323 * z ^ 10 + 97 * z ^ 11 + 1 * z ^ 12 := by
    have h11 := h 11 (by decide)
    norm_num [residual, shift, numerator] at h11
    dsimp only [v, z]
    linear_combination h11 + (8 + (t : ℤ)) * e10 + e9 - e8 - e6
  have e12 : v 12 = 726799670887 + 1144158234462 * z + 832507405746 * z ^ 2 + 370737725648 * z ^ 3 + 112746609625 * z ^ 4 + 24728316606 * z ^ 5 + 4024442332 * z ^ 6 + 492111820 * z ^ 7 + 45216882 * z ^ 8 + 3083565 * z ^ 9 + 151712 * z ^ 10 + 5100 * z ^ 11 + 105 * z ^ 12 + 1 * z ^ 13 := by
    have h12 := h 12 (by decide)
    norm_num [residual, shift, numerator] at h12
    dsimp only [v, z]
    linear_combination h12 + (8 + (t : ℤ)) * e11 + e10 - e9 - e7
  have e13 : v 13 = 5892814168623 + 9995359214788 * z + 7882009885264 * z ^ 2 + 3830264981248 * z ^ 3 + 1281529085855 * z ^ 4 + 312311885016 * z ^ 5 + 57174263154 * z ^ 6 + 7987880364 * z ^ 7 + 855902439 * z ^ 8 + 69998831 * z ^ 9 + 4301495 * z ^ 10 + 192608 * z ^ 11 + 5941 * z ^ 12 + 113 * z ^ 13 + 1 * z ^ 14 := by
    have h13 := h 13 (by decide)
    norm_num [residual, shift, numerator] at h13
    dsimp only [v, z]
    linear_combination h13 + (8 + (t : ℤ)) * e12 + e11 - e10 - e8
  have e14 : v 14 = 47778308407246 + 86868013758029 * z + 73796258038690 * z ^ 2 + 38859452516635 * z ^ 3 + 14185570589180 * z ^ 4 + 3802869586845 * z ^ 5 + 773462629534 * z ^ 6 + 121541371530 * z ^ 7 + 14878170081 * z ^ 8 + 1418859531 * z ^ 9 + 104558179 * z ^ 10 + 5847362 * z ^ 11 + 240240 * z ^ 12 + 6846 * z ^ 13 + 121 * z ^ 14 + 1 * z ^ 15 := by
    have h14 := h 14 (by decide)
    norm_num [residual, shift, numerator] at h14
    dsimp only [v, z]
    linear_combination h14 + (8 + (t : ℤ)) * e13 + e12 - e11 - e9
  have e15 : v 15 = 387381425739298 + 751558911240177 * z + 684278671388766 * z ^ 2 + 388128161655975 * z ^ 3 + 153512010838990 * z ^ 4 + 44895976287345 * z ^ 5 + 10043704013350 * z ^ 6 + 1753287934130 * z ^ 7 + 241377329655 * z ^ 8 + 26295957985 * z ^ 9 + 2259474657 * z ^ 10 + 151524582 * z ^ 11 + 7775118 * z ^ 12 + 295120 * z ^ 13 + 7815 * z ^ 14 + 129 * z ^ 15 + 1 * z ^ 16 := by
    have h15 := h 15 (by decide)
    norm_num [residual, shift, numerator] at h15
    dsimp only [v, z]
    linear_combination h15 + (8 + (t : ℤ)) * e14 + e13 - e12 - e10
  have e16 : v 16 = 3140847259151868 + 6476595185604918 * z + 6291615740528830 * z ^ 2 + 3824298027619290 * z ^ 3 + 1629118677961270 * z ^ 4 + 516168504976496 * z ^ 5 + 125961629876796 * z ^ 6 + 24183532995520 * z ^ 7 + 3698326695296 * z ^ 8 + 453093737195 * z ^ 9 + 44472007602 * z ^ 10 + 3477325970 * z ^ 11 + 213959824 * z ^ 12 + 10142811 * z ^ 13 + 357760 * z ^ 14 + 8848 * z ^ 15 + 137 * z ^ 16 + 1 * z ^ 17 := by
    have h16 := h 16 (by decide)
    norm_num [residual, shift, numerator] at h16
    dsimp only [v, z]
    linear_combination h16 + (8 + (t : ℤ)) * e15 + e14 - e13 - e11
  have e17 : v 17 = 25465654390876109 + 55617155483238898 * z + 57419171015779888 * z ^ 2 + 37234897932896842 * z ^ 3 + 16996461144949635 * z ^ 4 + 5799535096157132 * z ^ 5 + 1533127760932348 * z ^ 6 + 321061148291736 * z ^ 7 + 53996600500580 * z ^ 8 + 7347950607745 * z ^ 9 + 811024562777 * z ^ 10 + 72436287482 * z ^ 11 + 5196539335 * z ^ 12 + 295390585 * z ^ 13 + 13012585 * z ^ 14 + 428672 * z ^ 15 + 9945 * z ^ 16 + 145 * z ^ 17 + 1 * z ^ 18 := by
    have h17 := h 17 (by decide)
    norm_num [residual, shift, numerator] at h17
    dsimp only [v, z]
    linear_combination h17 + (8 + (t : ℤ)) * e16 + e15 - e14 - e12
  have e18 : v 18 = 206472808146252819 + 476117939171937246 * z + 520569978668732802 * z ^ 2 + 358730694079936691 * z ^ 3 + 174680912230530347 * z ^ 4 + 63863702131010826 * z ^ 5 + 18180417935216208 * z ^ 6 + 4124039204447262 * z ^ 7 + 756490045759578 * z ^ 8 + 113206933142919 * z ^ 9 + 13878355341411 * z ^ 10 + 1393840471413 * z ^ 11 + 114214780927 * z ^ 12 + 7569511593 * z ^ 13 + 399841209 * z ^ 14 + 16450680 * z ^ 15 + 508368 * z ^ 16 + 11106 * z ^ 17 + 153 * z ^ 18 + 1 * z ^ 19 := by
    have h18 := h 18 (by decide)
    norm_num [residual, shift, numerator] at h18
    dsimp only [v, z]
    linear_combination h18 + (8 + (t : ℤ)) * e17 + e16 - e15 - e13
  have hdet : v 16 * v 18 - v 17 ^ 2 =
      23657136011 + 109622063606 * z + 120230375746 * z ^ 2 + 66534527310 * z ^ 3 + 22774708458 * z ^ 4 + 5268075640 * z ^ 5 + 859485032 * z ^ 6 + 100654400 * z ^ 7 + 8449705 * z ^ 8 + 497907 * z ^ 9 + 19604 * z ^ 10 + 464 * z ^ 11 + 5 * z ^ 12 := by
    rw [e16, e17, e18]
    ring
  have hpos : 0 < v 16 * v 18 - v 17 ^ 2 := by
    rw [hdet]
    positivity
  have hfloor : v 16 * v 18 ≤ v 17 ^ 2 := by
    dsimp only [v]
    exact_mod_cast floor_log_concave (9 + t) 16
  omega

#print axioms uniform_counterexample

end BoydLargeFloor
