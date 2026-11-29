import OMAStatements.S_oeis_a306631
import Mathlib

/-!
STATUS: PARTIAL
# Alcover's inverse partition approximation, its displacement and sharp cutoff

The real inverse uses exactly the increasing-branch infimum in OEIS A306631.
The limit in Alcover.displacement assumes only the quantitative relative
error in Banerjee, Paule, Radu and Zeng, "New inequalities for p(n) and
log p(n)", equations (3.2) and (3.3), as stated in Alcover.forwardExpansion.
https://pmc.ncbi.nlm.nih.gov/articles/PMC10335990/
Alcover.ninth unconditionally proves that the registered inverse rounds to
8 at the partition number of 9. Alcover.finite_bracket verifies all 111
strict brackets from 10 through 120 against the original partition cardinal.
The integer generating-function argument adapts the credited earlier
mod-2 proof; the explicit coefficient and exponential bounds follow below.
-/


namespace Alcover
open OMA.S_oeis_a306631 Set Real
noncomputable section

def edge : ℝ := 6 / Real.pi^2
def C : ℝ := Real.pi * Real.sqrt (2/3)

theorem cpos : 0<C := mul_pos Real.pi_pos (Real.sqrt_pos.2 (by norm_num))
theorem c_sq : C^2 = Real.pi^2 * (2/3) := by
  rw [C,mul_pow,Real.sq_sqrt (by norm_num)]
theorem edge_pos : 0<edge := by unfold edge; positivity
theorem f_eq (x:ℝ) : f x = Real.exp (C*Real.sqrt x)/(4*x*Real.sqrt 3) := by
  unfold f C
  rw [show 2*x/3=(2/3)*x by ring,Real.sqrt_mul (by norm_num : 0≤(2/3:ℝ))]
  rw [mul_assoc Real.pi]
theorem continuous_f : ContinuousOn f (Ici edge) := by
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro x hx
  have xp:=edge_pos.trans_le hx
  positivity
theorem mono_f : StrictMonoOn f (Ici edge) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) continuous_f
  intro x hx
  rw [interior_Ici,mem_Ioi] at hx
  have xp:=edge_pos.trans hx
  have rt:=Real.sqrt_pos.2 xp
  have rs:=Real.sq_sqrt xp.le
  have lower : 2 < C*Real.sqrt x := by
    have h : 6 < x*Real.pi^2 := (div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)).mp hx
    have sq : 4 < (C*Real.sqrt x)^2 := by rw [mul_pow,c_sq,rs];nlinarith
    nlinarith [mul_pos cpos rt]
  let g := fun y:ℝ=>Real.exp (C*Real.sqrt y)/(4*y*Real.sqrt 3)
  have same : f =ᶠ[nhds x] g := by
    filter_upwards [eventually_gt_nhds xp] with y hy using f_eq y
  rw [same.deriv_eq]
  have der := (((Real.hasDerivAt_sqrt xp.ne').const_mul C).exp).div
    (((hasDerivAt_id x).const_mul 4).mul_const (Real.sqrt 3)) (by dsimp;positivity)
  change 0<deriv g x
  rw [show deriv g x=_ from der.deriv]
  dsimp
  apply div_pos _ (by positivity)
  have ee:=Real.exp_pos (C*Real.sqrt x)
  have rr : Real.sqrt 3>0 := by positivity
  field_simp [rt.ne']
  have A : 0 < C*x - Real.sqrt x*2 := by nth_rw 1 [←rs]; nlinarith [mul_pos rt (sub_pos.mpr lower)]
  simpa using mul_pos (mul_pos (mul_pos ee (by norm_num : (0:ℝ)<4)) rr) A

theorem round_from_bracket {n m:ℕ} (hn:9<n)
   (lo : f ((n:ℝ)-1/2) < (m:ℝ)) (hi : (m:ℝ) < f ((n:ℝ)+1/2)) : a m=(n:ℤ) := by
  have edgeL : edge ≤ (n:ℝ)-1/2 := by
    have N : 9<(n:ℝ) := by exact_mod_cast hn
    have p:=Real.pi_gt_three
    unfold edge
    apply (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ)≤n-1/2 by linarith) (sq_nonneg Real.pi)]
  have le : (n:ℝ)-1/2 ≤ n+1/2 := by linarith
  have range := intermediate_value_Icc le (continuous_f.mono (fun x hx=>edgeL.trans hx.1))
  obtain ⟨z,hz,hzm⟩ := range (show (m:ℝ)∈Icc (f ((n:ℝ)-1/2)) (f ((n:ℝ)+1/2)) from ⟨lo.le,hi.le⟩)
  have strict : z < n+1/2 := lt_of_le_of_ne hz.2 (fun h=>by rw [←h,hzm] at hi;exact hi.false)
  let A := {x:ℝ | edge≤x ∧ (m:ℝ)≤f x}
  have mem : z∈A := ⟨edgeL.trans hz.1,hzm.ge⟩
  have lub : (n:ℝ)-1/2 ≤ sInf A := by
    apply le_csInf ⟨_,mem⟩
    intro x hx
    by_contra! b
    have := mono_f hx.1 edgeL b
    exact (not_lt_of_ge hx.2) (this.trans lo)
  have ub := (csInf_le (show BddBelow A from ⟨edge,fun _ h=>h.1⟩) mem).trans_lt strict
  exact round_eq_iff.mpr (by exact_mod_cast (show sInf A∈Ico ((n:ℝ)-1/2) (n+1/2) from ⟨lub,ub⟩))
end
end Alcover

namespace Alcover
open PowerSeries PowerSeries.WithPiTopology
/-- Over the integers, following the mod-2 generating-function argument by
Michael Bisbjerg (@LordMike), PartitionParity.kolberg, 35ee8603cd5c. -/
theorem prod_eq_one :
    (PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℤ)) * pentagonalSeries ℤ = 1 := by
  have h1 : (PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℤ)) =
      ∏' i, ∑' j : ℕ, (X ^ ((i + 1) * j) : ℤ⟦X⟧) := by
    have := Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (fun _ => True)
    simpa [Nat.Partition.restricted] using this
  have hm : Multipliable (fun i : ℕ => ∑' j : ℕ, (X ^ ((i + 1) * j) : ℤ⟦X⟧)) := by
    simpa using Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (fun _ => True)
  rw [← tprod_one_sub_X_pow, h1, ← hm.tprod_mul (multipliable_one_sub_X_pow _)]
  have h2 : ∀ i : ℕ, (∑' j : ℕ, (X ^ ((i + 1) * j) : ℤ⟦X⟧)) * (1 - X ^ (i + 1)) = 1 := by
    intro i
    have := tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (R := ℤ)
      (f := (X ^ (i+1) : ℤ⟦X⟧)) (by simp)
    simpa [pow_mul] using this
  simp_rw [h2]
  exact tprod_one


def table (n : ℕ) : ℕ := (#[1,1,2,3,5,7,11,15,22,30,42,56,77,101,135,176,231,297,385,490,627,792,1002,1255,1575,1958,2436,3010,3718,4565,5604,6842,8349,10143,12310,14883,17977,21637,26015,31185,37338,44583,53174,63261,75175,89134,105558,124754,147273,173525,204226,239943,281589,329931,386155,451276,526823,614154,715220,831820,966467,1121505,1300156,1505499,1741630,2012558,2323520,2679689,3087735,3554345,4087968,4697205,5392783,6185689,7089500,8118264,9289091,10619863,12132164,13848650,15796476,18004327,20506255,23338469,26543660,30167357,34262962,38887673,44108109,49995925,56634173,64112359,72533807,82010177,92669720,104651419,118114304,133230930,150198136,169229875,190569292,214481126,241265379,271248950,304801365,342325709,384276336,431149389,483502844,541946240,607163746,679903203,761002156,851376628,952050665,1064144451,1188908248,1327710076,1482074143,1653668665,1844349560] : Array ℕ)[n]?.getD 0
def ecoeff (n : ℕ) : ℤ := (#[1,-1,-1,0,0,1,0,1,0,0,0,0,-1,0,0,-1,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0] : Array ℤ)[n]?.getD 0
def offset (k : Fin 21) : ℤ := k.val-10
private theorem echeck : ∀ n : Fin 121,
    (ecoeff n.val ≠ 0 → ∃ k : Fin 21, pentagonal (offset k) = n.val) ∧
    ∀ k : Fin 21, pentagonal (offset k) = n.val →
      ecoeff n.val = (if Even (offset k) then 1 else -1) := by decide +kernel

theorem coeff_exact (n : ℕ) (hn : n<121) : (pentagonalSeries ℤ).coeff n = ecoeff n := by
  obtain ⟨a,b⟩ := echeck ⟨n,hn⟩
  by_cases h : n∈Set.range pentagonal
  · obtain ⟨j,rfl⟩ := h
    have eq := two_mul_natCast_pentagonal j
    have hbound : (pentagonal j : ℤ) ≤ 120 := by exact_mod_cast (show pentagonal j ≤120 by omega)
    have low : -10 ≤ j := by by_contra! hl; nlinarith [mul_nonneg (a:= -j-10) (b:= -j-10) (by omega) (by omega)]
    have high : j ≤ 10 := by by_contra! hh; nlinarith [sq_nonneg (j-10)]
    let k : Fin 21 := ⟨(j+10).toNat,by omega⟩
    have ke : offset k = j := by dsimp [k,offset];omega
    rw [coeff_pentagonalSeries_pentagonal,b k (by simp only [ke]),ke]
    split_ifs with h
    · simp [Int.negOnePow_even _ h]
    · simp [Int.negOnePow_odd _ (Int.not_even_iff_odd.mp h)]
  · rw [coeff_pentagonalSeries_eq_zero ℤ h]
    by_contra hne
    obtain ⟨k,hk⟩ := a (Ne.symm hne)
    exact h ⟨_,hk⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem convolution : ∀ n : Fin 121,
    (∑ k ∈ Finset.range (n.val+1), (table k : ℤ)*ecoeff (n.val-k)) =
      (if n.val=0 then 1 else 0) := by decide +kernel

set_option maxRecDepth 5000 in
theorem card_table (n : ℕ) (hn : n<121) : Fintype.card (Nat.Partition n) = table n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have realcount := congrArg (PowerSeries.coeff n) prod_eq_one
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one] at realcount
    simp only [coeff_mk] at realcount
    have tab := convolution ⟨n,hn⟩
    change (∑ k ∈ Finset.range (n+1), (table k : ℤ)*ecoeff (n-k)) = _ at tab
    rw [Finset.sum_range_succ, Nat.sub_self] at tab realcount
    have sum : (∑ i ∈ Finset.range n, ((Fintype.card (Nat.Partition i) : ℕ):ℤ)*
        (pentagonalSeries ℤ).coeff (n-i)) =
        ∑ i ∈ Finset.range n, (table i : ℤ)*ecoeff (n-i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih i (Finset.mem_range.mp hi) ((Finset.mem_range.mp hi).trans hn),coeff_exact _ (by omega)]
    rw [sum,coeff_exact 0 (by decide)] at realcount
    have e : ecoeff 0 = 1 := by decide
    rw [e,mul_one] at realcount tab
    exact_mod_cast (show (Fintype.card (Nat.Partition n):ℤ)=(table n:ℤ) by linarith)
end Alcover

namespace Alcover
open Finset
def poly (t : ℚ) : ℚ := ∑ k ∈ range 9, t^k / k.factorial

def enclosure (m : ℕ) (l h a b : ℚ) : Prop :=
  0≤l ∧ l≤h ∧ h≤1 ∧ 0≤a ∧
  (32*l)^2 *3 ≤ (3141592/1000000)^2 *m ∧
  (3141593/1000000)^2 *m ≤ (32*h)^2 *3 ∧
  a ≤ poly l - 1/300000 ∧ poly h + 1/300000 ≤ b
instance (m : ℕ) (l h a b : ℚ) : Decidable (enclosure m l h a b) := by unfold enclosure;infer_instance

private theorem exp_error (q : ℚ) (h₀ : 0 ≤ q) (h₁ : q ≤ 1) :
    |Real.exp (q:ℝ) - (poly q:ℝ)| ≤ 1/300000 := by
  have h₀' : (0:ℝ)≤q := by exact_mod_cast h₀
  have h₁' : (q:ℝ)≤1 := by exact_mod_cast h₁
  have E := Real.exp_bound (x:=(q:ℝ)) (by rwa [abs_of_nonneg h₀']) (n:=9) (by decide)
  have H : ((poly q : ℚ):ℝ) = ∑ m ∈ range 9,(q:ℝ)^m/m.factorial := by
    push_cast [poly]; rfl
  rw [H,abs_of_nonneg h₀'] at *
  norm_num [Nat.factorial] at E
  have P : (q:ℝ)^9≤1 := pow_le_one₀ h₀' h₁'
  linarith

theorem exp_interval {m : ℕ} {l h a b : ℚ} (hc : enclosure m l h a b) :
    (a:ℝ)^32 ≤ Real.exp (Real.pi*Real.sqrt (m/3)) ∧
    Real.exp (Real.pi*Real.sqrt (m/3)) ≤ (b:ℝ)^32 := by
  obtain ⟨l0,lh,h1,a0,glo,ghi,low,high⟩ := hc
  have zl : (0:ℝ) ≤ l := by exact_mod_cast l0
  have zh : (0:ℝ) ≤ h := by exact_mod_cast l0.trans lh
  have alo : (0:ℝ) ≤ a := by exact_mod_cast a0
  let s : ℝ := Real.sqrt (m/3)
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s^2 = m/3 := Real.sq_sqrt (by positivity)
  have sl : 32*(l:ℝ) ≤ (3141592/1000000:ℝ)*s := by
    have T : (32*(l:ℝ))^2*3 ≤ (3141592/1000000:ℝ)^2*m := by
      have et := (Rat.cast_le (K:=ℝ)).2 glo
      push_cast at et
      exact et
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    nlinarith only [s2,T]
  have sh : (3141593/1000000:ℝ)*s ≤ 32*(h:ℝ) := by
    have T : (3141593/1000000:ℝ)^2*m ≤ (32*(h:ℝ))^2*3 := by
      have et := (Rat.cast_le (K:=ℝ)).2 ghi
      push_cast at et
      exact et
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    nlinarith only [s2,T]
  have yl : 32*(l:ℝ) ≤ Real.pi*s :=
    sl.trans (mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_d6]) s0)
  have yh : Real.pi*s ≤ 32*(h:ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_d6]) s0).trans sh
  have p1 := (abs_sub_le_iff.mp (exp_error l l0 (lh.trans h1))).2
  have p2 := (abs_sub_le_iff.mp (exp_error h (l0.trans lh) h1)).1
  have low' : (a:ℝ) ≤ (poly l:ℝ)-1/300000 := by
    have et := (Rat.cast_le (K:=ℝ)).2 low
    push_cast at et
    exact et
  have high' : (poly h:ℝ)+1/300000 ≤ b := by
    have et := (Rat.cast_le (K:=ℝ)).2 high
    push_cast at et
    exact et
  have E1 := Real.exp_le_exp.mpr yl
  have E2 := Real.exp_le_exp.mpr yh
  rw [show (32:ℝ)=(32:ℕ) by norm_num,Real.exp_nat_mul] at E1 E2
  exact ⟨(pow_le_pow_left₀ alo (by linarith : (a:ℝ) ≤ Real.exp l) 32).trans E1,
    E2.trans (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith : Real.exp h ≤ (b:ℝ)) 32)⟩
end Alcover

namespace Alcover
def xl (n : ℕ) : ℚ := (((#[56681, 98174, 126743, 149964, 170043, 187990, 204367, 219525, 233702, 247067, 259745, 271833, 283406, 294524, 305237, 315587, 325608, 335330, 344778, 353974, 362936, 371683, 380229, 388586, 396768, 404784, 412645, 420359, 427933, 435376, 442694, 449893, 456978, 463955, 470829, 477604, 484284, 490873, 497375, 503793, 510130, 516390, 522575, 528687, 534729, 540704, 546613, 552460, 558245, 563971, 569639, 575251, 580809, 586315, 591769, 597173, 602529, 607838, 613101, 618319, 623493, 628625, 633715, 638764, 643774, 648746, 653679, 658576, 663436, 668261, 673052, 677808, 682532, 687223, 691882, 696510, 701107, 705675, 710213, 714722, 719204, 723657, 728083, 732482, 736855, 741203, 745525, 749822, 754094, 758343, 762567, 766769, 770947, 775104, 779237, 783350, 787440, 791510, 795558, 799586, 803594, 807583, 811551, 815500, 819430, 823342, 827235, 831109, 834966, 838805, 842626, 846431, 850218, 853988, 857742, 861479, 865201, 868906, 872596, 876270, 879929] : Array ℕ)[n]?.getD 0 : ℕ) : ℚ)/1000000
def xu (n : ℕ) : ℚ := (((#[56682, 98175, 126744, 149965, 170044, 187991, 204368, 219526, 233703, 247068, 259747, 271834, 283407, 294525, 305238, 315588, 325609, 335331, 344779, 353975, 362937, 371684, 380230, 388587, 396769, 404785, 412646, 420360, 427934, 435377, 442695, 449894, 456979, 463956, 470830, 477605, 484285, 490874, 497376, 503794, 510132, 516391, 522576, 528688, 534730, 540705, 546615, 552461, 558246, 563972, 569640, 575252, 580810, 586316, 591770, 597174, 602530, 607839, 613102, 618320, 623494, 628626, 633716, 638766, 643776, 648747, 653680, 658577, 663437, 668262, 673053, 677810, 682533, 687224, 691883, 696511, 701109, 705676, 710214, 714724, 719205, 723658, 728084, 732484, 736857, 741204, 745526, 749823, 754095, 758344, 762569, 766770, 770949, 775105, 779239, 783351, 787441, 791511, 795560, 799588, 803596, 807584, 811552, 815501, 819432, 823343, 827236, 831111, 834967, 838806, 842628, 846432, 850219, 853989, 857743, 861481, 865202, 868907, 872597, 876271, 879930] : Array ℕ)[n]?.getD 0 : ℕ) : ℚ)/1000000
def el (n : ℕ) : ℚ := (((#[1058314, 1103151, 1135121, 1161789, 1185352, 1206818, 1226744, 1245481, 1263264, 1280261, 1296596, 1312364, 1327640, 1342483, 1356943, 1371060, 1384869, 1398398, 1411673, 1424714, 1437540, 1450169, 1462616, 1474890, 1487007, 1498975, 1510805, 1522504, 1534079, 1545540, 1556892, 1568141, 1579290, 1590348, 1601317, 1612203, 1623009, 1633738, 1644395, 1654983, 1665504, 1675963, 1686361, 1696699, 1706982, 1717212, 1727389, 1737518, 1747599, 1757634, 1767625, 1777573, 1787480, 1797349, 1807179, 1816971, 1826729, 1836453, 1846144, 1855802, 1865429, 1875027, 1884595, 1894134, 1903648, 1913136, 1922597, 1932035, 1941448, 1950838, 1960207, 1969552, 1978878, 1988183, 1997467, 2006733, 2015979, 2025209, 2034421, 2043614, 2052795, 2061956, 2071102, 2080233, 2089350, 2098454, 2107544, 2116619, 2125681, 2134732, 2143768, 2152795, 2161808, 2170814, 2179804, 2188788, 2197759, 2206722, 2215673, 2224616, 2233550, 2242477, 2251393, 2260301, 2269202, 2278096, 2286982, 2295859, 2304731, 2313596, 2322453, 2331307, 2340152, 2348991, 2357826, 2366654, 2375479, 2384296, 2393111, 2401919, 2410724] : Array ℕ)[n]?.getD 0 : ℕ) : ℚ)/1000000
def eu (n : ℕ) : ℚ := (((#[1058323, 1103160, 1135130, 1161797, 1185361, 1206826, 1226753, 1245490, 1263273, 1280270, 1296606, 1312373, 1327649, 1342492, 1356952, 1371069, 1384878, 1398407, 1411682, 1424723, 1437549, 1450178, 1462625, 1474899, 1487016, 1498984, 1510814, 1522513, 1534089, 1545549, 1556901, 1568150, 1579300, 1590357, 1601327, 1612212, 1623018, 1633747, 1644405, 1654992, 1665515, 1675972, 1686370, 1696709, 1706991, 1717221, 1727400, 1737528, 1747608, 1757644, 1767634, 1777582, 1787490, 1797359, 1807188, 1816981, 1826738, 1836462, 1846153, 1855811, 1865438, 1875036, 1884605, 1894146, 1903659, 1913146, 1922607, 1932045, 1941457, 1950848, 1960216, 1969563, 1978888, 1988192, 1997477, 2006743, 2015991, 2025219, 2034430, 2043626, 2052804, 2061966, 2071112, 2080245, 2089362, 2098464, 2107553, 2116629, 2125691, 2134742, 2143780, 2152805, 2161820, 2170824, 2179816, 2188798, 2197769, 2206732, 2215685, 2224628, 2233562, 2242487, 2251403, 2260311, 2269214, 2278106, 2286992, 2295871, 2304741, 2313606, 2322466, 2331317, 2340162, 2349001, 2357836, 2366666, 2375489, 2384306, 2393121, 2401929, 2410734] : Array ℕ)[n]?.getD 0 : ℕ) : ℚ)/1000000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem cert_all : ∀ i : Fin 121, enclosure (2*i.val+1) (xl i) (xu i) (el i) (eu i) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bracket_all : ∀ n : Fin 121, 10≤n.val →
    (eu (n.val-1))^32 < 2*(2*(n.val:ℚ)-1)*(1732050/1000000)*(table n.val:ℚ) ∧
    2*(2*(n.val:ℚ)+1)*(1732051/1000000)*(table n.val:ℚ) < (el n.val)^32 := by decide +kernel
end Alcover


namespace Alcover
open OMA.S_oeis_a306631

theorem finite_bracket (n : ℕ) (hn : 10 ≤ n) (hN : n<121) :
    f (n-1/2) < (Fintype.card (Nat.Partition n):ℝ) ∧
    (Fintype.card (Nat.Partition n):ℝ) < f (n+1/2) := by
  obtain ⟨A,B⟩ := bracket_all ⟨n,hN⟩ hn
  have A' := (Rat.cast_lt (K:=ℝ)).2 A
  have B' := (Rat.cast_lt (K:=ℝ)).2 B
  push_cast at A' B'
  change (eu (n-1):ℝ)^32 <
    2*(2*(n:ℝ)-1)*(1732050/1000000)*(table n:ℝ) at A'
  change 2*(2*(n:ℝ)+1)*(1732051/1000000)*(table n:ℝ) < (el n:ℝ)^32 at B'
  have prev := (exp_interval (cert_all (⟨n-1,by omega⟩ : Fin 121))).2
  have post := (exp_interval (cert_all (⟨n,hN⟩ : Fin 121))).1
  change Real.exp (Real.pi*Real.sqrt (((2*(n-1)+1:ℕ):ℝ)/3)) ≤ (eu (n-1):ℝ)^32 at prev
  change (el n:ℝ)^32 ≤ Real.exp (Real.pi*Real.sqrt (((2*n+1:ℕ):ℝ)/3)) at post
  push_cast [Nat.cast_sub (show 1≤n by omega)] at prev post
  rw [card_table n hN]
  have N : (10:ℝ)≤n := by exact_mod_cast hn
  have L : (1732050/1000000:ℝ) ≤ Real.sqrt 3 := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have H : Real.sqrt 3 ≤ (1732051/1000000:ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1
    rw [Real.sq_sqrt (by norm_num)];norm_num
  have t : (0:ℝ)≤table n := Nat.cast_nonneg _
  unfold f
  constructor
  · apply (div_lt_iff₀ (mul_pos (by linarith) (Real.sqrt_pos.2 (by norm_num)))).2
    rw [show 2*((n:ℝ)-1/2)/3=(2*((n:ℝ)-1)+1)/3 by ring]
    refine (prev.trans_lt A').trans_le ?_
    have T:= mul_le_mul_of_nonneg_left L (show 0≤2*(2*(n:ℝ)-1) by linarith)
    calc
      _ ≤ (2*(2*(n:ℝ)-1)*Real.sqrt 3)*(table n:ℝ) := mul_le_mul_of_nonneg_right T t
      _ = _ := by ring
  · apply (lt_div_iff₀ (by positivity)).2
    rw [show 2*((n:ℝ)+1/2)/3=(2*(n:ℝ)+1)/3 by ring]
    refine (LE.le.trans_lt ?_ B').trans_le post
    have T:= mul_le_mul_of_nonneg_left H (show 0≤2*(2*(n:ℝ)+1) by positivity)
    calc
      _ = 2*(2*(n:ℝ)+1)*Real.sqrt 3*(table n:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right T t
end Alcover

namespace Alcover
open OMA.S_oeis_a306631

set_option maxRecDepth 10000 in
theorem endpoint : f (8-1/2) < (Fintype.card (Nat.Partition 9):ℝ) ∧
    (Fintype.card (Nat.Partition 9):ℝ) < f (8+1/2) := by
  have p : Fintype.card (Nat.Partition 9) = 30 :=
    (card_table _ (by decide)).trans (by decide)
  rw [p]
  have left : (eu 7)^32 < 2*15*(1732050/1000000)*30 := by decide +kernel
  have right : 2*17*(1732051/1000000)*30 < (el 8)^32 := by decide +kernel
  have le := (Rat.cast_lt (K:=ℝ)).2 left
  have ri := (Rat.cast_lt (K:=ℝ)).2 right
  push_cast at le ri
  have prev := (exp_interval (cert_all (7 : Fin 121))).2
  have post := (exp_interval (cert_all (8 : Fin 121))).1
  change Real.exp (Real.pi*Real.sqrt ((15:ℝ)/3)) ≤ (eu 7:ℝ)^32 at prev
  change (el 8:ℝ)^32 ≤ Real.exp (Real.pi*Real.sqrt ((17:ℝ)/3)) at post
  have H := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have L : (1732050/1000000:ℝ) ≤ Real.sqrt 3 := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1; rw [H];norm_num
  have U : Real.sqrt 3 ≤ (1732051/1000000:ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1; rw [H];norm_num
  unfold f
  constructor
  · apply (div_lt_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num)))).2
    rw [show 2*((8:ℝ)-1/2)/3=15/3 by norm_num]
    exact (prev.trans_lt le).trans_le (by push_cast;linarith only [L])
  · apply (lt_div_iff₀ (by positivity)).2
    rw [show 2*((8:ℝ)+1/2)/3=17/3 by norm_num]
    exact (LE.le.trans_lt (by push_cast;linarith only [U]) ri).trans_le post
end Alcover


namespace Alcover
open Set Real OMA.S_oeis_a306631

/-- The predecessor of the conjectured range misses by exactly one. -/
theorem ninth : a (Fintype.card (Nat.Partition 9)) = 8 := by
  obtain ⟨lo, hi⟩ := endpoint
  let m := Fintype.card (Nat.Partition 9)
  have edgeL : edge ≤ (8:ℝ)-1/2 := by
    unfold edge
    apply (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    nlinarith [Real.pi_gt_three,sq_nonneg (Real.pi-3)]
  have le : (8:ℝ)-1/2 ≤ 8+1/2 := by norm_num
  have image := intermediate_value_Icc le (continuous_f.mono (fun x hx=>edgeL.trans hx.1))
  obtain ⟨z,hz,hzm⟩ := image (show (m:ℝ)∈Icc (f (8-1/2)) (f (8+1/2)) from ⟨lo.le,hi.le⟩)
  have strict : z < 8+1/2 := lt_of_le_of_ne hz.2 (fun h=>by rw [←h,hzm] at hi;exact hi.false)
  let A := {x:ℝ | edge≤x ∧ (m:ℝ)≤f x}
  have mem : z∈A := ⟨edgeL.trans hz.1,hzm.ge⟩
  have lub : (8:ℝ)-1/2 ≤ sInf A := by
    apply le_csInf ⟨_,mem⟩
    intro x hx
    by_contra! b
    exact (not_lt_of_ge hx.2) ((mono_f hx.1 edgeL b).trans lo)
  have ub := (csInf_le (show BddBelow A from ⟨edge,fun _ h=>h.1⟩) mem).trans_lt strict
  apply round_eq_iff.mpr
  exact_mod_cast (show sInf A∈Ico ((8:ℝ)-1/2) (8+1/2) from ⟨lub,ub⟩)
end Alcover


namespace Alcover
open OMA.S_oeis_a306631 Real Filter Topology Set
noncomputable section

def center (n : ℕ) : ℝ := n-1/24
def phase (n : ℕ) : ℝ := C*Real.sqrt (center n)
def inverseAt (m : ℕ) : ℝ := sInf {x : ℝ | 6/Real.pi^2 ≤ x ∧ (m:ℝ)≤f x}

/-- Banerjee–Paule–Radu–Zeng, equations (3.2) and (3.3), written as a relative bound. -/
def forwardExpansion : Prop := ∀ n : ℕ, 35≤n →
  |(Fintype.card (Nat.Partition n):ℝ) / f (center n) - (1-1/phase n)| <
    5*Real.exp (-phase n/2)

theorem center_top : Tendsto center atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
theorem phase_top : Tendsto phase atTop atTop :=
  (Real.tendsto_sqrt_atTop.comp center_top).const_mul_atTop cpos

private def profile (b s : ℝ) : ℝ :=
   Real.exp ((C*b*s)/(Real.sqrt (1+b*s^2)+1))/(1+b*s^2)

private theorem profile_deriv (b : ℝ) : HasDerivAt (profile b) (C*b/2) 0 := by
  have sq : HasDerivAt (fun s:ℝ => 1+b*s^2) 0 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).pow 2).const_mul b).const_add 1
  have rt := (sq.sqrt (by norm_num)).add_const 1
  have num := (hasDerivAt_id (0:ℝ)).const_mul (C*b)
  have e := (num.div rt (by norm_num)).exp
  have final := e.div sq (by norm_num)
  norm_num [Pi.div_apply] at final
  rw [show C*b/2=C*b*2/4 by ring]
  exact final

private theorem profile_eq {y : ℝ} (b : ℝ) (hy : 0<y) (hb : 0<y+b) :
    profile b (Real.sqrt y)⁻¹ = f (y+b)/f y := by
  let r := Real.sqrt y
  let h := Real.sqrt (y+b)
  have R : 0<r := Real.sqrt_pos.2 hy
  have H : 0<h := Real.sqrt_pos.2 hb
  have R2 : r^2=y := Real.sq_sqrt hy.le
  have H2 : h^2=y+b := Real.sq_sqrt hb.le
  have den : 1+b*r⁻¹^2=(y+b)/y := by field_simp; nlinarith
  have rt : Real.sqrt (1+b*r⁻¹^2) = h/r := by
    rw [den,Real.sqrt_div hb.le]
  have xexp : C*b*r⁻¹/(h/r+1)=C*h-C*r := by
    have h2 : h/r+1≠0 := (by positivity : 0<h/r+1).ne'
    field_simp [R.ne',h2]
    nlinarith [congrArg (fun a:ℝ=>C*a) H2,congrArg (fun a:ℝ=>C*a) R2]
  change Real.exp (C*b*r⁻¹/(Real.sqrt (1+b*r⁻¹^2)+1))/(1+b*r⁻¹^2)=_
  rw [rt,xexp,den,f_eq,f_eq,Real.exp_sub]
  change _ = (Real.exp (C*h)/(4*(y+b)*Real.sqrt 3))/(Real.exp (C*r)/(4*y*Real.sqrt 3))
  field_simp [(Real.exp_pos (C*r)).ne',hy.ne',hb.ne',
    (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<3)).ne']

theorem translate_limit (b : ℝ) :
    Tendsto (fun n:ℕ => phase n*(f (center n+b)/f (center n)-1)) atTop (𝓝 (C^2*b/2)) := by
  let s := fun n:ℕ => (Real.sqrt (center n))⁻¹
  have s0 : Tendsto s atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp center_top),?_⟩
    filter_upwards [center_top.eventually_gt_atTop 0] with n hn using inv_ne_zero (Real.sqrt_pos.2 hn).ne'
  have deriv := ((profile_deriv b).tendsto_slope.comp s0).const_mul C
  convert deriv.congr' ?_ using 1
  · ring_nf
  filter_upwards [center_top.eventually_gt_atTop 0,center_top.eventually_gt_atTop (-b)] with n hn hn'
  change C*slope (profile b) 0 (s n) = _
  rw [slope_def_field,sub_zero,show profile b 0=1 by simp [profile],
    show profile b (s n) = f (center n+b)/f (center n) from profile_eq b hn (by linarith)]
  simp [phase,s,div_eq_mul_inv,mul_comm,mul_assoc]

theorem partition_limit (h : forwardExpansion) :
    Tendsto (fun n:ℕ => phase n*((Fintype.card (Nat.Partition n):ℝ)/f (center n)-1))
      atTop (𝓝 (-1)) := by
  let B (n : ℕ) := phase n*((Fintype.card (Nat.Partition n):ℝ)/f (center n)-1)
  have decay := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/2) (by norm_num)).comp phase_top).const_mul 5
  norm_num at decay
  have D : Tendsto (fun n:ℕ => 5*(phase n*Real.exp (-phase n/2))) atTop (𝓝 0) := by
    apply decay.congr (fun n => ?_)
    congr 3; ring
  have abs0 : Tendsto (fun n:ℕ => |B n+1|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) _ D
    filter_upwards [eventually_ge_atTop 35,phase_top.eventually_gt_atTop 0] with n hn hp
    have err := h n hn
    have eq : B n+1=phase n*((Fintype.card (Nat.Partition n):ℝ)/f (center n)-(1-1/phase n)) := by
      dsimp [B];field_simp [hp.ne'];ring
    rw [eq,abs_mul,abs_of_pos hp]
    linarith [mul_le_mul_of_nonneg_left err.le hp.le]
  have Z := (tendsto_zero_iff_abs_tendsto_zero _).mpr abs0
  have T := Z.sub_const 1
  norm_num at T
  exact T

private theorem inverse_bracket (hyp : forwardExpansion) {l h : ℝ}
    (hl : C^2*l/2 < -1) (hh : -1 < C^2*h/2) :
    ∀ᶠ n:ℕ in atTop, center n+l ≤ inverseAt (Fintype.card (Nat.Partition n)) ∧
      inverseAt (Fintype.card (Nat.Partition n)) ≤ center n+h := by
  have low := (translate_limit l).eventually_lt (partition_limit hyp) hl
  have high := (partition_limit hyp).eventually_lt (translate_limit h) hh
  filter_upwards [low,high,center_top.eventually_ge_atTop (edge-l),
    center_top.eventually_ge_atTop (edge-h),center_top.eventually_gt_atTop 0,
    phase_top.eventually_gt_atTop 0] with n L H EL EH hy hp
  have fy : 0<f (center n) := by rw [f_eq];positivity
  simp only [mul_lt_mul_iff_right₀ hp,sub_lt_sub_iff_right,div_lt_div_iff_of_pos_right fy] at L H
  let A := {x:ℝ | edge≤x ∧ (Fintype.card (Nat.Partition n):ℝ)≤f x}
  have m : center n+h∈A := ⟨by linarith,H.le⟩
  constructor
  · apply le_csInf (s:=A) ⟨_,m⟩
    intro x hx
    by_contra! hc
    have V:= mono_f hx.1 (show edge≤center n+l by linarith) hc
    exact (V.trans L).not_ge hx.2
  · exact csInf_le (show BddBelow A from ⟨edge,fun _ hv=>hv.1⟩) m

theorem displacement (h : forwardExpansion) :
    Tendsto (fun n:ℕ => inverseAt (Fintype.card (Nat.Partition n))-(n:ℝ)) atTop
      (𝓝 (-1/24 - 3/Real.pi^2)) := by
  let k : ℝ := -2/C^2
  have c2 : 0<C^2 := sq_pos_of_pos cpos
  have balance : C^2*k/2= -1 := by dsimp [k];field_simp [cpos.ne']
  have kl : C^2*(k-1)/2 < -1 := by nlinarith
  have kh : -1 < C^2*(k+1)/2 := by nlinarith
  have ck : 3/Real.pi^2 = -k := by
    dsimp [k];rw [c_sq];field_simp
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hab,hb⟩ := exists_between ha
    have side : C^2*(b+1/24)/2 < -1 := by
      rw [ck] at hb
      nlinarith [mul_pos c2 (show 0<k-(b+1/24) by linarith)]
    filter_upwards [inverse_bracket h side kh] with n hn
    dsimp [center] at hn; linarith [hn.1]
  · intro a ha
    obtain ⟨b,hb,hab⟩ := exists_between ha
    have side : -1 < C^2*(b+1/24)/2 := by
      rw [ck] at hb
      nlinarith [mul_pos c2 (show 0<(b+1/24)-k by linarith)]
    filter_upwards [inverse_bracket h kl side] with n hn
    dsimp [center] at hn;linarith [hn.2]
end
end Alcover

#print axioms Alcover.ninth
#print axioms Alcover.displacement
