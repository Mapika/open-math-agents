import Mathlib
/-!
STATUS: PARTIAL. Conditional finite calculation for Kotěšovec's A261280 constant.
The degree-36 coefficients come from the exact rational polynomial in certificate.md
and verify.py. Gamma(5/3) is bounded by Euler-integral quadrature as in
GammaCertificate.lean, with its two final rational endpoints sharpened.
The final theorem assumes a real absolute error at most 10⁻⁹ from the displayed
finite Gamma sum. It proves the decimal conclusion at that precision.
-/
namespace BellInverseQuadrature
open Real Finset MeasureTheory Set
noncomputable section
def integrand (x : ℝ) := exp (-x) * x^((2:ℝ)/3)
def poly (k : ℕ) (x : ℝ) := ∑ j ∈ range k, (-x)^j/(j.factorial:ℝ)
def moment (k : ℕ) : ℚ := ∑ j ∈ range k, (-64:ℚ)^j * 1024 /
    ((j.factorial:ℚ)*((j:ℚ)+5/3))

theorem tail : (∫ x in Ioi (64:ℝ), integrand x) ≤ 1/1000000000 := by
  have hi := Real.GammaIntegral_convergent (by norm_num : (0:ℝ)<5/3)
  norm_num at hi
  have hb : IntegrableOn integrand (Ioi 64) := hi.mono_set (Ioi_subset_Ioi (by norm_num))
  have g : IntegrableOn (fun x : ℝ => 2*exp ((-1/2)*x)) (Ioi 64) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ)<0) _).const_mul _
  have h := setIntegral_mono_on hb g measurableSet_Ioi (fun x hx => by
    change 64 < x at hx
    have le : x^((2:ℝ)/3) ≤ x := by
      simpa using rpow_le_rpow_of_exponent_le (by linarith : 1≤x) (by norm_num : (2:ℝ)/3 ≤ 1)
    have e := add_one_le_exp (x/2)
    unfold integrand
    calc
      _ ≤ exp (-x)*(2*exp (x/2)) := by gcongr; linarith
      _ = 2*exp ((-1/2)*x) := by rw [mul_left_comm,←Real.exp_add]; congr 2; ring)
  rw [MeasureTheory.integral_const_mul,integral_exp_mul_Ioi (by norm_num)] at h
  norm_num at h
  have E : (2:ℝ)^32 ≤ exp 32 := by
    rw [show (32:ℝ) = (32:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
  rw [Real.exp_neg] at h
  apply h.trans
  have e0 := Real.exp_pos 32
  field_simp
  norm_num at E
  linarith

theorem poly_error {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 64) :
    |exp (-x)-poly 230 x| ≤ 2*64^230/((230:ℕ).factorial:ℝ) := by
  have h := Complex.exp_bound' (n:=230) (x:=((-x:ℝ):ℂ)) (by
    rw [Complex.norm_real, Real.norm_eq_abs,abs_neg,abs_of_nonneg hx]
    norm_num; linarith)
  have h' : |exp (-x)-poly 230 x| ≤ x^230/((230:ℕ).factorial:ℝ)*2 := by
    rw [←Real.norm_eq_abs, ← Complex.norm_real]
    convert h using 1
    · simp [poly,Complex.ofReal_exp]
    · simp only [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hx]
  calc
    _ ≤ _ := h'
    _ ≤ 64^230/((230:ℕ).factorial:ℝ)*2 := by gcongr
    _ = _ := by ring

theorem moment_integral (k : ℕ) :
    (∫ x : ℝ in 0..64, poly k x*x^((2:ℝ)/3)) = (moment k:ℝ) := by
  have point (x : ℝ) (hx : 0 ≤ x) (j : ℕ) :
      (-x)^j/(j.factorial:ℝ)*x^((2:ℝ)/3) =
      ((-1:ℝ)^j/j.factorial)*x^((j:ℝ)+2/3) := by
    rw [Real.rpow_add_of_nonneg hx (by positivity) (by norm_num), Real.rpow_natCast,
      show -x = (-1:ℝ)*x by ring, mul_pow]; ring
  have h64 (j : ℕ) : (64:ℝ)^((j:ℝ)+2/3+1) = 64^j*1024 := by
    rw [show (j:ℝ)+2/3+1=(j:ℝ)+5/3 by ring,Real.rpow_add (by norm_num),Real.rpow_natCast]
    congr 1
    rw [show (64:ℝ) = (4:ℝ)^ (3:ℕ) by norm_num,← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  calc
    _ = ∫ x : ℝ in 0..64, ∑ j ∈ range k,
        ((-1:ℝ)^j/j.factorial)*x^((j:ℝ)+2/3) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      simp only [poly,sum_mul,point x hx.1]
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (s := range k) (f := fun (j:ℕ) (x:ℝ) => ((-1:ℝ)^j/j.factorial)*x^((j:ℝ)+2/3)) (fun i _ => (Continuous.const_mul
        (Real.continuous_rpow_const (by positivity : 0 ≤ (i:ℝ)+2/3)) _).intervalIntegrable _ _)]
      unfold moment
      push_cast
      apply sum_congr rfl
      intro j _
      rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) j])),
        h64,Real.zero_rpow (by positivity)]
      rw [show (-64:ℝ) = (-1:ℝ)*64 by norm_num, mul_pow]
      have hj : 0 < (j:ℝ)+5/3 := by positivity
      have hf : 0 < (j.factorial:ℝ) := by positivity
      field_simp
      ring
end
end BellInverseQuadrature

open Real Finset MeasureTheory Set
noncomputable section
namespace BellInverseQuadrature
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem numerical : (902745292:ℚ)/10^9 < moment 230 ∧ moment 230 < (902745294:ℚ)/10^9 := by
  decide +kernel

theorem gamma_bound : (902745291:ℝ)/10^9 < Real.Gamma (5/3) ∧ Real.Gamma (5/3) < (902745296:ℝ)/10^9 := by
  have hi := Real.GammaIntegral_convergent (by norm_num : (0:ℝ)<5/3)
  norm_num at hi
  have hi' : IntegrableOn integrand (Ioi 0) := hi
  have hsplit := intervalIntegral.integral_interval_add_Ioi hi' (hi'.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤64)))
  have heq : Real.Gamma (5/3) = ∫ x in Ioi 0, integrand x := by
    rw [Real.Gamma_eq_integral (by norm_num)]
    norm_num [integrand]
  have hp : Continuous (fun x : ℝ => x^((2:ℝ)/3)) := Real.continuous_rpow_const (by norm_num)
  have hc : Continuous integrand := (Real.continuous_exp.comp continuous_neg).mul hp
  have hc' : Continuous (fun x : ℝ => poly 230 x*x^((2:ℝ)/3)) := by
    apply Continuous.mul _ hp
    unfold poly
    fun_prop
  have hdiff := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := (64:ℝ)) (f := fun x => integrand x - poly 230 x*x^((2:ℝ)/3))
    (C := (2*64^230/((230:ℕ).factorial:ℝ))*16) (fun x hx => by
      rw [Set.uIoc_of_le (by norm_num)] at hx
      have hx0 := hx.1.le
      have h64 : (64:ℝ)^((2:ℝ)/3)=16 := by
        rw [show (64:ℝ) = (4:ℝ)^(3:ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
        norm_num
      have hz := Real.rpow_le_rpow hx0 hx.2 (by norm_num : (0:ℝ)≤2/3)
      rw [h64] at hz
      rw [integrand, ← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0 _)]
      exact mul_le_mul (poly_error hx0 hx.2) hz (Real.rpow_nonneg hx0 _) (by positivity))
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _),moment_integral,Real.norm_eq_abs] at hdiff
  have err : (2*64^230/((230:ℕ).factorial:ℝ))*16*|64-0| ≤ 1/10^9 := by norm_num [Nat.factorial]
  have hdiff' := abs_le.mp (hdiff.trans err)
  have ht : 0 ≤ ∫ x in Ioi (64:ℝ), integrand x := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro x hx
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by exact (le_of_lt (lt_trans (by norm_num) hx))) _)
  have hnum : (902745292:ℝ)/10^9 < (moment 230:ℝ) ∧ (moment 230:ℝ) < (902745294:ℝ)/10^9 := by
    have h := And.intro (Rat.cast_lt (K := ℝ) |>.mpr numerical.1) (Rat.cast_lt (K := ℝ) |>.mpr numerical.2)
    push_cast at h
    exact h
  rw [heq]
  constructor <;> linarith [tail, hnum.1, hnum.2, hdiff'.1, hdiff'.2]
end BellInverseQuadrature


namespace BellInverse
noncomputable section
open Finset Real

def coefficients : List ℚ := [
  (1 : ℚ) / 1,
  (1 : ℚ) / 18,
  (-19 : ℚ) / 3240,
  (-247 : ℚ) / 174960,
  (1132231 : ℚ) / 440899200,
  (-62067329 : ℚ) / 39680928000,
  (-875360273 : ℚ) / 4285540224000,
  (3851735112551 : ℚ) / 2699890341120000,
  (-763620848178379 : ℚ) / 855325260066816000,
  (-4671922152209180227 : ℚ) / 3464067303270604800000,
  (21197795742922906882673 : ℚ) / 8105917489653215232000000,
  (13081803799271566408188827 : ℚ) / 11234801640659356311552000000,
  (-98196351817455134612410254029 : ℚ) / 12133585771912104816476160000000,
  (1057415329522987070277063496511 : ℚ) / 567851814125486505411084288000000,
  (266014423100585352002425696149515473 : ℚ) / 8688132756119943532789589606400000000,
  (-494143662361070925434028994570310517293 : ℚ) / 16420570909066693276972324356096000000000,
  (-195905336422404727054817622200764473861787 : ℚ) / 1382359446375583778639885521177804800000000,
  (38739690413845736594685540384608088661978134233 : ℚ) / 137475646942051806785736615081132687360000000000,
  (4964187680262994977237309717764048509913712786359 : ℚ) / 6363158515603540771225523326612427243520000000000,
  (-15985131675468052875141847249591928832578416257832074067 : ℚ) / 5864859572246627493430852594905408066079948800000000000,
  (-9460168094366541185258919815344216665726854013923742017201 : ℚ) / 1942441490328083025824298379432671151485679042560000000000,
  (1243392780966913888689905401051118140978103350152493606402163 : ℚ) / 42004741610069529963477390584985680506955759616000000000000,
  (12008934998540203131881860270563093838192131409471340836125190981 : ℚ) / 382579186584513278907352073448049578057353058582528000000000000,
  (-71991724726156486502441749367113760079541036883352299113409310599093749 : ℚ) / 195608912308795794372540041633253268764944045322660741120000000000000,
  (-12607862008101599110004580893812194100354283475592439637071618821457674897 : ℚ) / 84503050117399783168937297985565412106455827579389440163840000000000000,
  (6985561060875859031416789679177539036896999601317063875807958847609740464959453 : ℚ) / 1330923039349046584910762443272655240676679284375383682580480000000000000000,
  (-24073725123587425517117983504624023730004272997492034261431072491361918755243710463 : ℚ) / 18063287490045260250408867880096476926463891247542707339982274560000000000000000,
  (-3753228907664970674146090233886646210081109349794398886242615613245366675451343534244303 : ℚ) / 43893788600809982408493548948634438931307255731528778836156927180800000000000000000,
  (56387936389364787203095170430635215312974985911730326254398789229442773231416234569418712091 : ℚ) / 685796553099055165150303208773464473862744563549405640536115830272819200000000000000000,
  (217719453102483740260992571753702007320807382469165686279894038318829895170901446804692127102027 : ℚ) / 137686846429887229310945490376826328983212562374149901676866332077850624000000000000000000,
  (-29466036175095505201021390445466327737915665734170049589609719943860363491503036888893906197880524699 : ℚ) / 10632178281315891847391210766898529124083674066531855407487618163051625185280000000000000000000,
  (-3323873566191155875541653656102459102311052527206115169909162700661071179557257541551306727757052934693911 : ℚ) / 100856843176562550064353025334799447271057732195121180395427545894707716507566080000000000000000000,
  (178447720748351356373814658195301310238655242943009735302390249134028126079381574234815445829013909942748382639 : ℚ) / 2033273958439501009297356990749556856984523881053642996771819325237307564792532172800000000000000000000,
  (9768007933955890068792665605525540799712831662784526516643222746264554090022577392212764079541250016871574778353 : ℚ) / 12713312961190143152869790026370913400513759845745936211394322938852217826176464322560000000000000000000,
  (-30197704267402228268358666605369337239633559978010969753946974562996238984865581456751228998297818953548049161318489877 : ℚ) / 10518701759943466210611705734203300572660457655758362715087399853692351516659340969771008000000000000000000000,
  (-1122241931656693020811615762477179913253087493719160610470924225904860526126966837037951386654671560627323336293856043031827 : ℚ) / 56441902788441475070113363079288813865920476407329614554991389352864373086460691320898846720000000000000000000000,
  (197099916069189305080474503953705137383458827828992517698161059393760459104916046389625266293610511752909577234765180950892286271 : ℚ) / 1969790154800728370532630592402562867455558386343570788189453779049622126790000149561472094044160000000000000000000000]

def coefficient (j : ℕ) : ℚ := coefficients.getD j 0

theorem coefficients_length : coefficients.length = 37 := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem coefficient_norm : ∑ j ∈ range 37, |coefficient j| * ((4:ℚ)/15)^j < 2 := by
  decide +kernel

theorem defect_budget : (9:ℚ)*3^43*114*(1+74/37)*(5/37)^38 < 1/10^9 := by norm_num

def rising : ℕ → ℚ
  | 0 => 1
  | j+1 => ((5:ℚ)/3 + j) * rising j

def weighted : ℚ := ∑ j ∈ range 37, coefficient j / rising j

def approx : ℝ := Real.exp 1 * Real.sqrt (2 * Real.pi) *
  ∑ j ∈ range 37, (coefficient j : ℝ) / Real.Gamma ((5:ℝ)/3 + j)

theorem gamma_rising (j : ℕ) :
    Real.Gamma ((5:ℝ)/3 + j) = (rising j : ℝ) * Real.Gamma (5/3) := by
  induction j with
  | zero => simp [rising]
  | succ j ih =>
    rw [Nat.cast_succ,← add_assoc,Real.Gamma_add_one (by positivity),ih]
    simp only [rising,Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast]
    ring

theorem approx_eq : approx = exp 1 * sqrt (2 * π) * (weighted:ℝ) / Real.Gamma (5/3) := by
  have inner (j:ℕ) : (coefficient j : ℝ) / Gamma (5/3 + j) =
      ((coefficient j / rising j : ℚ) : ℝ) / Gamma (5/3) := by
    rw [gamma_rising,Rat.cast_div]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  unfold approx
  simp_rw [inner]
  rw [← Finset.sum_div]
  unfold weighted
  push_cast
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem qinterval : (1031957385093 : ℚ)/10^12 < weighted ∧
    weighted < (1031957385094 : ℚ)/10^12 := by decide +kernel

theorem approx_interval : (7.788986301 : ℝ) < approx ∧ approx < 7.788986499 := by
  have low : (1.031957385093 : ℝ) < weighted := by
    have q := (Rat.cast_lt (K := ℝ)).mpr qinterval.1
    push_cast at q
    linarith
  have high : (weighted : ℝ) < 1.031957385094 := by
    have q := (Rat.cast_lt (K := ℝ)).mpr qinterval.2
    push_cast at q
    linarith
  obtain ⟨gl,gu⟩ := BellInverseQuadrature.gamma_bound
  have gs : 0 < Gamma (5/3) := lt_trans (by norm_num) gl
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 2*π by positivity)
  have sn := Real.sqrt_nonneg (2*π)
  have sl : (2.5066282746 : ℝ) < sqrt (2*π) := by nlinarith [Real.pi_gt_d20]
  have su : sqrt (2*π) < (2.5066282747 : ℝ) := by nlinarith [Real.pi_lt_d20]
  have boundl : (2.7182818283:ℝ) * 2.5066282746 * 1.031957385093 <
      exp 1 * sqrt (2*π) * (weighted:ℝ) := by
    gcongr
    exact Real.exp_one_gt_d9
  have boundu : exp 1 * sqrt (2*π) * (weighted:ℝ) <
      (2.7182818286:ℝ) * 2.5066282747 * 1.031957385094 := by
    gcongr
    exact Real.exp_one_lt_d9
  rw [approx_eq,lt_div_iff₀ gs,div_lt_iff₀ gs]
  constructor <;> linarith

/-- A uniform contour error of size 10⁻⁹ yields the registered numeric interval. -/
theorem certified_interval (c : ℝ) (hc : |c-approx| ≤ 1/10^9) :
    (7.7889863 : ℝ) < c ∧ c < 7.7889865 := by
  obtain ⟨lo,hi⟩ := abs_le.mp hc
  constructor <;> linarith [approx_interval.1, approx_interval.2]

theorem registered_interval (c : ℝ) (hc : |c-approx| ≤ 1/10^9) :
    (7.7889 : ℝ) ≤ c ∧ c < 7.789 := by
  obtain ⟨lo,hi⟩ := certified_interval c hc
  constructor <;> linarith

theorem companion_interval (c : ℝ) (hc : |c-approx| ≤ 1/10^9) :
    (2.86540792 : ℝ) < c / exp 1 ∧ c / exp 1 < 2.86540801 := by
  obtain ⟨lo,hi⟩ := certified_interval c hc
  rw [lt_div_iff₀ (exp_pos _),div_lt_iff₀ (exp_pos _)]
  constructor <;> linarith [Real.exp_one_gt_d9,Real.exp_one_lt_d9]

#print axioms approx_interval
#print axioms registered_interval
end
end BellInverse
