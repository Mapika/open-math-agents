import OMAStatements.S_oeis_a225128
import OMAStatements.S_oeis_a225130

/-!
# An elementary explicit bound for the two Kimberling prime streams

The checked proof follows the finite character-convolution argument for Mertens' first
theorem in progressions. Its only prime-distribution estimate is Mathlib's elementary
ordinary Chebyshev bound. Bennett, Martin, O'Bryant and Rechnitzer, Theorem 1.2,
already imply a stronger numerical statement.

The small factorial inequalities also appear in Steven Enamakel and Medulla's accepted
Erdős 238 small-c1 proof, OMA #2570 (commit daab8c34e03114acccc093adb08c489e1012cb87).
-/

namespace KimberlingGrowth
open Finset

def primes (m x : ℕ) := (range (x+1)).filter (fun p => Nat.Prime p ∧ p % m = m-1)

end KimberlingGrowth

namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction

/-- Real nonprincipal character for the minus-one stream. Parameter 6 uses conductor 3. -/
def char (m d : ℕ) : ℝ :=
  let c := if m = 6 then 3 else 4
  if d%c = 1 then 1 else if d%c = c-1 then -1 else 0

noncomputable def H (m t : ℕ) : ℝ := ∑ j ∈ Ioc 0 t, char m j / j
noncomputable def S (m t : ℕ) : ℝ := ∑ j ∈ Ioc 0 t, char m j * (Real.log j / j)
noncomputable def D (m t : ℕ) : ℝ := ∑ j ∈ Ioc 0 t, char m j * (Λ j / j)
noncomputable def A (t : ℕ) : ℝ := ∑ j ∈ Ioc 0 t, Λ j / j

end KimberlingGrowth

namespace KimberlingGrowth
open Finset

private def state (m i : ℕ) : ℝ :=
  if m=6 then (if i%3=1 then 1 else 0)
  else if i%4=1 ∨ i%4=2 then 1 else 0

private theorem state_range (m i : ℕ) : state m i=0 ∨ state m i=1 := by
  unfold state
  split_ifs <;> simp

private theorem transit (m i : ℕ) : char m (i+1) = state m (i+1) - state m i := by
  by_cases h : m=6
  · simp only [char,state,if_pos h]
    split_ifs <;> norm_num <;> omega
  · simp only [char,state,if_neg h]
    split_ifs <;> norm_num <;> omega

theorem char_mul (m a b : ℕ) : char m (a*b) = char m a * char m b := by
  by_cases h : m=6
  · simp only [char, if_pos h, Nat.mul_mod a b 3]
    have := Nat.mod_lt a (by decide : 0<3)
    have := Nat.mod_lt b (by decide : 0<3)
    interval_cases a%3 <;> interval_cases b%3 <;> norm_num
  · simp only [char, if_neg h, Nat.mul_mod a b 4]
    have := Nat.mod_lt a (by decide : 0<4)
    have := Nat.mod_lt b (by decide : 0<4)
    interval_cases a%4 <;> interval_cases b%4 <;> norm_num

theorem char_abs (m j : ℕ) : |char m j| ≤ 1 := by
  by_cases h : m=6 <;> simp only [char,h,if_false,if_true] <;> split_ifs <;> norm_num

private theorem weight_bounds (m s t : ℕ) (w : ℕ → ℝ)
    (hw : ∀ j, s < j → 0 ≤ w j) (down : ∀ j, s < j → w (j+1) ≤ w j) :
    -state m s * w (s+1) ≤ ∑ j ∈ Ioc s t, char m j*w j ∧
    ∑ j ∈ Ioc s t, char m j*w j ≤ (1-state m s)*w (s+1) := by
  by_cases hst : s < t
  · rw [← insert_Ioc_add_one_left_eq_Ioc hst, sum_insert (by simp),transit]
    obtain ⟨L,U⟩ := weight_bounds m (s+1) t w (fun j h => hw j (by omega))
      (fun j h => down j (by omega))
    have hw' := down (s+1) (by omega)
    rcases state_range m (s+1) with z|o
    · rw [z] at L U ⊢
      constructor <;> nlinarith
    · rw [o] at L U ⊢
      constructor <;> nlinarith
  · rw [Ioc_eq_empty_of_le (by omega),sum_empty]
    rcases state_range m s with eqs|eqs <;> rw [eqs] <;> have := hw (s+1) (by omega) <;> constructor <;> linarith
termination_by t-s

private theorem difference_sum (f : ℕ → ℝ) {s t : ℕ} (h : s≤t) :
    (∑ j ∈ Ioc 0 t, f j) - ∑ j ∈ Ioc 0 s, f j = ∑ j ∈ Ioc s t, f j := by
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le s) h,sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  ring

theorem H_error (m : ℕ) {s t : ℕ} (hst : s ≤ t) :
    |H m t - H m s| ≤ 1/((s:ℝ)+1) := by
  let w : ℕ → ℝ := fun j => 1/j
  have ⟨lo,hi⟩ := weight_bounds m s t w (fun j _ => by dsimp [w]; positivity)
    (fun j hj => by dsimp [w]; apply one_div_le_one_div_of_le (by exact_mod_cast (show 0<j by omega)); exact_mod_cast Nat.le_succ j)
  have interval : H m t - H m s = ∑ j ∈ Ioc s t, char m j*w j := by
    rw [H,H,difference_sum _ hst]
    simp only [w,div_eq_mul_inv, one_mul]
  rw [interval,abs_le]
  have : (0:ℝ) ≤ 1/((s:ℝ)+1) := by positivity
  rcases state_range m s with eqs|eqs <;> rw [eqs] at lo hi <;> dsimp [w] at lo hi ⊢ <;> push_cast at lo hi <;> constructor <;> linarith

theorem H_lower (m t : ℕ) (ht : 3≤t) : 1/2 ≤ H m t := by
  let w : ℕ → ℝ := fun j => 1/j
  have ⟨lo,_⟩ := weight_bounds m 3 t w (fun j _ => by dsimp [w]; positivity)
    (fun j hj => by dsimp [w]; apply one_div_le_one_div_of_le (by exact_mod_cast (show 0<j by omega)); exact_mod_cast Nat.le_succ j)
  have first : (1/2:ℝ) ≤ H m 3 := by
    rw [H,show Ioc 0 3 = ({1,2,3} : Finset ℕ) by decide]
    by_cases h : m=6 <;> norm_num [char,h]
  have z : state m 3=0 := by simp [state]
  rw [z,neg_zero, zero_mul] at lo
  have eq := difference_sum (fun j => char m j / j) ht
  change H m t - H m 3 = _ at eq
  simp only [w,one_div,←div_eq_mul_inv] at lo
  linarith

theorem S_abs (m t : ℕ) (ht : 2≤t) : |S m t| ≤ 1 := by
  let w : ℕ → ℝ := fun j => Real.log j / j
  have hlog : Real.log (3:ℝ) ≤ 3/2 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ) ≤2^2)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_lt_d9]
  have bounds := weight_bounds m 2 t w (fun j hj => div_nonneg
    (Real.log_nonneg (by exact_mod_cast (by omega : 1≤j))) (Nat.cast_nonneg _))
    (fun j hj => by
      apply Real.log_div_self_antitoneOn
      · exact Real.exp_one_lt_d9.le.trans (le_trans (by norm_num : (2.7182818286:ℝ) ≤ 3) (by exact_mod_cast (show 3≤j by omega)))
      · exact Real.exp_one_lt_d9.le.trans (le_trans (by norm_num : (2.7182818286:ℝ) ≤ 3) (by exact_mod_cast (show 3≤j+1 by omega)))
      · exact_mod_cast Nat.le_succ j)
  have small : |S m 2| ≤ 1/2 := by
    rw [S,show Ioc 0 2 = ({1,2} : Finset ℕ) by decide]
    by_cases h : m=6 <;> norm_num [char,h,abs_of_nonneg (by positivity : 0≤Real.log 2 / 2)]
    linarith [Real.log_two_lt_d9]
  have eq := difference_sum (fun j => char m j*w j) ht
  change S m t - S m 2 = _ at eq
  rcases bounds with ⟨L,U⟩
  rcases state_range m 2 with eqs|eqs <;> rw [eqs] at L U <;>
    norm_num only [w,Nat.cast_ofNat] at L U <;> rw [abs_le] at small ⊢ <;>
    constructor <;> linarith

end KimberlingGrowth

/-! Ordinary Chebyshev and finite Mertens estimates. The elementary log-factorial
inequalities also occur in the accepted Erdos238 small-c1 Lean proof. -/
namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction
open Real

theorem psi_bound (t : ℕ) (ht : 16^4≤t) : Chebyshev.psi t ≤ 2*t := by
  have h1 : (1:ℝ)≤t := by exact_mod_cast (by omega : 1≤t)
  have hpos : (0:ℝ)<t := by linarith
  let u := Real.sqrt (Real.sqrt t)
  have hu : 0<u := Real.sqrt_pos.2 (Real.sqrt_pos.2 hpos)
  have hu4 : u^4=(t:ℝ) := by
    dsimp [u]
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hpos.le]
  have u16 : (16:ℝ)≤u := by
    by_contra! h
    have := pow_lt_pow_left₀ h hu.le (by decide : (4:ℕ)≠0)
    rw [hu4] at this
    exact (not_lt_of_ge (by exact_mod_cast ht)) this
  have hlog : Real.log t ≤ 4*u := by
    rw [←hu4,Real.log_pow]
    have := Real.log_le_sub_one_of_pos hu
    norm_num; linarith
  have log4 : Real.log (4:ℝ) ≤ 3/2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  refine (Chebyshev.psi_le h1).trans ?_
  have su : Real.sqrt t = u^2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  rw [su,←hu4] at *
  have z1 := mul_le_mul_of_nonneg_right log4 (pow_nonneg hu.le 4)
  have z2 := mul_le_mul_of_nonneg_left hlog (show 0≤ 2*u^2 by positivity)
  have z3 := mul_nonneg (sub_nonneg.mpr u16) (pow_nonneg hu.le 3)
  nlinarith only [z1,z2,z3]

private theorem log_fact (t : ℕ) : (∑ j ∈ Ioc 0 t, Real.log j) = Real.log t.factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_Ioc_succ_top (by omega : 0≤t),ih,Nat.factorial_succ,Nat.cast_mul,Real.log_mul] <;>
      first | positivity | ring

private theorem factorial_sum (t : ℕ) :
    Real.log t.factorial = ∑ d ∈ Ioc 0 t, Λ d * (t / d : ℕ) := by
  rw [← log_fact]
  simpa only [ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log_apply] using
    ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum (ArithmeticFunction.vonMangoldt) t

theorem ordinary_bounds (t : ℕ) (ht : 16^4 ≤ t) :
    Real.log t - 1 ≤ A t ∧ A t ≤ Real.log t + 2 := by
  have htpos : 0 < t := by omega
  have htr : (0:ℝ)<t := by positivity
  have p := psi_bound t ht
  rw [Chebyshev.psi,Nat.floor_natCast] at p
  have blo : Real.log t.factorial ≤ A t * t := by
    rw [factorial_sum,A,sum_mul]
    apply sum_le_sum
    intro d hd
    have hd0 : (0:ℝ)<d := by exact_mod_cast (mem_Ioc.mp hd).1
    have fl : ((t/d:ℕ):ℝ) ≤ t/d := (le_div_iff₀ hd0).mpr (by exact_mod_cast Nat.div_mul_le_self t d)
    calc _ ≤ Λ d * ((t:ℝ)/d) := mul_le_mul_of_nonneg_left fl ArithmeticFunction.vonMangoldt_nonneg
         _ = _ := by ring
  have bup : A t * t ≤ Real.log t.factorial + ∑ d ∈ Ioc 0 t, Λ d := by
    rw [factorial_sum,A,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    have hd0 : 0<d := (mem_Ioc.mp hd).1
    have hdr : (0:ℝ)<d := by positivity
    have hfloor : (t:ℝ)/d ≤ ((t/d:ℕ):ℝ)+1 := by
      apply (div_le_iff₀ hdr).mpr
      rw [add_mul,one_mul]
      exact_mod_cast (Nat.lt_div_mul_add (a:=t) hd0).le
    have zz := mul_le_mul_of_nonneg_left hfloor (ArithmeticFunction.vonMangoldt_nonneg (n:=d))
    linarith only [show Λ d / d * (t:ℝ) = Λ d * ((t:ℝ)/d) by ring,zz]
  have fup : Real.log t.factorial ≤ t * Real.log t := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow t)
  have flo : t * Real.log t - t ≤ Real.log t.factorial := by
    have z := Real.pow_div_factorial_le_exp (t:ℝ) htr.le t
    have hh := Real.log_le_log (by positivity) z
    rw [Real.log_exp, Real.log_div (by positivity) (by positivity),Real.log_pow] at hh
    linarith
  constructor
  · exact le_of_mul_le_mul_right (by linarith) htr
  · exact le_of_mul_le_mul_right (by linarith) htr

end KimberlingGrowth

namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction

private theorem convolution (m t : ℕ) :
    S m t = ∑ d ∈ Ioc 0 t, (char m d * (Λ d / d)) * H m (t/d) := by
  let F : ArithmeticFunction ℝ := ⟨fun d => char m d*(Λ d/d),by simp⟩
  let G : ArithmeticFunction ℝ := ⟨fun j => char m j/j,by simp⟩
  change _ = ∑ d ∈ Ioc 0 t, F d * ∑ j ∈ Ioc 0 (t/d), G j
  rw [←ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  apply sum_congr rfl
  intro j _
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => F a * G b)]
  rw [show char m j*(Real.log j/j) = (char m j/j) * (∑ d ∈ j.divisors, Λ d) by
    rw [ArithmeticFunction.vonMangoldt_sum]; ring, mul_sum]
  apply sum_congr rfl
  intro d hd
  have fac : d*(j/d)=j := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  change char m j / j * Λ d = (char m d*(Λ d/d)) * (char m (j/d)/(j/d:ℕ))
  rw [←fac, char_mul, Nat.cast_mul]
  simp only [fac]
  field_simp

theorem twisted_bounds (m t X : ℕ) (ht : 16^4≤t) (hX : t≤X) : |D m t| ≤ 6 := by
  have htpos : 0<t := by omega
  have htr : (0:ℝ)<t := by positivity
  have heq : D m t * H m X - S m t =
      ∑ d ∈ Ioc 0 t, char m d * (Λ d / d) * (H m X - H m (t/d)) := by
    rw [D,convolution,sum_mul,←sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have err : |D m t * H m X - S m t| ≤ 2 := by
    rw [heq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ d ∈ Ioc 0 t, Λ d / t := by
             apply sum_le_sum
             intro d hd
             have hd0 := (mem_Ioc.mp hd).1
             have hdr : (0:ℝ)<d := by positivity
             have err := H_error m (s:=t/d) (t:=X) ((Nat.div_le_self t d).trans hX)
             have rat : (1:ℝ)/((t/d:ℕ)+1:ℝ) ≤ (d:ℝ)/t := by
               apply (div_le_div_iff₀ (by positivity) htr).mpr
               have hh : (t:ℝ) ≤ ((t/d:ℕ):ℝ)*d + d := by exact_mod_cast (Nat.lt_div_mul_add (a:=t) hd0).le
               linarith
             rw [abs_mul,abs_mul,abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hdr.le)]
             calc _ ≤ (1*(Λ d / d))*((d:ℝ)/t) := by
                       gcongr
                       · exact char_abs m d
                       · exact err.trans rat
                  _ = _ := by field_simp
         _ ≤ 2 := by
             rw [←sum_div,div_le_iff₀ htr]
             simpa only [Chebyshev.psi,Nat.floor_natCast] using psi_bound t ht
  have mulbound : |D m t*H m X| ≤ 3 := by
    simpa only [sub_add_cancel] using (abs_add_le (D m t*H m X - S m t) (S m t)).trans
      (show |D m t*H m X - S m t| + |S m t| ≤ 3 by linarith [S_abs m t (by omega)])
  have hs := H_lower m X (by omega)
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ H m X)] at mulbound
  nlinarith [mul_nonneg (abs_nonneg (D m t)) (sub_nonneg.mpr hs)]

end KimberlingGrowth

/-! A finite bound on the von Mangoldt mass of a progression interval.
Powers of one prime double between successive values. The two exceptional
possible bases are 2 and 3, including the conductor-three character at 2. -/
namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction

/-- A finite set of positive integers separated by a factor of two has
reciprocal mass at most twice the reciprocal of its lower bound. -/
theorem reciprocal_doubling (s : Finset ℕ) (Y : ℕ) (hY : 0 < Y)
    (lo : ∀ d∈s, Y≤d) (sep : ∀ a∈s, ∀ b∈s, a<b → 2*a≤b) :
    (∑ d∈s, (1:ℝ)/d) ≤ 2/Y := by
  induction s using Finset.strongInductionOn generalizing Y with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|ns
    · simp [le_of_lt (show (0:ℝ)<2/Y by positivity)]
    let a := s.min' ns
    have ha : a∈s := s.min'_mem ns
    have pos : 0 < a := hY.trans_le (lo _ ha)
    have er : ∀ b∈s.erase a, 2*a≤b := by
      intro b hb
      obtain ⟨ne,bs⟩ := mem_erase.mp hb
      exact sep a ha b bs (lt_of_le_of_ne (s.min'_le _ bs) ne.symm)
    have tail := ih (s.erase a) (erase_ssubset ha) (2*a) (by omega) er
      (fun _ hx _ hy => sep _ (mem_of_mem_erase hx) _ (mem_of_mem_erase hy))
    rw [←s.add_sum_erase (fun d : ℕ => (1:ℝ)/d) ha]
    have positive : (0:ℝ)<a := by exact_mod_cast pos
    calc
      _ ≤ 1/(a:ℝ) + 2/(2*a:ℕ) := add_le_add_right tail _
      _ = 2/(a:ℝ) := by push_cast; field_simp; ring
      _ ≤ 2/(Y:ℝ) := by gcongr; exact_mod_cast lo a ha

private theorem pow_separated {p i j : ℕ} (hp : 2≤p) (hlt : p^i<p^j) : 2*p^i≤p^j := by
  have hij : i<j := by
    by_contra! h
    exact hlt.not_ge (Nat.pow_le_pow_right (by omega) h)
  calc 2*p^i ≤ p*p^i := Nat.mul_le_mul_right _ hp
       _ = p^(i+1) := by rw [pow_succ']; 
       _ ≤ p^j := Nat.pow_le_pow_right (by omega) hij

private theorem base_support {m Y X d : ℕ} (hm : m=4 ∨ m=6) (hy : 0<Y)
    (h : d∈Ioc Y X) (hd : IsPrimePow d) (hc : char m d≠1) :
    d.minFac∈insert 2 (insert 3 (primes m X)) := by
  obtain ⟨lo,hi⟩ := mem_Ioc.mp h
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have small : p≤X := (Nat.minFac_le (by omega : 0<d)).trans hi
  have eqn : p^(d.factorization p)=d := hd.minFac_pow_factorization_eq
  by_cases two : p=2
  · exact mem_insert.mpr (.inl two)
  by_cases three : p=3
  · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl three)))
  refine mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_range.mpr (by omega : p<X+1), hp, ?_⟩))))
  have odd := hp.eq_two_or_odd.resolve_left two
  rcases hm with rfl|rfl
  · change p%4=3
    have one : p%4≠1 := by
      intro a
      apply hc
      have e : d%4=1 := by rw [←eqn,Nat.pow_mod,a,one_pow]; decide
      simp [char,e]
    omega
  · change p%6=5
    have nz : p%3≠0 := by
      intro h
      have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
      omega
    have one : p%3≠1 := by
      intro a
      apply hc
      have e : d%3=1 := by rw [←eqn,Nat.pow_mod,a,one_pow]; decide
      simp [char,e]
    omega

/-- All prime-power contributions are grouped by their actual prime base.
The extra two bases cover the ramified primes and the unwanted prime 2
in the progression 5 modulo 6. -/
theorem mass_upper (m Y X : ℕ) (hm : m=4 ∨ m=6) (hy : 0<Y) (hxy : Y≤X) :
    (∑ d ∈ Ioc Y X, (1-char m d)*(Λ d / d)) ≤
      4*(((primes m X).card:ℝ)+2)*Real.log X/Y := by
  classical
  let S := (Ioc Y X).filter (fun d=> IsPrimePow d ∧ char m d≠1)
  let B := insert 2 (insert 3 (primes m X))
  let w (d : ℕ) := (1-char m d)*(Λ d / d)
  have hx : 0<X := hy.trans_le hxy
  have lx : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hx)
  have selected : ∑ d∈S, w d = ∑ d∈Ioc Y X, w d := by
    refine sum_subset_zero_on_sdiff (filter_subset _ _) ?_ (fun _ _ => rfl)
    intro d hd
    obtain ⟨mem,neg⟩ := mem_sdiff.mp hd
    by_cases pp : IsPrimePow d
    · have e : char m d=1 := by
        by_contra n
        exact neg (mem_filter.mpr ⟨mem,pp,n⟩)
      simp [w,e]
    · simp [w,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr pp]
  have maps (d) (h : d∈S) : d.minFac∈B := by
    obtain ⟨hi,pp,c⟩ := mem_filter.mp h
    exact base_support hm hy hi pp c
  have fiber (p : ℕ) : (∑ d∈S.filter (fun d=>d.minFac=p), w d) ≤ 4*Real.log X/Y := by
    let F := S.filter (fun d=>d.minFac=p)
    have desc {d} (h : d∈F) : Y<d ∧ d≤X ∧ IsPrimePow d ∧ d.minFac=p := by
      obtain ⟨hs,base⟩ := mem_filter.mp h
      obtain ⟨hi,pp,-⟩ := mem_filter.mp hs
      exact ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2,pp,base⟩
    have sep : ∀ a∈F, ∀ b∈F, a<b → 2*a≤b := by
      intro a ha b hb h
      obtain ⟨aY,_,pa,ea⟩ := desc ha
      obtain ⟨_,_,pb,eb⟩ := desc hb
      have hp : 2≤p := ea ▸ (Nat.minFac_prime (by omega : a≠1)).two_le
      have ai := pa.minFac_pow_factorization_eq
      have bj := pb.minFac_pow_factorization_eq
      rw [ea] at ai
      rw [eb] at bj
      exact ai ▸ bj ▸ pow_separated hp (show p^(a.factorization p)<p^(b.factorization p) by simpa only [ai,bj])
    have mass := reciprocal_doubling F Y hy (fun d h => (desc h).1.le) sep
    have single (d) (h : d∈F) : w d ≤ (2*Real.log X) * (1/d) := by
      obtain ⟨l,u,pp,_⟩ := desc h
      have dpos : 0<d := by omega
      have lp : Real.log (d.minFac:ℝ) ≤ Real.log X := Real.log_le_log
        (by exact_mod_cast Nat.minFac_pos d) (by exact_mod_cast (Nat.minFac_le dpos).trans u)
      have char_bound : 1-char m d ≤ 2 := by
        unfold char
        by_cases e : m=6 <;> simp only [e,if_true,if_false] <;> split_ifs <;> norm_num
      have den : (0:ℝ) ≤ d := by positivity
      calc
        w d ≤ 2*(Λ d / d) := mul_le_mul_of_nonneg_right char_bound (div_nonneg ArithmeticFunction.vonMangoldt_nonneg den)
        _ ≤ 2*(Real.log X / d) := by rw [ArithmeticFunction.vonMangoldt_apply,if_pos pp]; gcongr
        _ = _ := by ring
    calc
      _ ≤ ∑ d∈F,(2*Real.log X)*(1/d) := sum_le_sum single
      _ = (2*Real.log X)*∑ d∈F,(1/(d:ℝ)) := (mul_sum ..).symm
      _ ≤ (2*Real.log X)*(2/Y) := mul_le_mul_of_nonneg_left mass (by positivity)
      _ = _ := by ring
  have bd : B.card≤(primes m X).card+2 := by
    have h₁ := card_insert_le 2 (insert 3 (primes m X))
    have h₂ := card_insert_le 3 (primes m X)
    dsimp [B];omega
  change (∑ d∈Ioc Y X,w d) ≤ _
  rw [←selected,←sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ _p∈B, (4*Real.log X/(Y:ℝ)) := sum_le_sum (fun p _ => fiber p)
    _ = (B.card:ℝ)*(4*Real.log X/Y) := by simp
    _ ≤ (((primes m X).card:ℝ)+2)*(4*Real.log X/Y) := by gcongr; exact_mod_cast bd
    _ = _ := by ring

end KimberlingGrowth

/-! The prime bound used in both actual Kimberling reciprocal-series limits follows
from elementary finite character sums and ordinary Chebyshev estimates. -/
namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction

private theorem mass_lower (m Y X : ℕ) (hy : 16^4≤Y) (hxy : Y≤X) :
    Real.log X - Real.log Y - 15 ≤ ∑ d ∈ Ioc Y X, (1-char m d)*(Λ d / d) := by
  have z1 := (ordinary_bounds X (hy.trans hxy)).1
  have z2 := (ordinary_bounds Y hy).2
  have z3 := (abs_le.mp (twisted_bounds m X X (hy.trans hxy) le_rfl)).2
  have z4 := (abs_le.mp (twisted_bounds m Y X hy hxy)).1
  have e1 := sum_Ioc_consecutive (fun d : ℕ => Λ d / (d:ℝ)) (Nat.zero_le Y) hxy
  have e2 := sum_Ioc_consecutive (fun d : ℕ => char m d*(Λ d / (d:ℝ))) (Nat.zero_le Y) hxy
  change A Y + _ = A X at e1
  change D m Y + _ = D m X at e2
  simp only [sub_mul,one_mul,sum_sub_distrib]
  linarith only [z1,z2,z3,z4,e1,e2]

private theorem numeric_impossible (y n c L : ℝ) (hn : 0≤n)
    (hy : y=100000*(n+1)) (hc : c≤n) (hl : 16<L)
    (bad : L-15 ≤ 4*(c+2)*(2*L)/y) : False := by
  have hy0 : 0<y := by linarith
  have z := (le_div_iff₀ hy0).mp bad
  have a := mul_le_mul_of_nonneg_right hc (by linarith : 0≤8*L)
  have g1 := mul_nonneg hn (by linarith : 0 ≤ L - 16)
  rw [hy] at z
  nlinarith only [z,a,g1,hn,hl]

theorem elementary_growth (m : ℕ) (hm : m=4 ∨ m=6) (n : ℕ) (hn : 600≤n) :
    (Nat.nth (fun p => Nat.Prime p ∧ p%m=m-1) n : ℝ) ≤ 10^10*((n:ℝ)+1)^2 := by
  let Y : ℕ := 100000*(n+1)
  let X : ℕ := Y^2
  have hy : 16^4≤Y := by dsimp [Y]; omega
  have yp : 0<Y := by omega
  have hxy : Y≤X := by dsimp [X]; nlinarith
  have ep : (X:ℝ) = (Y:ℝ)^2 := by simp [X]
  have logX : Real.log X = 2*Real.log Y := by rw [ep,Real.log_pow];norm_num
  have hl3 : 1 < Real.log (3:ℝ) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (Real.exp_one_lt_d9.trans (by norm_num))
  have ly : 16 < Real.log (Y:ℝ) := by
    have z := Real.log_le_log (by positivity : (0:ℝ)<3^16)
      (show (3:ℝ)^16 ≤ Y by exact_mod_cast (by dsimp [Y]; omega : 3^16 ≤ Y))
    rw [Real.log_pow] at z
    norm_num at z
    linarith
  have enough : n < (primes m X).card := by
    by_contra! hc
    have bad := (mass_lower m Y X hy hxy).trans (mass_upper m Y X hm yp hxy)
    rw [logX] at bad
    apply numeric_impossible (Y:ℝ) (n:ℝ) ((primes m X).card:ℝ) (Real.log Y) (Nat.cast_nonneg _)
      (by norm_num [Y]) (by exact_mod_cast hc) ly
    linarith only [bad]
  have low := Nat.nth_lt_of_lt_count (p := fun p => Nat.Prime p ∧ p%m=m-1)
    (by simpa only [Nat.count_eq_card_filter_range,primes] using enough : n < Nat.count (fun p => Nat.Prime p ∧ p%m=m-1) (X+1))
  have e : (X:ℝ)=10^10*((n:ℝ)+1)^2 := by rw [ep]; push_cast [Y]; ring
  rw [←e]
  exact_mod_cast Nat.le_of_lt_succ low

theorem growth4_unconditional (n : ℕ) (hn : 600≤n) :
    (OMA.S_oeis_a225128.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2 := elementary_growth 4 (Or.inl rfl) n hn

theorem growth6_unconditional (n : ℕ) (hn : 600≤n) :
    (OMA.S_oeis_a225130.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2 := elementary_growth 6 (Or.inr rfl) n hn

end KimberlingGrowth
