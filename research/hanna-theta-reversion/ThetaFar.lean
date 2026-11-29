import Mathlib

/-!
# A holomorphic inverse for the far region in OEIS A393880

For every |x|<0.367 with |1-2(x+x²)|>0.78, this file constructs a holomorphic
q with |q|<0.51 satisfying Hanna's reverted Jacobi theta equation. It proves
uniqueness in the closed q-disk, including the closed x-region boundaries.
The estimates use a rational dyadic cover evaluated by the kernel, uniform
bounds for the lacunary tail and the Banach contraction principle.
-/

namespace HannaCover

private abbrev Pt := ℚ × ℚ
private def add (a b : Pt) : Pt := (a.1+b.1,a.2+b.2)
private def mul (a b : Pt) : Pt := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
private def nrm (a : Pt) := a.1^2+a.2^2
private def val (a : Pt) : ℂ := ⟨a.1,a.2⟩
private theorem val_add (a b : Pt) : val (add a b) = val a + val b := by
  apply Complex.ext <;> simp [val,add]
private theorem val_mul (a b : Pt) : val (mul a b) = val a * val b := by
  apply Complex.ext <;> simp [val,mul]
private theorem norm_val (a : Pt) : ‖val a‖^2 = (nrm a : ℝ) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [val,nrm,pow_two]
private def subpoly (a : Pt) := add a (mul a a)
private def invseed (a : Pt) := add a (mul (mul a a) (mul a a))
private def pointW (a : Pt) : Pt := (1-2*a.1,-2*a.2)
private theorem v_z (a : Pt) : val (subpoly a) = val a + (val a)^2 := by
  rw [subpoly,val_add,val_mul,pow_two]
private theorem v_c (a : Pt) : val (invseed a) = val a + (val a)^4 := by
  rw [invseed,val_add,val_mul,val_mul]; ring
private theorem v_w (a : Pt) : val (pointW a) = 1-2*val a := by
  apply Complex.ext <;> simp [pointW,val]

private abbrev r0 : ℚ := 367/1000
private abbrev w0 : ℚ := 78/100
private abbrev z0 : ℚ := 49/100
private abbrev c0 : ℚ := 45/100
private def d (h : ℚ) := 3*h/2
private def e (h : ℚ) := d h*(1+2*r0+d h)
private def f (h : ℚ) := e h*(1+4*z0^3)

private def passes (a : Pt) (h : ℚ) : Prop :=
  (r0+d h)^2 < nrm a ∨
  (2*e h < w0 ∧ nrm (pointW (subpoly a)) < (w0-2*e h)^2) ∨
  ((e h < z0 ∧ nrm (subpoly a) < (z0-e h)^2) ∧
    (f h < c0 ∧ nrm (invseed (subpoly a)) < (c0-f h)^2))
private instance (a : Pt) (h : ℚ) : Decidable (passes a h) := by unfold passes; infer_instance

private def cert : ℕ → Pt → ℚ → Bool
  | 0,a,h => decide (passes a h)
  | n+1,a,h => decide (passes a h) ||
      (cert n (a.1-h/2,a.2-h/2) (h/2) && cert n (a.1-h/2,a.2+h/2) (h/2) &&
       cert n (a.1+h/2,a.2-h/2) (h/2) && cert n (a.1+h/2,a.2+h/2) (h/2))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem certified : cert 8 (0,0) (3/8) = true := by decide +kernel

private def goal (x : ℂ) : Prop :=
  ‖x‖ ≤ (r0 : ℝ) → (w0 : ℝ) ≤ ‖1-2*(x+x^2)‖ →
  ‖x+x^2‖ < (z0 : ℝ) ∧ ‖(x+x^2)+(x+x^2)^4‖ < (c0 : ℝ)

private def inside (x : ℂ) (a : Pt) (h : ℚ) : Prop :=
  |x.re-(a.1 : ℝ)| ≤ (h : ℝ) ∧ |x.im-(a.2 : ℝ)| ≤ (h : ℝ)

private theorem diff_z (x y : ℂ) : ‖(x+x^2)-(y+y^2)‖ ≤ ‖x-y‖*(1+‖x‖+‖y‖) := by
  rw [show (x+x^2)-(y+y^2)=(x-y)*(1+x+y) by ring,norm_mul]
  gcongr
  calc ‖1+x+y‖ ≤ ‖1+x‖+‖y‖ := norm_add_le ..
       _ ≤ 1+‖x‖+‖y‖ := by gcongr; simpa using norm_add_le (1:ℂ) x

private theorem diff_c (x y : ℂ) (s : ℝ) (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) :
    ‖(x+x^4)-(y+y^4)‖ ≤ ‖x-y‖*(1+4*s^3) := by
  have h0 := (norm_nonneg x).trans hx
  rw [show (x+x^4)-(y+y^4)=(x-y)*(1+(x+y)*(x^2+y^2)) by ring,norm_mul]
  gcongr
  calc ‖1+(x+y)*(x^2+y^2)‖ ≤ 1+‖x+y‖*‖x^2+y^2‖ := by
         exact (norm_add_le (1:ℂ) ((x+y)*(x^2+y^2))).trans_eq (by rw [norm_mul,norm_one])
       _ ≤ 1+(s+s)*(s^2+s^2) := by
         gcongr
         · exact (norm_add_le ..).trans (add_le_add hx hy)
         · exact (norm_add_le ..).trans (by simp only [norm_pow]; gcongr)
       _ = _ := by ring

private theorem near (x : ℂ) (a : Pt) (h : ℚ) (hh : 0 ≤ h) (hin : inside x a h) :
    ‖x-val a‖ ≤ (d h : ℝ) := by
  have h0 : 0 ≤ (h : ℝ) := by exact_mod_cast hh
  apply (Complex.norm_le_sqrt_two_mul_max (x-val a)).trans
  have hmax : max |(x-val a).re| |(x-val a).im| ≤ (h : ℝ) := max_le hin.1 hin.2
  have sq : Real.sqrt 2 ≤ (3/2:ℝ) := by rw [Real.sqrt_le_iff]; norm_num
  calc _ ≤ (3/2:ℝ) * (h:ℝ) := mul_le_mul sq hmax (le_max_of_le_left (abs_nonneg _)) (by norm_num)
       _ = _ := by simp [d]; ring

private theorem upper {a : Pt} {s : ℚ} (hs : 0 < s) (ha : nrm a < s^2) :
    ‖val a‖ < (s : ℝ) := by
  have h : ‖val a‖^2 < (s:ℝ)^2 := by rw [norm_val]; exact_mod_cast ha
  have : 0 < (s:ℝ) := by exact_mod_cast hs
  nlinarith

private theorem passed (a : Pt) (h : ℚ) (hh : 0 ≤ h) (ok : passes a h) (x : ℂ)
    (hin : inside x a h) : goal x := by
  intro hx hw
  have hd := near x a h hh hin
  have hd0 := (norm_nonneg _).trans hd
  have hn : ‖val a‖ ≤ (r0:ℝ)+(d h:ℝ) := by linarith [norm_sub_norm_le x (val a), norm_sub_norm_le (val a) x, norm_sub_rev (val a) x]
  have he : ‖(x+x^2)-val (subpoly a)‖ ≤ (e h:ℝ) := by
    rw [v_z]
    apply (diff_z ..).trans
    calc _ ≤ (d h:ℝ)*(1+(r0:ℝ)+((r0:ℝ)+(d h:ℝ))) := by gcongr
         _ = _ := by simp only [e,Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat,Rat.cast_one]; ring
  rcases ok with bad | bad | good
  · have H : (r0+d h:ℚ)^2 < nrm a := bad
    have H' : ((r0:ℝ)+(d h:ℝ))^2 < ‖val a‖^2 := by rw [norm_val]; exact_mod_cast H
    nlinarith [norm_nonneg (val a)]
  · have hc := upper (sub_pos.mpr bad.1) bad.2
    rw [v_w,v_z] at hc
    have hwSub : ‖(1-2*(x+x^2))-(1-2*val (subpoly a))‖ ≤ 2*(e h:ℝ) := by
      rw [show (1-2*(x+x^2))-(1-2*val (subpoly a))=(-2)*((x+x^2)-val (subpoly a)) by ring,norm_mul]
      simpa using (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
    rw [v_z] at hwSub
    simp only [Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat] at hc
    linarith [norm_sub_norm_le (1-2*(x+x^2)) (1-2*(val a + (val a)^2))]
  · have hz := upper (sub_pos.mpr good.1.1) good.1.2
    have hc := upper (sub_pos.mpr good.2.1) good.2.2
    simp only [Rat.cast_sub] at hz hc
    have hxZ : ‖x+x^2‖ < (z0:ℝ) := by linarith [norm_sub_norm_le (x+x^2) (val (subpoly a))]
    have hnn : (0:ℝ) ≤ (e h:ℝ) := (norm_nonneg _).trans he
    have hD := diff_c (x+x^2) (val (subpoly a)) (z0:ℝ) hxZ.le (by linarith)
    have hF : ‖((x+x^2)+(x+x^2)^4) - val (invseed (subpoly a))‖ ≤ (f h:ℝ) := by
      rw [v_c]
      apply hD.trans
      unfold f
      push_cast
      gcongr
    refine ⟨hxZ,?_⟩
    linarith [norm_sub_norm_le ((x+x^2)+(x+x^2)^4) (val (invseed (subpoly a)))]

private theorem halves (x : ℝ) (a h : ℚ) (hh : 0 ≤ h) (hx : |x-(a:ℝ)| ≤ (h:ℝ)) :
    |x-((a-h/2:ℚ):ℝ)| ≤ ((h/2:ℚ):ℝ) ∨ |x-((a+h/2:ℚ):ℝ)| ≤ ((h/2:ℚ):ℝ) := by
  push_cast
  have h0 : 0 ≤ (h:ℝ) := by exact_mod_cast hh
  rcases abs_le.mp hx with ⟨H1,H2⟩
  rcases le_total x (a:ℝ) with H|H
  · left; rw [abs_le]; constructor <;> linarith
  · right; rw [abs_le]; constructor <;> linarith

private theorem valid (n : ℕ) (a : Pt) (h : ℚ) (hh : 0 ≤ h) (ok : cert n a h = true)
    (x : ℂ) (hin : inside x a h) : goal x := by
  induction n generalizing a h with
  | zero => exact passed a h hh (by simpa [cert] using ok) x hin
  | succ n ih =>
    simp only [cert,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with accept | ⟨⟨⟨sw,nw⟩,se⟩,ne⟩
    · exact passed a h hh accept x hin
    · have h2 : 0 ≤ h/2 := by positivity
      rcases halves x.re a.1 h hh hin.1 with w|e <;> rcases halves x.im a.2 h hh hin.2 with s|n
      · exact ih _ _ h2 sw ⟨w,s⟩
      · exact ih _ _ h2 nw ⟨w,n⟩
      · exact ih _ _ h2 se ⟨e,s⟩
      · exact ih _ _ h2 ne ⟨e,n⟩

/-- The two exact polynomial inequalities used to continue the inverse away from the cusp. -/
theorem far_bounds (x : ℂ) (hx : ‖x‖ ≤ 367/1000) (hw : 78/100 ≤ ‖1-2*(x+x^2)‖) :
    ‖x+x^2‖ < 49/100 ∧ ‖(x+x^2)+(x+x^2)^4‖ < 45/100 := by
  have hin : inside x (0,0) (3/8) := by
    constructor
    · norm_num; linarith [Complex.abs_re_le_norm x]
    · norm_num; linarith [Complex.abs_im_le_norm x]
  have h := valid 8 (0,0) (3/8) (by norm_num) certified x hin
  norm_num [goal,r0,w0,z0,c0] at h
  norm_num at hw ⊢
  exact h hx hw

end HannaCover

namespace HannaCover
open Filter Topology
private noncomputable abbrev R : ℝ := 51/100
private noncomputable abbrev J : ℝ := 55/100
noncomputable def tail (q : ℂ) := ∑' j : ℕ, (-1 : ℂ)^j*q^((j+4)^2)
noncomputable def correction (q : ℂ) := q^4-q^9+tail q

private theorem exp_lower (j : ℕ) : j+16 ≤ (j+4)^2 := by nlinarith [Nat.zero_le (j^2)]
private theorem summ (q : ℂ) (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) (hq : ‖q‖ ≤ t) :
    Summable (fun j : ℕ => (-1 : ℂ)^j*q^((j+4)^2)) := by
  apply Summable.of_norm_bounded (g:=fun j:ℕ=>t^16*t^j)
    ((summable_geometric_of_lt_one ht ht').mul_left _)
  intro j
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,← pow_add]
  exact (pow_le_pow_left₀ (norm_nonneg _) hq _).trans
    (pow_le_pow_of_le_one ht ht'.le (by simpa [Nat.add_comm] using exp_lower j))

private theorem norm_tail (q : ℂ) (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) (hq : ‖q‖ ≤ t) :
    ‖tail q‖ ≤ t^16/(1-t) := by
  have g := (hasSum_geometric_of_lt_one ht ht').mul_left (t^16)
  apply (norm_tsum_le_tsum_norm ((summ q t ht ht' hq).norm)).trans
  rw [← div_eq_mul_inv] at g
  rw [← g.tsum_eq]
  apply Summable.tsum_le_tsum _ ((summ q t ht ht' hq).norm) g.summable
  intro j
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,← pow_add]
  exact (pow_le_pow_left₀ (norm_nonneg _) hq _).trans
    (pow_le_pow_of_le_one ht ht'.le (by simpa [Nat.add_comm] using exp_lower j))

private theorem power_diff (x y : ℂ) (s : ℝ) (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) (m : ℕ) :
    ‖x^(m+1)-y^(m+1)‖ ≤ (m+1:ℝ)*s^m*‖x-y‖ := by
  have hs := (norm_nonneg x).trans hx
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show x^(m+1+1)-y^(m+1+1)=(x^(m+1)-y^(m+1))*x+y^(m+1)*(x-y) by ring]
    calc _ ≤ ‖(x^(m+1)-y^(m+1))*x‖+‖y^(m+1)*(x-y)‖ := norm_add_le ..
         _ ≤ ((m+1:ℝ)*s^m*‖x-y‖)*s + s^(m+1)*‖x-y‖ := by
           simp only [norm_mul,norm_pow]; gcongr
         _ = _ := by push_cast; ring

private theorem slope (k : ℕ) :
    (k+16:ℝ)*R^(k+15) ≤ 16*R^15*J^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have ratio : ((k:ℝ)+1+16)*R ≤ ((k:ℝ)+16)*J := by
      unfold R J; linarith [Nat.cast_nonneg (α:=ℝ) k]
    push_cast
    calc _ = (((k:ℝ)+1+16)*R)*R^(k+15) := by ring
         _ ≤ (((k:ℝ)+16)*J)*R^(k+15) := by gcongr
         _ = (((k:ℝ)+16)*R^(k+15))*J := by ring
         _ ≤ (16*R^15*J^k)*J := by gcongr
         _ = _ := by ring

private theorem lip_tail (x y : ℂ) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖tail x-tail y‖ ≤ (16*R^15/(1-J))*‖x-y‖ := by
  have sx := summ x R (by norm_num [R]) (by norm_num [R]) hx
  have sy := summ y R (by norm_num [R]) (by norm_num [R]) hy
  have g := ((hasSum_geometric_of_lt_one (show 0 ≤ J by norm_num [J]) (by norm_num [J])).mul_left
    (16*R^15*‖x-y‖))
  rw [tail,tail,← sx.tsum_sub sy]
  apply (norm_tsum_le_tsum_norm ((sx.sub sy).norm)).trans
  apply le_trans _ (g.tsum_eq.le.trans_eq (by ring))
  apply Summable.tsum_le_tsum _ ((sx.sub sy).norm) g.summable
  intro j
  rw [← mul_sub,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  let k := (j+4)^2-16
  have hk : k+16=(j+4)^2 := by dsimp [k]; have := exp_lower j; omega
  rw [← hk]
  have pd := power_diff x y R hx hy (k+15)
  calc _ ≤ (((k:ℝ)+16)*R^(k+15))*‖x-y‖ := by convert pd using 1; push_cast; ring
       _ ≤ (16*R^15*J^k)*‖x-y‖ := mul_le_mul_of_nonneg_right (slope k) (norm_nonneg _)
       _ ≤ (16*R^15*J^j)*‖x-y‖ := by
         apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
         apply mul_le_mul_of_nonneg_left _ (by norm_num [R])
         apply pow_le_pow_of_le_one (by norm_num [J]) (by norm_num [J])
         dsimp [k]; have := exp_lower j; omega
       _ = _ := by ring

theorem correction_lipschitz (x y : ℂ) (hx : ‖x‖ ≤ 51/100) (hy : ‖y‖ ≤ 51/100) :
    ‖correction x-correction y‖ ≤ (574/1000:ℝ)*‖x-y‖ := by
  have p4 := power_diff x y R hx hy 3
  have p9 := power_diff x y R hx hy 8
  have pT := lip_tail x y hx hy
  rw [correction,correction,show x^4-x^9+tail x-(y^4-y^9+tail y)=
    ((x^4-y^4)-(x^9-y^9))+(tail x-tail y) by ring]
  have a := norm_add_le ((x^4-y^4)-(x^9-y^9)) (tail x-tail y)
  have b := norm_sub_le (x^4-y^4) (x^9-y^9)
  norm_num [R,J] at p4 p9 pT
  linarith [norm_nonneg (x-y)]


private theorem defect {z c : ℂ} (h : c=z+z^4) (hz : ‖z‖ ≤ 49/100) (hc : ‖c‖ ≤ 45/100) :
    ‖z+correction c-c‖ ≤ 25/1000 := by
  have hd : ‖c-z‖ ≤ (49/100:ℝ)^4 := by rw [h,add_sub_cancel_left,norm_pow]; gcongr
  have hp4 : ‖c^4-z^4‖ ≤ (49/100:ℝ)^4*(45/100+49/100)*((45/100)^2+(49/100)^2) := by
    rw [show c^4-z^4=(c-z)*(c+z)*(c^2+z^2) by ring,norm_mul,norm_mul]
    apply mul_le_mul _ ((norm_add_le ..).trans (by simp only [norm_pow]; gcongr)) (norm_nonneg _) (by norm_num)
    exact mul_le_mul hd ((norm_add_le ..).trans (add_le_add hc hz)) (norm_nonneg _) (by norm_num)
  have h9 : ‖c^9‖ ≤ (45/100:ℝ)^9 := by rw [norm_pow]; gcongr
  have ht := norm_tail c (45/100) (by norm_num) (by norm_num) hc
  rw [show z+correction c-c = ((c^4-z^4)-c^9)+tail c by unfold correction; rw [h]; ring]
  have a:= norm_add_le ((c^4-z^4)-c^9) (tail c)
  have b:= norm_sub_le (c^4-z^4) (c^9)
  rw [norm_pow] at b
  norm_num at hp4 h9 ht
  linarith

/-- The unique inverse in a fixed disk throughout the far region. The inverse
equation is q=z+q⁴−q⁹+q¹⁶−q²⁵+⋯ where z=x+x². -/
theorem far_root (x : ℂ) (hx : ‖x‖ ≤ 367/1000) (hw : 78/100 ≤ ‖1-2*(x+x^2)‖) :
    ∃! q : ℂ, ‖q‖ ≤ 51/100 ∧ q=(x+x^2)+correction q := by
  let z := x+x^2
  let c := z+z^4
  let F := fun y => z+correction y
  let S := Metric.closedBall c (6/100)
  obtain ⟨hz,hc⟩ := far_bounds x hx hw
  have hc' : ‖c‖ ≤ 45/100 := hc.le
  have hcc : c ∈ S := Metric.mem_closedBall_self (by norm_num)
  have yz {y : ℂ} (h : y∈S) : ‖y‖ ≤ 51/100 := by
    change dist y c ≤ _ at h
    rw [dist_eq_norm] at h
    linarith [norm_sub_norm_le y c]
  have lip {y v : ℂ} (hy : ‖y‖ ≤ 51/100) (hv : ‖v‖ ≤ 51/100) :
      dist (F y) (F v) ≤ (574/1000:ℝ)*dist y v := by
    simpa only [F,dist_eq_norm,add_sub_add_left_eq_sub] using correction_lipschitz y v hy hv
  have maps : Set.MapsTo F S S := by
    intro y hy
    change dist (F y) c ≤ _
    have e : dist (F c) c ≤ 25/1000 := by rw [dist_eq_norm]; exact defect rfl hz.le hc'
    have L := lip (yz hy) (yz hcc)
    change dist y c ≤ _ at hy
    linarith [dist_triangle (F y) (F c) c]
  let K : NNReal := ⟨574/1000,by norm_num⟩
  have contr : ContractingWith K (maps.restrict F S S) := by
    refine ⟨by exact_mod_cast (show (574/1000:ℝ)<1 by norm_num), LipschitzWith.of_dist_le_mul ?_⟩
    intro y v
    exact lip (yz y.property) (yz v.property)
  obtain ⟨q,hq,hfix,_,_⟩ := contr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete maps hcc (edist_ne_top c (F c))
  have hqeq : F q=q := hfix
  refine ⟨q,⟨yz hq,hqeq.symm⟩,?_⟩
  rintro y ⟨hy,ey⟩
  change y=F y at ey
  have L := lip hy (yz hq)
  rw [← ey,hqeq] at L
  exact dist_le_zero.mp (by linarith [dist_nonneg (x:=y) (y:=q)])

theorem root_strict (x q : ℂ) (hx : ‖x‖ ≤ 367/1000) (hw : 78/100 ≤ ‖1-2*(x+x^2)‖)
    (hq : ‖q‖ ≤ 51/100) (he : q=x+x^2+correction q) : ‖q‖ < 51/100 := by
  let z:=x+x^2
  let c:=z+z^4
  obtain ⟨hz,hc⟩ := far_bounds x hx hw
  have hcn : ‖c‖ < 45/100 := hc
  have hD := defect (c:=c) (z:=z) rfl hz.le hcn.le
  have hL := correction_lipschitz q c hq (by linarith)
  have e : q-c=(correction q-correction c)+(z+correction c-c) := by
    change q=z+correction q at he
    linear_combination he
  have B:=norm_add_le (correction q-correction c) (z+correction c-c)
  rw [← e] at B
  linarith [norm_sub_norm_le q c]

end HannaCover

namespace HannaCover

theorem source_tail (q : ℂ) (hq : ‖q‖ ≤ 51/100) :
    (∑' j : ℕ, (-1 : ℂ)^j*q^((j+2)^2)) = correction q := by
  have hs : Summable (fun j : ℕ => (-1 : ℂ)^j*q^((j+2)^2)) := by
    apply Summable.of_norm_bounded (g:=fun j:ℕ=>(51/100:ℝ)^j)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    intro j
    simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    apply (pow_le_pow_left₀ (norm_nonneg _) hq _).trans
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    exact (by omega : j ≤ j+2).trans (Nat.le_self_pow (by decide) _)
  rw [← hs.sum_add_tsum_nat_add 2]
  unfold correction tail
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_mul,pow_one,
    neg_one_mul,← sub_eq_add_neg]
  congr 1
  apply tsum_congr
  intro j
  rw [pow_add]
  simp

theorem far_theta_root (x : ℂ) (hx : ‖x‖ ≤ 367/1000) (hw : 78/100 ≤ ‖1-2*(x+x^2)‖) :
    ∃! q : ℂ, ‖q‖ ≤ 51/100 ∧
      q=x+x^2+∑' j : ℕ, (-1 : ℂ)^j*q^((j+2)^2) := by
  obtain ⟨q,⟨hq,eq⟩,uq⟩ := far_root x hx hw
  refine ⟨q,⟨hq,by rwa [source_tail q hq]⟩,?_⟩
  rintro y ⟨hy,ey⟩
  exact uq y ⟨hy,by rwa [←source_tail y hy]⟩
end HannaCover

namespace HannaCover
open Filter Topology
open scoped Topology

def farDomain : Set ℂ := {x | ‖x‖<367/1000 ∧ 78/100 < ‖1-2*(x+x^2)‖}

private theorem open_far : IsOpen farDomain :=
  (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const (show Continuous (fun x:ℂ => ‖1-2*(x+x^2)‖) by fun_prop))

noncomputable def farBranch (x : ℂ) : ℂ := by
  classical
  exact if h : x ∈ farDomain then Classical.choose (far_root x h.1.le h.2.le) else 0

private theorem chosen {x : ℂ} (h : x∈farDomain) :
    ‖farBranch x‖ ≤ 51/100 ∧ farBranch x=x+x^2+correction (farBranch x) := by
  rw [farBranch,dif_pos h]
  exact (Classical.choose_spec (far_root x h.1.le h.2.le)).1

private theorem branch_lip : LipschitzOnWith 5 farBranch farDomain := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  obtain ⟨qx,ex⟩ := chosen hx
  obtain ⟨qy,ey⟩ := chosen hy
  have L := correction_lipschitz _ _ qx qy
  have e : farBranch x-farBranch y=((x+x^2)-(y+y^2))+(correction (farBranch x)-correction (farBranch y)) := by
    linear_combination ex-ey
  have H:=norm_add_le ((x+x^2)-(y+y^2)) (correction (farBranch x)-correction (farBranch y))
  rw [←e] at H
  have zz : ‖(x+x^2)-(y+y^2)‖ ≤ 2*‖x-y‖ := by
    rw [show (x+x^2)-(y+y^2)=(1+x+y)*(x-y) by ring,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have X : ‖x‖<367/1000 := hx.1
    have Y : ‖y‖<367/1000 := hy.1
    have b := norm_add_le (1:ℂ) x
    rw [norm_one] at b
    linarith [norm_add_le (1+x) y]
  simp only [dist_eq_norm,NNReal.coe_ofNat]
  linarith [norm_nonneg (x-y)]

private theorem corr_diff : DifferentiableOn ℂ correction {q:ℂ | ‖q‖ < 51/100} := by
  have taildiff : DifferentiableOn ℂ tail {q:ℂ | ‖q‖ < 51/100} := by
    apply Complex.differentiableOn_tsum_of_summable_norm (u:=fun j:ℕ=>(51/100:ℝ)^j)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    · intro j; fun_prop
    · exact isOpen_lt continuous_norm continuous_const
    · intro j q hq
      have h : ‖q‖ < 51/100 := hq
      simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      apply (pow_le_pow_left₀ (norm_nonneg _) h.le _).trans
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      exact (by omega : j ≤ j+4).trans (Nat.le_self_pow (by decide) _)
  exact ((differentiableOn_id.pow 4).sub (differentiableOn_id.pow 9)).add taildiff

/-- The unique far-region inverse is holomorphic. -/
theorem farBranch_holomorphic : DifferentiableOn ℂ farBranch farDomain := by
  intro x hx
  obtain ⟨hh,E⟩ := chosen hx
  have hlt := root_strict x _ hx.1.le hx.2.le hh E
  have nb : {q:ℂ | ‖q‖ < 51/100} ∈ 𝓝 (farBranch x) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hlt
  have D := (corr_diff (x:=farBranch x) hlt).differentiableAt nb
  have L : ‖deriv correction (farBranch x)‖ ≤ 574/1000 := by
    apply norm_deriv_le_of_lip' (by norm_num)
    filter_upwards [nb] with q hq
    exact correction_lipschitz q _ (le_of_lt hq) hh
  have nonzero : 1-deriv correction (farBranch x)≠0 := by
    intro h
    rw [← sub_eq_zero.mp h,norm_one] at L
    norm_num at L
  have I := (hasDerivAt_id (farBranch x)).sub D.hasDerivAt
  have Z := (hasDerivAt_id x).add ((hasDerivAt_id x).pow 2)
  have EV : ((fun q => q-correction q) ∘ farBranch) =ᶠ[𝓝 x] (fun y=>y+y^2) := by
    filter_upwards [open_far.mem_nhds hx] with y hy
    change farBranch y-correction (farBranch y)=y+y^2
    linear_combination (chosen hy).2
  exact (HasDerivAt.of_comp_left (branch_lip.continuousOn.continuousAt (open_far.mem_nhds hx))
    I Z nonzero EV).differentiableAt.differentiableWithinAt

theorem farBranch_equation {x : ℂ} (hx : x∈farDomain) : ‖farBranch x‖ < 51/100 ∧
    farBranch x = x+x^2+∑' j:ℕ, (-1:ℂ)^j*(farBranch x)^((j+2)^2) := by
  obtain ⟨hn,he⟩ := chosen hx
  exact ⟨root_strict x _ hx.1.le hx.2.le hn he, by rwa [source_tail _ hn]⟩
end HannaCover
