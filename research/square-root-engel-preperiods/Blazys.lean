import OMAStatements.S_oeis_a233592

/-! The two-leading-coefficient square roots from Sykora, *Blazys Expansions and
Continued Fractions* (2013), p. 10. The complete-quotient normalization is
exactly the one in registration #87575. -/
namespace Sykora
open OMA.S_oeis_a233592

private theorem nonsquare {m d : ℕ} (hd : 0 < d) (hle : d ≤ 2*m) :
    ¬ IsSquare (m^2+d) := by
  rintro ⟨j, hj⟩
  by_cases h : j ≤ m
  · nlinarith [Nat.mul_self_le_mul_self h]
  · have := Nat.mul_self_le_mul_self (show m+1 ≤ j by omega)
    nlinarith

theorem first_digit {m d : ℕ} (hd : 0 < d) (hle : d ≤ 2*m) :
    b (m^2+d) 0 = m := by
  apply Int.floor_eq_iff.mpr
  change (m:ℝ) ≤ Real.sqrt ↑(m^2+d) ∧ Real.sqrt ↑(m^2+d) < m+1
  have H := Real.sq_sqrt (show 0 ≤ ((m^2+d:ℕ):ℝ) by positivity)
  have H' := Real.sqrt_nonneg ((m^2+d:ℕ):ℝ)
  push_cast at H H' ⊢
  have D : (d:ℝ) ≤ 2*m := by exact_mod_cast hle
  constructor <;> nlinarith [show (0:ℝ) < d by exact_mod_cast hd, sq_nonneg (Real.sqrt ((m:ℝ)^2+d) - m)]

private theorem orbit {k : ℕ} (hk : 1≤k) (hns : ¬IsSquare k) (i : ℕ) :
    Irrational (r k i) ∧ 1 ≤ r k i := by
  induction i with
  | zero =>
    exact ⟨irrational_sqrt_natCast_iff.mpr hns, (Real.one_le_sqrt.mpr (by exact_mod_cast hk))⟩
  | succ i ih =>
    let a : ℤ := ⌊r k i⌋
    have h1 : 1 ≤ a := Int.le_floor.mpr (by simpa using ih.2)
    have hpos : (0:ℝ) < a := by exact_mod_cast (by omega : 0<a)
    have hne := ih.1.ne_int a
    have hdiff : 0 < r k i - a := sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (Ne.symm hne))
    have hu : r k i - a < 1 := by have h : r k i < (a:ℝ)+1 := Int.lt_floor_add_one _; linarith
    change Irrational ((a:ℝ)/(r k i-a)) ∧ 1≤(a:ℝ)/(r k i-a)
    refine ⟨?_,(le_div_iff₀ hdiff).mpr ?_⟩
    · simpa using ((ih.1.sub_intCast a).ratCast_div (q:=(a:ℚ)) (by exact_mod_cast (ne_of_gt (by omega : 0<a))))
    · have : (1:ℝ) ≤ a := by exact_mod_cast h1
      linarith

theorem explicit_two {m d j : ℕ} (hd : 0 < d) (hle : d ≤ 2*m) (hj : d*j=2*m^2) :
    b (m^2+d) 0=m ∧ b (m^2+d) 1=j ∧
      (∀ i≥2, b (m^2+d) i=2*j) := by
  let k := m^2+d
  let z : ℝ := Real.sqrt k
  have hm : 0 < m := by omega
  have hJ : 0 < j := by
    by_contra! hn
    have hj0 : j=0 := by omega
    rw [hj0, mul_zero] at hj
    nlinarith
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hj' : (0:ℝ) < j := by exact_mod_cast hJ
  have z2 : z^2=(m:ℝ)^2+d := by simpa [z,k] using Real.sq_sqrt (show 0 ≤ (k:ℝ) by positivity)
  have h0 := first_digit hd hle
  have fm : (m:ℝ)<z := by have := Real.sqrt_nonneg (k:ℝ); dsimp [z] at *; nlinarith
  have hP : (d:ℝ)*j=2*(m:ℝ)^2 := by exact_mod_cast hj
  have r1 : r k 1 = (m:ℝ)/(z-m) := by change (↑(b k 0):ℝ)/(z-(b k 0))= _; rw [h0]; norm_cast
  have lin : (z+m)*(z-m)=(d:ℝ) := by nlinarith
  have r1' : r k 1=(j:ℝ)+m/(z+m) := by
    rw [r1]; field_simp [ne_of_gt (sub_pos.mpr fm),ne_of_gt (show 0 < z+m by linarith)]
    linear_combination -j*lin-hP
  have δ : 0<(m:ℝ)/(z+m) := by positivity
  have δ1 : (m:ℝ)/(z+m)<1 := (div_lt_one (by linarith)).mpr (by linarith)
  have first : b k 1=j := by
    apply Int.floor_eq_iff.mpr
    push_cast; rw [r1']; constructor <;> linarith
  have r2 : r k 2=(j:ℝ)*(z+m)/m := by
    change (↑(b k 1):ℝ)/(r k 1-(b k 1))=_
    rw [first,r1']; push_cast; rw [add_sub_cancel_left]; field_simp
  have r2' : r k 2=(2*j:ℕ)+2*m/(z+m) := by
    rw [r2]; push_cast
    field_simp [ne_of_gt hm', ne_of_gt (show 0 < z+m by linarith)]
    linear_combination j*z2+hP
  have H2 : b k 2=2*j := by
    apply Int.floor_eq_iff.mpr
    push_cast; rw [r2']; push_cast
    constructor
    · have : (0:ℝ) ≤ 2*m/(z+m) := by positivity
      linarith
    · have := (div_lt_one (show (0:ℝ)<z+m by linarith)).mpr (show 2*(m:ℝ)<z+m by linarith)
      linarith
  have fixed : r k 3=r k 2 := by
    change (↑(b k 2):ℝ)/(r k 2-(b k 2))= _
    calc
      _ = (2*(j:ℝ))/(2*m/(z+m)) := by rw [H2,r2'];push_cast;rw [add_sub_cancel_left]
      _ = j*(z+m)/m := by field_simp
      _ = r k 2 := r2.symm
  refine ⟨h0,first,fun i hi=>?_⟩
  have stay : ∀ t, r k (2+t)=r k 2 := by
    intro t; induction t with
    | zero => rfl
    | succ t ih =>
      change (↑⌊r k (2+t)⌋:ℝ)/(r k (2+t)-⌊r k (2+t)⌋)=r k 2
      rw [ih]; exact fixed
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hi
  change ⌊r k (2+t)⌋=_
  rw [stay]; exact H2

private theorem periodic_fixed {k s : ℕ} (hk : 1≤k) (hs : ¬IsSquare k)
    (per : ∃ p > 0, ∀ i ≥ s, b k (i+p)=b k i) : r k (s+1)=r k s := by
  have hmon : Monotone (b k) := monotone_nat_of_le_succ (by
    intro i
    have h := orbit hk hs i
    have de : 0<r k i-(b k i) :=
      sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (h.1.ne_int _).symm)
    have upper : r k i < (b k i)+1 := Int.lt_floor_add_one _
    have hp : 0 ≤ (b k i:ℝ) := by exact_mod_cast (show 0≤b k i from Int.le_floor.mpr (by simpa using le_trans zero_le_one h.2))
    apply Int.le_floor.mpr
    change (b k i:ℝ) ≤ (b k i)/(r k i-b k i)
    exact (le_div_iff₀ de).mpr (by nlinarith [mul_nonneg hp (show 0 ≤ (b k i:ℝ)+1-r k i by linarith)]))
  obtain ⟨p,hp,H⟩ := per
  have seq (j:ℕ) : b k (s+j*p)=b k s := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul,←Nat.add_assoc,H _ (by omega),ih]
  have eq (j:ℕ) : b k (s+j)=b k s :=
    le_antisymm (calc b k (s+j) ≤ b k (s+j*p) := hmon (by nlinarith)
                      _ = b k s := seq j) (hmon (by omega))
  let z (j:ℕ) := r k (s+j)
  let A:ℝ := b k s
  have pos (i:ℕ) : 1 ≤ z i := (orbit hk hs _).2
  have bounds (j:ℕ) : A ≤ z j ∧ z j < A+1 := by
    have hh : (b k (s+j):ℝ)=A := by rw [eq]
    exact ⟨hh ▸ Int.floor_le (z j), hh ▸ Int.lt_floor_add_one (z j)⟩
  have step (j:ℕ) : z (j+1)*(z j-A)=A := by
    have gap : z j ≠ (b k (s+j):ℝ) := (orbit hk hs _).1.ne_int _
    rw [eq] at gap
    change ((b k (s+j):ℝ)/(r k (s+j)-(b k (s+j):ℝ)))*(z j-A)=A
    rw [eq]; exact div_mul_cancel₀ _ (sub_ne_zero.mpr gap)
  let E (i:ℕ) := |z i-z (i+1)|
  have incre (j:ℕ) : 2*E j ≤ E (j+1) := by
    have h0:=step j
    have h1:=step (j+1)
    have rel : (z j-z (j+1))*(z (j+2)+1)= -(z (j+1)-z (j+2)) := by
      apply (mul_right_cancel₀ (ne_of_gt (show 0<z (j+1) by linarith [pos (j+1)])))
      linear_combination (z (j+2)+1)*h0 - (z (j+1)+1)*h1
    have q := congrArg abs rel
    rw [abs_mul,abs_neg,abs_of_nonneg (show 0≤z (j+2)+1 by linarith [pos (j+2)])] at q
    change 2*|z j-z (j+1)| ≤ |z (j+1)-z (j+2)|
    rw [←q]
    nlinarith [mul_nonneg (abs_nonneg (z j-z (j+1))) (show 0≤z (j+2)-1 by linarith [pos (j+2)])]
  have nz : E 0=0 := by
    by_contra h0
    have h : 0<E 0 := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
    have low (j:ℕ) : ((j:ℝ)+1)*E 0 ≤ E j := by
      induction j with
      | zero => simp
      | succ j ih =>
        push_cast
        nlinarith [incre j, mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) h.le]
    obtain ⟨j,hj⟩:=exists_nat_gt (1/E 0)
    have too := (div_lt_iff₀ h).mp hj
    have hi : E j < 1 := abs_lt.mpr ⟨by linarith [(bounds j).1,(bounds (j+1)).2],by linarith [(bounds j).2,(bounds (j+1)).1]⟩
    linarith [low j]
  exact (sub_eq_zero.mp (abs_eq_zero.mp nz)).symm

private def quad (A B C : ℤ) (x : ℝ) : Prop := (A:ℝ)*x^2 + B*x + C=0

private theorem backwards {k i : ℕ} (hk : 1≤k) (hns : ¬IsSquare k)
    {A B C : ℤ} (H : quad A B C (r k (i+1))) :
    let p := b k i
    quad C (p*(B-2*C)) (p^2*(A-B+C)) (r k i) := by
  let p := b k i
  have ne : r k i≠(p:ℝ) := (orbit hk hns i).1.ne_int _
  have val : r k (i+1)=(p:ℝ)/(r k i-p) := rfl
  change (A:ℝ)*r k (i+1)^2+B*r k (i+1)+C=0 at H
  rw [val] at H
  field_simp [sub_ne_zero.mpr ne] at H
  change quad C (p*(B-2*C)) (p^2*(A-B+C)) (r k i)
  unfold quad
  push_cast
  linear_combination H

private theorem pure {k:ℕ} (hs:¬IsSquare k) {A B C : ℤ}
    (H : quad A B C (r k 0)) : B=0 ∧ A*k+C=0 := by
  change (A:ℝ)*(Real.sqrt k)^2+B*Real.sqrt k+C=0 at H
  rw [Real.sq_sqrt (by positivity)] at H
  have b0 : B=0 := by
    by_contra h
    apply (irrational_sqrt_natCast_iff.mpr hs).ne_rat ((-(A:ℚ)*k-C)/B)
    push_cast
    apply (eq_div_iff (by exact_mod_cast h : (B:ℝ)≠0)).mpr
    linarith
  rw [b0] at H
  simp only [Int.cast_zero,zero_mul,add_zero] at H
  exact ⟨b0,by exact_mod_cast H⟩

private theorem fixed_quad {k i : ℕ} (hk : 1≤k) (hs : ¬IsSquare k)
    (P : ∃ p > 0, ∀ j ≥ i, b k (j+p)=b k j) :
    quad 1 (-(b k i)) (-(b k i)) (r k i) := by
  have F := periodic_fixed hk hs P
  change (b k i:ℝ)/(r k i-(b k i:ℝ))=r k i at F
  have h := (div_eq_iff (sub_ne_zero.mpr ((orbit hk hs i).1.ne_int _))).mp F
  unfold quad
  push_cast
  linarith only [h]

theorem two_iff {m d : ℕ} (hd : 0 < d) (hu : d≤2*m) :
    (∃ p > 0, ∀ i≥2, b (m^2+d) (i+p)=b (m^2+d) i) ↔ d ∣ 2*m^2 := by
  let k:=m^2+d
  have hk:1≤k:=by dsimp [k];omega
  have hs:¬IsSquare k:=nonsquare hd hu
  constructor
  · intro H
    have Q := fixed_quad hk hs (i:=2) H
    have first := backwards hk hs (i:=1) Q
    have second := backwards hk hs (i:=0) first
    obtain ⟨v,w⟩ := pure hs second
    let a := b k 1
    let q := b k 2
    have hm : 0 < m := by omega
    have ha : 0 < a := by
      have hh : (1:ℤ) ≤ ⌊r k 1⌋ := Int.le_floor.mpr (by simpa using (orbit hk hs 1).2)
      change 0<⌊r k 1⌋; omega
    change b k 0 * (a*(-q-2*(-q))-2*(a^2*(1-(-q)+(-q))))=0 at v
    rw [show b k 0=(m:ℤ) from first_digit hd hu] at v
    have vm : a*(q-2*a)=0 := by
      have h := (mul_eq_zero.mp v).resolve_left (by exact_mod_cast (ne_of_gt hm))
      linear_combination h
    have qval : q=2*a := by have := (mul_eq_zero.mp vm).resolve_left (ne_of_gt ha); omega
    change a^2*(1-(-q)+(-q))*(k:ℤ)+(b k 0)^2*(-q-(a*(-q-2*(-q)))+a^2*(1-(-q)+(-q)))=0 at w
    rw [show b k 0=(m:ℤ) from first_digit hd hu,qval] at w
    dsimp [k] at w
    have val : a*((d:ℤ)*a-2*(m:ℤ)^2)=0 := by linear_combination w
    have aj := (mul_eq_zero.mp val).resolve_left (ne_of_gt ha)
    refine ⟨a.toNat,?_⟩
    have cast : (a.toNat:ℤ)=a := Int.toNat_of_nonneg ha.le
    exact_mod_cast (show (2:ℤ)*(m:ℤ)^2=d*(a.toNat:ℤ) by rw [cast]; linarith)
  · rintro ⟨j,hj⟩
    obtain ⟨_,_,H⟩:=explicit_two hd hu hj.symm
    exact ⟨1,by decide,fun i hi=>(H _ (by omega)).trans (H i hi).symm⟩

theorem unbounded_exact_two (N:ℕ) :
    ∃ k>N, ¬IsSquare k ∧ b k 1 < b k 2 ∧ ∀ i≥2, b k i=b k 2 := by
  let m:=N+1
  have h : 1≤2*m := by dsimp [m];omega
  obtain ⟨_,H,J⟩ := explicit_two (m:=m) (d:=1) (j:=2*m^2) (by decide) h (by simp)
  refine ⟨m^2+1,?_,nonsquare (by decide) h,?_,fun i hi=>(J _ hi).trans (J 2 (by simp)).symm⟩
  · dsimp [m]; nlinarith
  · rw [H,J 2 (by decide)]
    have hm:0 < m:=by dsimp [m];omega
    push_cast
    nlinarith [show 0<(m:ℤ)^2 by positivity]

theorem three_to_two {k : ℕ} (hk : 1≤k) (hs : ¬IsSquare k)
    (per : ∃ p > 0, ∀ i≥3, b k (i+p)=b k i) :
    ∀ i≥2, b k (i+1)=b k i := by
  let m:=b k 0
  let c:=b k 1
  let a:=b k 2
  let q:=b k 3
  have hp (i:ℕ) : (0:ℤ)<b k i := by
    have : (1:ℤ)≤b k i := Int.le_floor.mpr (by simpa using (orbit hk hs i).2)
    omega
  have rel (i:ℕ) : r k (i+1)*(r k i-(b k i:ℝ))=b k i := by
    change ((b k i:ℝ)/(r k i-(b k i:ℝ)))*(r k i-(b k i:ℝ))=b k i
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr ((orbit hk hs i).1.ne_int _))
  have mono : a≤q := by
    apply Int.le_floor.mpr
    have O := orbit hk hs 2
    have D : 0 < r k 2 - (a:ℝ) := sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (O.1.ne_int _).symm)
    have top : r k 2 < (a:ℝ)+1 := Int.lt_floor_add_one _
    have a0 : (0:ℝ)<a := by exact_mod_cast hp 2
    change (a:ℝ)≤(a:ℝ)/(r k 2-a)
    apply (le_div_iff₀ D).mpr
    nlinarith [mul_nonneg a0.le (show 0≤(a:ℝ)+1-r k 2 by linarith)]
  have quad3 := fixed_quad hk hs per
  have quad2 := backwards hk hs (i:=2) quad3
  have quad1 := backwards hk hs (i:=1) quad2
  have quad0 := backwards hk hs (i:=0) quad1
  have trace := (pure hs quad0).1
  change m*(c*(a*(-q-2*(-q))-2*(a^2*(1-(-q)+(-q))))-
    2*(c^2*(-q-(a*(-q-2*(-q)))+a^2*(1-(-q)+(-q)))))=0 at trace
  have m0 : 0 < m := hp 0
  have a0 : 0<a := hp 2
  have c0 : 0<c := hp 1
  have eql : q=a := by
    by_contra hn
    let v:=q-a
    have hv : 0<v := by dsimp [v];omega
    have e : a*(a-2*c-(2*c+1)*v)=2*c*v := by
      have X := (mul_eq_zero.mp trace).resolve_left (ne_of_gt m0)
      have H : c*(a*(a-2*c-(2*c+1)*v)-2*c*v)=0 := by
        dsimp [v];linear_combination -X
      have := (mul_eq_zero.mp H).resolve_left (ne_of_gt c0)
      linarith
    have u : 0<a-2*c-(2*c+1)*v := by
      by_contra! h
      have h1:=mul_nonpos_of_nonneg_of_nonpos a0.le h
      have h2:0<2*c*v:=by positivity
      linarith
    have s:=mul_nonneg a0.le (show 0≤a-2*c-(2*c+1)*v-1 by omega)
    nlinarith
  have fixed := periodic_fixed hk hs per
  have h2 := rel 2
  have h3 := rel 3
  change r k 3*(r k 2-(a:ℝ))=a at h2
  change r k 4*(r k 3-(q:ℝ))=q at h3
  rw [fixed,eql] at h3
  have r3 : r k 3=r k 2 := by
    have t : r k 3*(r k 3-r k 2)=0 := by linear_combination h3-h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (by linarith [(orbit hk hs 3).2]))
  intro i hi
  have stable : r k (i+1)=r k i := by
    induction i,hi using Nat.le_induction with
    | base => exact r3
    | succ i hi ih =>
      change (↑⌊r k (i+1)⌋:ℝ)/(r k (i+1)-⌊r k (i+1)⌋)=r k (i+1)
      rw [ih];exact ih
  exact congrArg Int.floor stable

end Sykora

#print axioms Sykora.two_iff
#print axioms Sykora.unbounded_exact_two
#print axioms Sykora.three_to_two
