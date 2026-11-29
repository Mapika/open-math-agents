import Mathlib

/-!
STATUS: PARTIAL. Necessary parity, field and digit conditions for the distinguished
terminal words of the Sykora–Blažys square-root Engel continued-fraction test
(A233592, reduction #124488). The original recurrence is registered in #87575.
The final theorem accepts the finite integer word and the exact integer quotient
of that reduction. General longer words and the separate sporadic branch remain open.
-/


namespace SykoraRegular

theorem squarefree_cancel {B y f : ℕ} (bb : 0<B) (yy : 0<y) (sf : Squarefree f)
    (dv : B^2 ∣ f*y^2) : B ∣ y := by
  rw [← Nat.factorization_le_iff_dvd bb.ne' yy.ne', Finsupp.le_def]
  intro p
  have h := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 bb.ne')
    (mul_ne_zero sf.ne_zero (pow_ne_zero 2 yy.ne'))).mpr dv p
  rw [Nat.factorization_mul sf.ne_zero (pow_ne_zero 2 yy.ne'),Nat.factorization_pow,
    Nat.factorization_pow] at h
  simp only [Finsupp.smul_apply,Finsupp.add_apply,smul_eq_mul] at h
  have h1:=sf.natFactorization_le_one p
  omega

theorem even_norm {A B C D t g k:ℕ} (ha:0<A) (_hb:0<B) (_hc:0<C) (_hd:0<D)
    (det : A*D=B*C+g) (reg : g*t=2*B*D)
    (rad : k*C*(C*t+2*D)=A*(A*t+2*B)) : D ∣ g := by
  have common : k*C*D*(B*C+g)=A*B*(A*D+g) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    zify at rad reg ⊢
    linear_combination g*rad + (A^2-k*C^2:ℤ)*reg
  rw [←det] at common
  have e : k*C*D^2=B*(A*D+g) := by
    apply Nat.eq_of_mul_eq_mul_left ha;linear_combination common
  have eq : A^2*D^2=k*C^2*D^2+g^2 := by
    zify at e det ⊢
    linear_combination -C*e + (A*D+g)*det
  have dvd : D^2 ∣ g^2 := (Nat.dvd_add_right (dvd_mul_left (D^2) (k*C^2))).mp
    (by rw [←eq];exact dvd_mul_left _ _)
  exact (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp dvd

theorem odd_norm {A B C D t g k s f:ℕ} (_ha:0<A) (hb:0<B) (hc:0<C) (_hd:0<D)
    (hg:0<g) (ss:0<s) (kk:k=s^2*f) (sf:Squarefree f)
    (det : B*C=A*D+g) (reg : g*t=2*B*D)
    (rad : k*C*(C*t+2*D)=A*(A*t+2*B)) : B ∣ s*g := by
  have common : k*C*D*(B*C+g)=A*B*(A*D+g) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    zify at rad reg ⊢
    linear_combination g*rad + (A^2-k*C^2:ℤ)*reg
  rw [←det] at common
  have e : k*D*(B*C+g)=A*B^2 := by
    apply Nat.eq_of_mul_eq_mul_left hc;linear_combination common
  have eq : k*C^2*B^2=A^2*B^2+k*g^2 := by
    linear_combination A*e + k*(B*C+g)*det
  have dvd : B^2 ∣ k*g^2 := (Nat.dvd_add_right (dvd_mul_left (B^2) (A^2))).mp
    (by rw [←eq];exact dvd_mul_left _ _)
  apply squarefree_cancel hb (Nat.mul_pos ss hg) sf
  convert dvd using 1
  rw [kk];ring
end SykoraRegular

namespace SykoraRegular
structure Table where
  A : ℕ
  B : ℕ
  C : ℕ
  D : ℕ
  g : ℕ

def table (w : ℕ → ℕ) : ℕ → Table
  | 0 => ⟨1,0,0,1,1⟩
  | n+1 => let M:=table w n
           ⟨M.A*w n+M.B,M.A*w n,M.C*w n+M.D,M.C*w n,M.g*w n⟩

theorem gpos {w : ℕ → ℕ} (hw : ∀ i, 0 < w i) (n:ℕ) : 0 < (table w n).g := by
  induction n with
  | zero => norm_num [table]
  | succ i ih => exact Nat.mul_pos ih (hw i)

theorem signed (w : ℕ → ℕ) (n:ℕ) :
    let M:=table w n
    if n%2=0 then M.A*M.D=M.B*M.C+M.g else M.B*M.C=M.A*M.D+M.g := by
  induction n with
  | zero => norm_num [table]
  | succ i ih =>
    let M:=table w i
    by_cases h : i%2=0
    · have h' : (i+1)%2≠0 := by omega
      simp only [h,if_true] at ih
      simp only [h',if_false,table]
      linear_combination w i*ih
    · have h' : (i+1)%2=0 := by omega
      simp only [h,if_false] at ih
      simp only [h',if_true,table]
      linear_combination w i*ih

theorem entries {w:ℕ→ℕ} (hw:∀ i,0<w i) (n:ℕ) :
    let M:=table w (n+2)
    0<M.A ∧ 0<M.B ∧ 0<M.C ∧ 0<M.D := by
  induction n with
  | zero =>
    have h₀:=hw 0
    have h₁:=hw 1
    simp [table,h₁,h₀]
  | succ i ih =>
    obtain ⟨a,b,c,d⟩:=ih
    exact ⟨Nat.add_pos_left (Nat.mul_pos a (hw _)) _,Nat.mul_pos a (hw _),
      Nat.add_pos_left (Nat.mul_pos c (hw _)) _,Nat.mul_pos c (hw _)⟩

def U (w : ℕ → ℕ) (top : Bool) (j:ℕ) : ℚ :=
  let M:=table w j
  if top then (M.A:ℚ)/M.g else (w 0:ℚ)*M.C/M.g

theorem stepU {w : ℕ → ℕ} (hw : ∀ i, 0<w i) (top : Bool) (j:ℕ) :
    U w top (j+2)=U w top (j+1)+U w top j/(w (j+1):ℚ) := by
  let A:=(table w j).A
  let B:=(table w j).B
  let C:=(table w j).C
  let D:=(table w j).D
  let g:=(table w j).g
  have g0 : (g:ℚ)≠0 := by exact_mod_cast (gpos hw j).ne'
  have w0 : (w j:ℚ)≠0 := by exact_mod_cast (hw j).ne'
  have w1 : (w (j+1):ℚ)≠0 := by exact_mod_cast (hw (j+1)).ne'
  cases top <;> simp only [U,table,Bool.false_eq_true,↓reduceIte, Nat.cast_add,Nat.cast_mul]
  all_goals
    change _ = _
    dsimp only [g] at g0
    field_simp


theorem Ubase {w : ℕ→ℕ} (hw:∀ i,0<w i) :
    U w true 0=1 ∧ U w true 1=1 ∧ U w false 1=1 ∧ U w false 2=1 := by
  have h : (w 0:ℚ)≠0 := by exact_mod_cast (hw 0).ne'
  have hh : (w 1:ℚ)≠0 := by exact_mod_cast (hw 1).ne'
  simp [U,table,h,hh]

end SykoraRegular


namespace SykoraRegular
open Finset

theorem Uord {w:ℕ→ℕ} (hw : ∀ j,0<w j) (top:Bool) (j:ℕ) :
    0≤U w top j ∧ U w top j ≤ U w top (j+1) := by
  induction j with
  | zero =>
    have b:=Ubase hw
    cases top
    · simp [U,table,(show (w 0:ℚ)≠0 by exact_mod_cast (hw 0).ne')]
    · rw [b.1,b.2.1];norm_num
  | succ j ih =>
    refine ⟨ih.1.trans ih.2,?_⟩
    rw [stepU hw top j]
    exact le_add_of_nonneg_right (div_nonneg ih.1 (Nat.cast_nonneg _))

theorem Ugt {w:ℕ→ℕ} (hw : ∀ j,0<w j) (top:Bool) {j:ℕ} (hj:1≤j) :
    1 ≤ U w top j := by
  have mono := monotone_nat_of_le_succ (fun i=>(Uord hw top i).2)
  have b:=Ubase hw
  cases top
  · rw [←b.2.2.1];exact mono hj
  · rw [←b.2.1];exact mono hj

theorem slow {w:ℕ→ℕ} (hw : ∀ j,0<w j) (top:Bool) (j:ℕ) :
    1/U w top (j+1)-1/U w top (j+2) ≤ 1/((w (j+1):ℚ)+1) := by
  let u:=U w top (j+1)
  let v:=U w top (j+2)
  let p:ℚ:=w (j+1)
  have hp : 0<p := by dsimp [p]; exact_mod_cast hw (j+1)
  have hu : 1≤u := Ugt hw top (by omega)
  have hv : 0<v := by have := Ugt hw top (by omega : 1≤j+2);dsimp [v];linarith
  have up : v*p ≤ u*(p+1) := by
    dsimp [v,u,p]
    rw [stepU hw top j,add_mul,div_mul_cancel₀ _ (ne_of_gt hp)]
    linarith [(Uord hw top j).2]
  have bound : v ≤ u*(p+1)/p := (le_div_iff₀ hp).mpr up
  have inv := one_div_le_one_div_of_le hv bound
  change 1/u-1/v ≤ 1/(p+1)
  suffices 1/u-1/(u*(p+1)/p) ≤ 1/(p+1) by linarith only [inv,this]
  have u0 : 0<u:=by linarith
  field_simp
  nlinarith

/-- The finite normalization grows by less than the accumulated reciprocals
of the digits increased by one. Both endpoints are numbered absolutely. -/
theorem cost {w:ℕ→ℕ} (hw : ∀ j,0<w j) (top:Bool) (start len:ℕ) (lo : 1 ≤ start) :
    1/U w top start-1/U w top (start+len) ≤
      ∑ j∈range len, 1/((w (start+j):ℚ)+1) := by
  induction len with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ]
    obtain ⟨x,e⟩:=Nat.exists_eq_succ_of_ne_zero (show start+l≠0 by omega)
    have a:=slow hw top x
    change start+l=x+1 at e
    change 1/U w top (x+1)-1/U w top ((x+1)+1) ≤ _ at a
    rw [← e] at a
    change 1/U w top start-1/U w top (start+l+1) ≤ _
    linarith

theorem strict_one {w:ℕ→ℕ} (hw : ∀ j,0<w j) {top:Bool} {s len:ℕ}
    (h : U w top s=1) (prev : 0 < U w top (s-1)) (hs : 0 < s) (hl : 0 < len) :
    1<U w top (s+len) := by
  obtain ⟨z,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hs.ne'
  simp only [Nat.succ_sub_one] at prev
  have first : 1<U w top (z+2) := by
    rw [stepU hw top z,h]
    exact lt_add_of_pos_right _ (div_pos prev (by exact_mod_cast hw (z+1)))
  exact first.trans_le (monotone_nat_of_le_succ (fun j=>(Uord hw top j).2) (by omega))

end SykoraRegular


namespace SykoraRegular
open Finset

theorem quantized {w:ℕ→ℕ} (hw:∀ i,0<w i) (top:Bool) (start len M : ℕ)
    (s0 : 0<start) (l0 : 0<len) (m0 : 0<M)
    (base:U w top start=1) (prev:0<U w top (start-1))
    (dh : ∃ h:ℕ, 0<h ∧ U w top (start+len)*(h:ℚ)=M) :
    2≤M ∧ 1/(M:ℚ) ≤ ∑ j∈range len, 1/((w (start+j):ℚ)+1) := by
  obtain ⟨h,hpos,hm⟩:=dh
  have strict:=strict_one hw base prev s0 l0
  have hpo : (0:ℚ)<h:=by exact_mod_cast hpos
  have lt : (h:ℚ)<M:=by nlinarith [mul_pos (sub_pos.mpr strict) hpo]
  have L : h+1≤M := by exact_mod_cast (show h<M by exact_mod_cast lt)
  refine ⟨by omega,?_⟩
  have c:=cost hw top start len s0
  rw [base,div_one] at c
  apply le_trans _ c
  have Mpos : 0<(M:ℚ):=by exact_mod_cast m0
  have vpos : 0<U w top (start+len):=by linarith
  field_simp
  have lh : (h:ℚ)+1≤M:=by exact_mod_cast L
  nlinarith [mul_nonneg (show 0≤(M:ℚ)-h-1 by linarith) vpos.le]

theorem minimum_digit {w:ℕ→ℕ} (mono:Monotone w) {start len M:ℕ} (mp:0<M)
    (sumcost:1/(M:ℚ) ≤ ∑ j∈range len, 1/((w (start+j):ℚ)+1)) :
    w start+1 ≤ len*M := by
  have b : (∑ j∈range len, 1/((w (start+j):ℚ)+1)) ≤ len*(1/((w start:ℚ)+1)) := by
    have h:=sum_le_sum (s:=range len) (f:=fun j=>1/((w (start+j):ℚ)+1))
      (g:=fun _=>1/((w start:ℚ)+1)) (fun j _=>
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ (mono (Nat.le_add_right start j))))
    simpa using h
  have h:=sumcost.trans b
  have p : 0<(M:ℚ):=by exact_mod_cast mp
  field_simp at h
  rw [Nat.mul_comm]
  exact_mod_cast h

theorem even_restriction {w:ℕ→ℕ} (hw:∀ i,0<w i) (wm:Monotone w)
    (l k t:ℕ) (par:(l+4)%2=0)
    (reg:(table w (l+4)).g*t=2*(table w (l+4)).B*(table w (l+4)).D)
    (rad:let M:=table w (l+4); k*M.C*(M.C*t+2*M.D)=M.A*(M.A*t+2*M.B)) :
    1/(w 0:ℚ)≤ ∑ j∈range (l+1), 1/((w (2+j):ℚ)+1) ∧ w 2+1≤(l+1)*w 0 := by
  let M:=table w (l+4)
  have sig:=signed w (l+4)
  rw [if_pos par] at sig
  obtain ⟨A,B,C,D⟩:=entries hw (l+2)
  obtain ⟨h,e⟩:=even_norm A B C D sig reg rad
  have gp:=gpos hw (l+4)
  have hp : 0 < h := by
    by_contra! z
    have eq : h=0 := by omega
    have f : (table w (l+4)).g=0 := by simpa only [eq,mul_zero] using e
    omega
  have val : U w false (2+(l+1))*(h:ℚ)=w 0 := by
    rw [show 2+(l+1)=l+3 by omega]
    change ((w 0:ℚ)*(table w (l+3)).C/(table w (l+3)).g)*(h:ℚ)=w 0
    have e' : (table w (l+3)).g*w (l+3)=(table w (l+3)).C*w (l+3)*h:=e
    have gg : (table w (l+3)).g=(table w (l+3)).C*h := by
      apply Nat.eq_of_mul_eq_mul_right (hw (l+3));linear_combination e'
    have hgg : ((table w (l+3)).g:ℚ)≠0:=by exact_mod_cast (gpos hw (l+3)).ne'
    field_simp
    exact_mod_cast (show w 0*(table w (l+3)).C*h=w 0*(table w (l+3)).g by rw [gg];ring)
  have base:=Ubase hw
  have prev : 0<U w false (2-1) := by change 0<U w false 1;rw [base.2.2.1];decide
  have q:=quantized hw false 2 (l+1) (w 0) (by decide) (by omega) (hw 0) base.2.2.2 prev ⟨h,hp,val⟩
  exact ⟨q.2,minimum_digit wm (hw 0) q.2⟩

end SykoraRegular

namespace SykoraRegular
open Finset

theorem odd_restriction {w:ℕ→ℕ} (hw:∀ i,0<w i) (wm:Monotone w)
    (l k t s f:ℕ) (par:(l+3)%2≠0) (sp : 0 < s) (sf:Squarefree f) (kk:k=s^2*f)
    (hi : k <(w 0+1)^2)
    (reg:(table w (l+3)).g*t=2*(table w (l+3)).B*(table w (l+3)).D)
    (rad:let M:=table w (l+3); k*M.C*(M.C*t+2*M.D)=M.A*(M.A*t+2*M.B)) :
    2 ≤ s ∧ 1/(s:ℚ)≤ ∑ j∈range (l+1), 1/((w (1+j):ℚ)+1) ∧ w 1+1≤(l+1)*s ∧ f < (l+1)^2 := by
  have sig:=signed w (l+3)
  rw [if_neg par] at sig
  obtain ⟨A,B,C,D⟩:=entries hw (l+1)
  obtain ⟨h,e⟩:=odd_norm A B C D (gpos hw _) sp kk sf sig reg rad
  have gp:=Nat.mul_pos sp (gpos hw (l+3))
  have hp : 0<h := by
    by_contra! z
    have zh : h=0 := by omega
    rw [zh,mul_zero] at e
    omega
  have val : U w true (1+(l+1))*(h:ℚ)=s := by
    rw [show 1+(l+1)=l+2 by omega]
    change ((table w (l+2)).A:ℚ)/(table w (l+2)).g*(h:ℚ)=s
    have e' : s*((table w (l+2)).g*w (l+2))=(table w (l+2)).A*w (l+2)*h:=e
    have gg : s*(table w (l+2)).g=(table w (l+2)).A*h := by
      apply Nat.eq_of_mul_eq_mul_right (hw (l+2));linear_combination e'
    have hgg : ((table w (l+2)).g:ℚ)≠0:=by exact_mod_cast (gpos hw (l+2)).ne'
    field_simp
    exact_mod_cast (show (table w (l+2)).A*h=(table w (l+2)).g*s by rw [←gg,Nat.mul_comm])
  have b:=Ubase hw
  have prev : 0<U w true (1-1) := by change 0<U w true 0;rw [b.1];decide
  have h:=quantized hw true 1 (l+1) s (by decide) (by omega) sp b.2.1 prev ⟨h,hp,val⟩
  have h1:=minimum_digit wm sp h.2
  refine ⟨h.1,h.2,h1,?_⟩
  have bound : w 0+1 ≤ (l+1)*s := (Nat.succ_le_succ (wm (by decide : 0≤1))).trans h1
  have ur := Nat.pow_le_pow_left bound 2
  have p : 0<s^2 := by positivity
  rw [kk] at hi
  apply Nat.lt_of_mul_lt_mul_left (a:=s^2)
  calc s^2*f < (w 0+1)^2 := hi
       _ ≤ ((l+1)*s)^2 := ur
       _ = s^2 * (l+1)^2 := by ring

/-- The first even length left in the official H1 has no solutions at all. -/
theorem no_four {w:ℕ→ℕ} (hw:∀ i,0<w i) (wm:Monotone w) (k t:ℕ)
    (reg:(table w 4).g*t=2*(table w 4).B*(table w 4).D)
    (rad:let M:=table w 4; k*M.C*(M.C*t+2*M.D)=M.A*(M.A*t+2*M.B)) : False := by
  have b:=(even_restriction hw wm 0 k t (by decide) reg rad).2
  have L:=wm (by decide : 0≤2)
  simp at b
  omega
end SykoraRegular

namespace SykoraRegular

/-- Reindex a finite registered integer word as positive naturals, extending it
by its final digit. The chosen extension never enters a finite hypothesis. -/
def extend (w:ℕ→ℤ) (n i : ℕ) := (w (min i (n-1))).toNat

theorem bridge {m n : ℕ} (w A B C D : ℕ → ℤ) (hn:0<n) (h0:w 0=m)
    (word:∀ i<n, 0<w i ∧ (i+1<n → w i≤w (i+1)))
    (init:A 0=1 ∧ B 0=0 ∧ C 0=0 ∧ D 0=1)
    (rec:∀ i<n,A (i+1)=A i*w i+B i ∧ B (i+1)=A i*w i ∧
      C (i+1)=C i*w i+D i ∧ D (i+1)=C i*w i) :
    let v:=extend w n
    (∀ i,0<v i) ∧ Monotone v ∧ v 0=m ∧
    (∀ i<n,(v i:ℤ)=w i) ∧
    (∀ i≤n, A i=((table v i).A:ℤ) ∧ B i=((table v i).B:ℤ) ∧
      C i=((table v i).C:ℤ) ∧ D i=((table v i).D:ℤ)) := by
  let v:=extend w n
  have pos (i:ℕ) : 0<v i := by
    have h:0<w (min i (n-1)) := (word _ (by omega)).1
    dsimp [v,extend];omega
  have veq {i} (hi:i<n) : (v i:ℤ)=w i := by
    dsimp [v,extend]
    rw [min_eq_left (by omega),Int.toNat_of_nonneg (word i hi).1.le]
  have mon : Monotone v := monotone_nat_of_le_succ (by
    intro i
    by_cases h : i+1 < n
    · exact_mod_cast (show (v i:ℤ) ≤ v (i+1) by rw [veq (by omega),veq h];exact (word i (by omega)).2 h)
    · dsimp [v,extend];rw [min_eq_right (by omega),min_eq_right (by omega)])
  have mv : v 0=m := by exact_mod_cast ((veq hn).trans h0)
  refine ⟨pos,mon,mv,fun _ hi=>veq hi,?_⟩
  intro i hi
  induction i with
  | zero => simpa [table] using init
  | succ i ih =>
    obtain ⟨a,b,c,d⟩ := rec i (by omega)
    obtain ⟨at',bt,ct,dt⟩ := ih (by omega)
    have e : (v i:ℤ)=w i := veq (by omega)
    simpa only [table,Nat.cast_mul,Nat.cast_add,←at',←bt,←ct,←dt,←e,v] using
      (show A (i+1)=A i*w i+B i ∧ B (i+1)=A i*w i ∧
        C (i+1)=C i*w i+D i ∧ D (i+1)=C i*w i from ⟨a,b,c,d⟩)

theorem determinant_abs {w:ℕ→ℕ} (n:ℕ) :
    let M:=table w n
    |(M.A:ℤ)*M.D-M.B*M.C|=(M.g:ℤ) := by
  dsimp only
  have h:=signed w n
  split_ifs at h
  · have e : ((table w n).A:ℤ)*(table w n).D=(table w n).B*(table w n).C+(table w n).g :=by exact_mod_cast h
    rw [e];simp
  · have e : ((table w n).B:ℤ)*(table w n).C=(table w n).A*(table w n).D+(table w n).g :=by exact_mod_cast h
    rw [e];simp

end SykoraRegular

namespace SykoraRegular
open Finset

/-- Restrictions on the original integer arrays and distinguished quotient of
the terminal-word test. Neither the other terminal divisibility nor t < q is
needed for these restrictions. -/
theorem signed_cutoffs {m d n : ℕ} (w A B C D : ℕ → ℤ) (hd:d≤2*m) (hn:3≤n)
    (h0:w 0=m)
    (word:∀ i<n, 0<w i ∧ (i+1<n → w i≤w (i+1)))
    (init:A 0=1 ∧ B 0=0 ∧ C 0=0 ∧ D 0=1)
    (rec:∀ i<n,A (i+1)=A i*w i+B i ∧ B (i+1)=A i*w i ∧
      C (i+1)=C i*w i+D i ∧ D (i+1)=C i*w i) :
    let G:=2*B n*D n
    let δ:=|A n*D n-B n*C n|
    let t:=G/δ
    δ∣G → w (n-1)≤t →
    ((m^2+d:ℕ):ℤ)*C n*(C n*t+2*D n)=A n*(A n*t+2*B n) →
    (n%2=0 → n≠4 ∧ w 2+1≤((n-3)*m:ℕ) ∧
      1/(m:ℚ)≤ ∑ j∈range (n-3), 1/((w (2+j):ℚ)+1)) ∧
    (n%2≠0 → ∀ (s f : ℕ), 0<s → Squarefree f → (m^2+d = s^2*f) →
      (2 ≤ s) ∧ w 1+1≤((n-2)*s:ℕ) ∧ f<(n-2)^2 ∧
      1/(s:ℚ)≤ ∑ j∈range (n-2), 1/((w (1+j):ℚ)+1)) := by
  intro G δ t hdiv hwt hrad
  let v:=extend w n
  obtain ⟨pos,mono,hv,veq,tab⟩:=bridge w A B C D (by omega) h0 word init rec
  obtain ⟨ha,hb,hc,hD⟩:=tab n (by omega)
  have hg : δ=((table v n).g:ℤ) :=by
    dsimp [δ];rw [ha,hb,hc,hD];exact determinant_abs n
  have tpos : 0≤t:= le_trans (word (n-1) (by omega)).1.le hwt
  let u:=t.toNat
  have hu:(u:ℤ)=t:= Int.toNat_of_nonneg tpos
  have reg : (table v n).g*u=2*(table v n).B*(table v n).D :=by
    have h:δ*t=G:=by rw [mul_comm];exact Int.ediv_mul_cancel hdiv
    dsimp only [G] at h
    rw [hg,←hu,hb,hD] at h
    exact_mod_cast h
  have rad : let M:=table v n; (m^2+d)*M.C*(M.C*u+2*M.D)=M.A*(M.A*u+2*M.B):=by
    rw [ha,hb,hc,hD,←hu] at hrad
    exact_mod_cast hrad
  have costeq (a b:ℕ) (endp:a+b≤n) :
      (∑j∈range b, 1/((v (a+j):ℚ)+1))= ∑j∈range b,1/((w (a+j):ℚ)+1):=by
    apply sum_congr rfl
    intro j hj
    have bj:=mem_range.mp hj
    have h:((v (a+j)):ℚ)=w (a+j):=by exact_mod_cast veq _ (by omega)
    rw [h]
  constructor
  · intro par
    let l:=n-4
    have en : l+4=n:=by dsimp [l];omega
    have b:=even_restriction (w:=v) pos mono l (m^2+d) u (by rwa [en]) (by simpa only [en] using reg) (by simpa only [en] using rad)
    have w2:((v 2):ℤ)=w 2:=veq _ (by omega)
    have el:l+1=n-3:=by omega
    rw [el] at b
    change v 0=m at hv
    rw [hv] at b
    refine ⟨?_,?_,?_⟩
    · intro eq
      have h := b.2
      rw [eq] at h
      simp at h
      have h':v 0≤v 2:=mono (by decide : 0≤2)
      omega
    · rw [←w2];exact_mod_cast b.2
    · rw [←costeq 2 (n-3) (by omega)];exact b.1
  · intro par s f sp sf k
    let l:=n-3
    have en:l+3=n:=by dsimp [l];omega
    change v 0=m at hv
    have hi:m^2+d<(v 0+1)^2:=by rw [hv];nlinarith
    have b:=odd_restriction (w:=v) pos mono l (m^2+d) u s f (by rwa [en]) sp sf k hi (by simpa only [en] using reg) (by simpa only [en] using rad)
    have el:l+1=n-2:=by omega
    rw [el] at b
    have w1:((v 1):ℤ)=w 1:=veq _ (by omega)
    refine ⟨b.1,?_,b.2.2.2,?_⟩
    · rw [←w1];exact_mod_cast b.2.2.1
    · rw [←costeq 1 (n-2) (by omega)];exact b.2.1
end SykoraRegular
#print axioms SykoraRegular.signed_cutoffs

