import Distinguished

/-!
STATUS: PARTIAL. Prime-by-prime restrictions on the distinguished terminal
words in the Sykora–Blažys square-root Engel test, in the notation of #124488.
The residue argument is applied to positive continuants of both parities.
The final theorem accepts the registered finite integer arrays and quotient.
-/

namespace SykoraRegular
open Finset
def evprod (a:ℕ→ℕ) : ℕ→ℕ
  | 0=>a 0
  | j+1=>evprod a j*a (2*j+2)

/-- `V 0=V 1=1`; after processing the digit `a i` the new value is `V (i+2)`. -/
theorem pair_norm {a:ℕ→ℕ} (pos:∀ i,0<a i) (V:ℕ→ℚ) (v0:V 0=1) (v1:V 1=1)
    (step:∀ i,V (i+2)=V (i+1)+V i/a i) (p j:ℕ) [Fact p.Prime]
    (divide:∀ i≤j,p∣a (2*i))
    (loc:∀ i<j,padicNorm p ((a (2*i+2):ℚ)/a (2*i+1))≤1) :
    padicNorm p ((evprod a j:ℚ)*V (2*j+2))=1 ∧
    padicNorm p ((evprod a j:ℚ)*V (2*j+1))<1 := by
  have small {x:ℕ} (dv:p∣x) : padicNorm p (x:ℚ)<1 := by
    exact (padicNorm.nat_lt_one_iff (p:=p) x).mpr dv
  induction j with
  | zero =>
    have dn := small (divide 0 (by omega))
    have eq : (a 0:ℚ)*V 2=a 0+1 := by
      rw [step 0,v1,v0];have hp:(a 0:ℚ)≠0:=by exact_mod_cast (pos 0).ne'
      field_simp
    simp only [Nat.mul_zero,Nat.zero_add,evprod,eq,v1,mul_one]
    rw [padicNorm.add_eq_max_of_ne (by simpa using dn.ne),padicNorm.one,max_eq_right dn.le]
    exact ⟨rfl,dn⟩
  | succ j ih =>
    obtain ⟨o,e⟩ := ih (fun i hi=>divide i (by omega)) (fun i hi=>loc i (by omega))
    let y:=a (2*j+2)
    let x:=a (2*j+1)
    let D:ℚ:=evprod a j
    let O:=D*V (2*j+2)
    let E:=D*V (2*j+1)
    change padicNorm p O=1 at o
    change padicNorm p E<1 at e
    have yn : padicNorm p y<1:=small (by simpa [y,Nat.mul_add] using divide (j+1) (by omega))
    have x0:(x:ℚ)≠0:=by exact_mod_cast (pos (2*j+1)).ne'
    have y0:(y:ℚ)≠0:=by exact_mod_cast (pos (2*j+2)).ne'
    have vr:=step (2*j+1)
    have vr':=step (2*j+2)
    let E':ℚ:=y*O+(y/x)*E
    have e1:D*y*V (2*j+3)=E' := by
      rw [show 2*j+3=(2*j+1)+2 by omega,vr]
      dsimp [E',O,E,x,y,D] at *
      field_simp
    have o1:D*y*V (2*j+4)=E'+O := by
      rw [←e1,show 2*j+4=(2*j+2)+2 by omega,vr']
      dsimp [O,x,y] at *
      field_simp
    have e' : padicNorm p E'<1 := by
      apply lt_of_le_of_lt padicNorm.nonarchimedean
      rw [max_lt_iff,padicNorm.mul _ O,padicNorm.mul _ E,o,mul_one]
      refine ⟨yn,?_⟩
      exact lt_of_le_of_lt (mul_le_of_le_one_left (padicNorm.nonneg _) (loc j (by omega))) e
    have eq : padicNorm p (E'+O)=1:= by
      rw [padicNorm.add_eq_max_of_ne (by rw [o];exact e'.ne),o,max_eq_right e'.le]
    have ep : (evprod a (j+1):ℚ)=D*y:=by simp [evprod,D,y]
    rw [ep,show 2*(j+1)+2=2*j+4 by omega,show 2*(j+1)+1=2*j+3 by omega,o1,e1]
    exact ⟨eq,e'⟩

theorem pair_divisor {a:ℕ→ℕ} (pos:∀ i,0<a i) (V:ℕ→ℚ) (v0:V 0=1) (v1:V 1=1)
    (step:∀ i,V (i+2)=V (i+1)+V i/a i) (p j h M:ℕ) [Fact p.Prime]
    (divide:∀ i≤j,p∣a (2*i))
    (loc:∀ i<j,padicNorm p ((a (2*i+2):ℚ)/a (2*i+1))≤1)
    (eq:V (2*j+2)*h=M) : p^(padicValNat p (evprod a j)) ∣ h := by
  let D:=evprod a j
  have hd : 0<D:=by
    dsimp [D];clear eq loc divide
    induction j with
    | zero=>exact pos 0
    | succ j ih=>exact Nat.mul_pos ih (pos _)
  have o:padicNorm p ((D:ℚ)*V (2*j+2))=1 := (pair_norm pos V v0 v1 step p j divide loc).1
  have he:((D:ℚ)*V (2*j+2))*h=D*(M:ℚ):=by rw [mul_assoc,eq]
  have hh:=congrArg (padicNorm p) he
  rw [padicNorm.mul _ (h:ℚ),padicNorm.mul _ (M:ℚ),o,one_mul] at hh
  have hle : padicNorm p (h:ℚ)≤padicNorm p (D:ℚ) := by
    rw [hh];exact mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_nat (p:=p) _)
  have dnorm:=padicNorm.eq_zpow_of_nonzero (p:=p) (show (D:ℚ)≠0 by exact_mod_cast hd.ne')
  rw [padicValRat.of_nat] at dnorm
  have hdiv : ((p^(padicValNat p D):ℕ):ℤ)∣(h:ℤ) := (padicNorm.dvd_iff_norm_le (p:=p)).mpr (by simpa [dnorm] using hle)
  exact_mod_cast hdiv
theorem pair_valuation {a:ℕ→ℕ} (pos:∀ i,0<a i) (V:ℕ→ℚ) (v0:V 0=1) (v1:V 1=1)
    (step:∀ i,V (i+2)=V (i+1)+V i/a i) (p j h M:ℕ) [Fact p.Prime]
    (hp:0<h) (mpos:0<M) (divide:∀ i≤j,p∣a (2*i))
    (loc:∀ i<j,padicValNat p (a (2*i+1))≤padicValNat p (a (2*i+2)))
    (eq:V (2*j+2)*h=M) :
    padicValNat p h=padicValNat p M+padicValNat p (evprod a j) := by
  let D:=evprod a j
  have d0:0<D:=by
    dsimp [D]; clear divide loc eq
    induction j with
    | zero=>exact pos 0
    | succ i ih=>exact Nat.mul_pos ih (pos _)
  have pr:0<(p:ℚ):=by exact_mod_cast (Fact.out : p.Prime).pos
  have p1:1<(p:ℚ):=by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lc (i:ℕ) (hi:i<j) : padicNorm p ((a (2*i+2):ℚ)/a (2*i+1))≤1 :=by
    have nz (i:ℕ):(a i:ℚ)≠0:=by exact_mod_cast (pos i).ne'
    rw [padicNorm.div,div_le_one (lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero (nz _)))),
      padicNorm.eq_zpow_of_nonzero (nz _),padicNorm.eq_zpow_of_nonzero (nz _),padicValRat.of_nat,padicValRat.of_nat]
    apply zpow_le_zpow_right₀ p1.le
    exact neg_le_neg (by exact_mod_cast loc i hi)
  have o:padicNorm p ((D:ℚ)*V (2*j+2))=1 := (pair_norm pos V v0 v1 step p j divide lc).1
  have he:((D:ℚ)*V (2*j+2))*h=(D*M:ℕ) :=by push_cast;rw [mul_assoc,eq]
  have e:=congrArg (padicNorm p) he
  rw [padicNorm.mul _ (h:ℚ),o,one_mul,padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hp.ne'),
    padicNorm.eq_zpow_of_nonzero (by exact_mod_cast (Nat.mul_pos d0 mpos).ne'),padicValRat.of_nat,padicValRat.of_nat] at e
  have z := (zpow_right_inj₀ pr p1.ne').mp e
  rw [padicValNat.mul d0.ne' mpos.ne'] at z
  dsimp [D] at z
  omega

/-- Product obstruction, given the weaker whole-digit divisibilities. -/
theorem pair_chain {a:ℕ→ℕ} (pos:∀ i,0<a i) (V:ℕ→ℚ) (v0:V 0=1) (v1:V 1=1)
    (step:∀ i,V (i+2)=V (i+1)+V i/a i) (j h M:ℕ)
    (divide:∀ i≤j,a 0∣a (2*i))
    (pairs:∀ i<j,a (2*i+1)∣a (2*i+2))
    (eq:V (2*j+2)*h=M) : a 0 ∣ h := by
  have da : a 0∣evprod a j :=by
    clear eq divide pairs
    induction j with
    | zero=>exact dvd_refl _
    | succ i ih=>exact dvd_mul_of_dvd_left ih _
  have dp : 0<evprod a j:=by
    clear eq divide pairs da
    induction j with
    | zero=>exact pos 0
    | succ i ih=>exact Nat.mul_pos ih (pos _)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k prime d
  let : Fact p.Prime := ⟨prime⟩
  by_cases kp:k=0
  · simp [kp]
  have pa:p∣a 0:= (dvd_pow_self _ kp).trans d
  have loc (i:ℕ) (hi:i<j):padicNorm p ((a (2*i+2):ℚ)/a (2*i+1))≤1:=by
    obtain ⟨t,e⟩:=pairs i hi
    have nz:(a (2*i+1):ℚ)≠0:=by exact_mod_cast (pos _).ne'
    rw [e,Nat.cast_mul,mul_div_cancel_left₀ _ nz]
    exact padicNorm.of_nat _
  have dh:=pair_divisor pos V v0 v1 step p j h M (fun i hi=>pa.trans (divide i hi)) loc eq
  have ord := (padicValNat_dvd_iff_le (p:=p) dp.ne').mp (d.trans da)
  exact (pow_dvd_pow _ ord).trans dh
end SykoraRegular

namespace SykoraRegular

theorem even_quant {w:ℕ→ℕ} (hw:∀ i,0<w i) 
    (l k t:ℕ) (par:(l+4)%2=0)
    (reg:(table w (l+4)).g*t=2*(table w (l+4)).B*(table w (l+4)).D)
    (rad:let M:=table w (l+4); k*M.C*(M.C*t+2*M.D)=M.A*(M.A*t+2*M.B)) :
    ∃ h:ℕ, 0<h ∧ U w false (2+(l+1))*(h:ℚ)=w 0 := by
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
  exact ⟨h,hp,val⟩

theorem odd_quant {w:ℕ→ℕ} (hw:∀ i,0<w i) 
    (l k t s f:ℕ) (par:(l+3)%2≠0) (sp : 0 < s) (sf:Squarefree f) (kk:k=s^2*f)
    (reg:(table w (l+3)).g*t=2*(table w (l+3)).B*(table w (l+3)).D)
    (rad:let M:=table w (l+3); k*M.C*(M.C*t+2*M.D)=M.A*(M.A*t+2*M.B)) :
    ∃ h:ℕ, 0<h ∧ U w true (1+(l+1))*(h:ℚ)=s  := by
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
  exact ⟨h,hp,val⟩

/-- One common denominator for the prime-power obstructions on the physical
digits. Here the interior starts at digit b+1 and has odd length 2*j+1. -/
theorem word_prime {w:ℕ→ℕ} (hw:∀ i,0<w i) (top:Bool) (b j M:ℕ)
    (base0:U w top b=1) (base1:U w top (b+1)=1)
    (sat:∃ h:ℕ, 0<h ∧ U w top (b+2*j+2)*(h:ℚ)=M) :
    let a:=fun i=>w (b+1+i)
    ∃ h:ℕ, 0<h ∧ h<M ∧
      (∀ (p:ℕ) [Fact p.Prime], (∀ i≤j,p∣a (2*i)) →
       (∀ i<j,padicValNat p (a (2*i+1))≤padicValNat p (a (2*i+2))) →
       padicValNat p h=padicValNat p M+padicValNat p (evprod a j)) ∧
      ((∀ i≤j,a 0∣a (2*i)) → (∀ i<j,a (2*i+1)∣a (2*i+2)) → a 0∣h) := by
  obtain ⟨h,hp,val⟩:=sat
  let a:=fun i=>w (b+1+i)
  let V:=fun i=>U w top (b+i)
  have step (i:ℕ):V (i+2)=V (i+1)+V i/a i:=by
    dsimp [V,a]
    simpa only [Nat.add_assoc,Nat.add_comm 1 i] using stepU hw top (b+i)
  have gt : 1<U w top (b+2*j+2):= by
    have ha : (0:ℚ)<U w top (b+1-1):=by simp [base0]
    have h':=strict_one hw base1 ha (by omega) (show 0<2*j+1 by omega)
    simpa only [show b+1+(2*j+1)=b+2*j+2 by omega] using h'
  have hp' : (0:ℚ)<h:=by exact_mod_cast hp
  have lt : (h:ℚ)<M:=by nlinarith [mul_pos (sub_pos.mpr gt) hp']
  have e : V (2*j+2)*h=M :=by simpa [V,Nat.add_assoc] using val
  have aa : ∀ i,0<a i:=fun _=>hw _
  have v0:V 0=1:=by simpa [V] using base0
  have v1:V 1=1:=base1
  refine ⟨h,hp,by exact_mod_cast lt,?_,?_⟩
  · intro p prime dv pair
    exact pair_valuation aa V v0 v1 step p j h M hp (by exact_mod_cast (show (0:ℚ)<M from hp'.trans lt)) dv pair e
  · intro dv pair
    exact pair_chain aa V v0 v1 step j h M dv pair e

/-- A balanced interior cannot support an even distinguished integer terminal word. -/
theorem no_paired_even {w:ℕ→ℕ} (hw:∀ i,0<w i) (wm:Monotone w) (j k t:ℕ)
    (reg:(table w (2*j+4)).g*t=2*(table w (2*j+4)).B*(table w (2*j+4)).D)
    (rad:let M:=table w (2*j+4); k*M.C*(M.C*t+2*M.D)=M.A*(M.A*t+2*M.B))
    (dv:∀ i≤j,w 2∣w (2+2*i)) (pair:∀ i<j,w (2+(2*i+1))∣w (2+(2*i+2))) : False := by
  have q:=even_quant hw (2*j) k t (by omega) reg rad
  have b:=Ubase hw
  obtain ⟨h,hp,lt,_,endp⟩:=word_prime hw false 1 j (w 0) b.2.2.1 b.2.2.2 (by simpa only [show 1+2*j+2=2+(2*j+1) by omega] using q)
  have d:w 2∣h:=endp dv pair
  have v:=Nat.le_of_dvd hp d
  have le:=wm (by decide : 0≤2)
  omega

theorem no_paired_odd {w:ℕ→ℕ} (hw:∀ i,0<w i) (wm:Monotone w) (j k t s f:ℕ)
    (sp:0<s) (sf:Squarefree f) (kk:k=s^2*f) (hi:k<(w 0+1)^2)
    (reg:(table w (2*j+3)).g*t=2*(table w (2*j+3)).B*(table w (2*j+3)).D)
    (rad:let M:=table w (2*j+3); k*M.C*(M.C*t+2*M.D)=M.A*(M.A*t+2*M.B))
    (dv:∀ i≤j,w 1∣w (1+2*i)) (pair:∀ i<j,w (1+(2*i+1))∣w (1+(2*i+2))) : False := by
  have q:=odd_quant hw (2*j) k t s f (by omega) sp sf kk reg rad
  have b:=Ubase hw
  obtain ⟨h,hp,lt,_,endp⟩:=word_prime hw true 0 j s b.1 b.2.1 (by simpa only [show 0+2*j+2=1+(2*j+1) by omega] using q)
  have d:w 1∣h:=endp dv pair
  have v:=Nat.le_of_dvd hp d
  have le:=wm (by decide : 0≤1)
  have fp : 0<f:=Nat.pos_of_ne_zero sf.ne_zero
  have sb : w 0+1 ≤ s :=by omega
  nlinarith [Nat.mul_le_mul_left (s^2) fp,Nat.pow_le_pow_left sb 2]
end SykoraRegular
#print axioms SykoraRegular.no_paired_even
#print axioms SykoraRegular.no_paired_odd

namespace SykoraRegular
theorem signed_pair_exclusion {m d n : ℕ} (w A B C D : ℕ → ℤ) (positive:0<d) (hd:d≤2*m) (hn:3≤n)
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
    ∀ b j:ℕ, (b=1 ∨ b=2) → n=b+2*j+2 →
      (∀ i≤j, w b∣w (b+2*i)) → (∀ i<j,w (b+(2*i+1))∣w (b+(2*i+2))) → False := by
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
  intro b j which len divide pairs
  have transport (i k:ℕ) (hi:i<n) (hk:k<n) (e:w i∣w k) : v i∣v k:=by
    have q:(v i:ℤ)∣(v k:ℤ):=by rw [veq i hi,veq k hk];exact e
    exact_mod_cast q
  have dv (i:ℕ) (hi:i≤j):v b∣v (b+2*i):=transport _ _ (by omega) (by omega) (divide i hi)
  have pv (i:ℕ) (hi:i<j):v (b+(2*i+1))∣v (b+(2*i+2)):=transport _ _ (by omega) (by omega) (pairs i hi)
  rcases which with rfl|rfl
  · have en:2*j+3=n:=by omega
    have kp : 0 < m^2+d :=by omega
    obtain ⟨f,s,_,sp,kk,sf⟩:=Nat.sq_mul_squarefree_of_pos kp
    have hi:m^2+d<(v 0+1)^2:=by change v 0=m at hv;rw [hv];nlinarith
    exact no_paired_odd pos mono j (m^2+d) u s f sp sf kk.symm hi (by simpa only [en] using reg) (by simpa only [en] using rad) dv pv
  · have en:2*j+4=n:=by omega
    exact no_paired_even pos mono j (m^2+d) u (by simpa only [en] using reg) (by simpa only [en] using rad) dv pv
end SykoraRegular
#print axioms SykoraRegular.signed_pair_exclusion
