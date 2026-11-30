import TerminalField

namespace SykoraTerminal
open OMA.S_oeis_a233592

/-- An integer square kq/(q+4) is incompatible with any irregular ending,
for either parity and without a bound on the preperiod. -/
theorem square_ratio {k n q M:ℕ} (hk:1≤k) (hs:¬IsSquare k)
    (digit:b k n=q) (per:∃ p > 0, ∀ j ≥ n,b k (j+p)=b k j)
    (ratio:k*q=M^2*(q+4)) :
    ∃ j:ℕ,q=2*j ∧ b k 0=M ∧ b k 1=j ∧ ∀ t≥2,b k t=q :=by
  have qp:0<q:=by have v:=Sykora.digit_pos hk hs n;rw [digit] at v;exact_mod_cast v
  have mp:0<M:=by
    by_contra! e
    have e':M=0:=by omega
    rw [e'] at ratio
    simp [Nat.ne_of_gt qp,show k≠0 by omega] at ratio
  have upper: k<(q+1)^2:=(SykoraForm.terminal_field hk hs digit per).1
  have Mq:M<q:=by
    by_contra! ge
    have z:q^2≤M^2:=Nat.pow_le_pow_left ge _
    nlinarith [Nat.mul_le_mul_right (q+4) z,Nat.mul_lt_mul_of_pos_right upper qp]
  have bound (i:ℕ):b k i≤q:=by
    obtain ⟨p,hp,H⟩:=per
    have stable (t:ℕ):b k (n+t*p)=q:=by
      induction t with
      | zero=>simpa using digit
      | succ t ih=>rw [Nat.succ_mul,←Nat.add_assoc,H _ (by omega),ih]
    exact (Sykora.digit_mono hk hs (by nlinarith : i≤n+i*p)).trans (le_of_eq (stable i))
  let z:=r k 0
  have zpos:0<z:=lt_of_lt_of_le zero_lt_one (Sykora.orbit hk hs 0).2
  have zs:z^2=(k:ℝ):=Real.sq_sqrt (by positivity)
  have qr:0<(q:ℝ):=by exact_mod_cast qp
  have mr:0<(M:ℝ):=by exact_mod_cast mp
  have rat:(k:ℝ)*q=(M:ℝ)^2*(q+4):=by exact_mod_cast ratio
  have sq:(z^2-(M:ℝ)^2)*q=4*M^2:=by rw [zs];linear_combination rat
  have low:(M:ℝ)<z:=by
    by_contra! he
    nlinarith [mul_nonpos_of_nonpos_of_nonneg
      (show z^2-(M:ℝ)^2≤0 by nlinarith [sq_le_sq' (by linarith : -(M:ℝ)≤z) he]) qr.le]
  have near:(q:ℝ)*(z-M)<2*M:=by
    apply (mul_lt_mul_iff_right₀ (show 0<z+(M:ℝ) by linarith)).mp
    nlinarith [mul_pos mr (sub_pos.mpr low)]
  have small:2*M≤q:=by
    by_contra! large
    have gap: q*(M+1)^2<k*q := by nlinarith [Nat.mul_le_mul_left (2*M) large]
    have above:M+1<z:=by
      have gg:(M+1)^2<k:=(Nat.mul_lt_mul_right qp).mp (by simpa [Nat.mul_comm] using gap)
      have gg':((M:ℝ)+1)^2<k:=by exact_mod_cast gg
      nlinarith [sq_nonneg (z-((M:ℝ)+1))]
    have less:z<(M:ℝ)+2:=by
      by_contra! h
      nlinarith [mul_nonneg qr.le (show 0≤z-M-2 by linarith),show (M:ℝ)<q by exact_mod_cast Mq]
    have floor:b k 0=M+1:=by
      apply Int.floor_eq_iff.mpr
      push_cast
      change (M:ℝ)+1≤z ∧ z<(M:ℝ)+1+1
      exact ⟨above.le,by linarith⟩
    have bx:=bound 1
    have bx':r k 1 < (q:ℝ)+1:=lt_of_lt_of_le (Int.lt_floor_add_one _) (by
      change (b k 1:ℝ)+1≤(q:ℝ)+1
      have e:(b k 1:ℝ)≤q:=by exact_mod_cast bx
      linarith)
    change (↑(b k 0):ℝ)/(z-b k 0)<(q:ℝ)+1 at bx'
    rw [floor] at bx'
    push_cast at bx'
    have bxx:=(div_lt_iff₀ (show 0<z-((M:ℝ)+1) by linarith)).mp bx'
    nlinarith [show (M:ℝ)<q by exact_mod_cast Mq]
  have z1:z<(M:ℝ)+1:=by
    by_contra! hn
    nlinarith [mul_nonneg qr.le (show 0≤z-M-1 by linarith),show 2*(M:ℝ)≤q by exact_mod_cast small]
  have f0:b k 0=M:=by
    apply Int.floor_eq_iff.mpr
    exact ⟨by exact_mod_cast low.le,by exact_mod_cast z1⟩
  let x:=r k 1
  have fx:x=(M:ℝ)/(z-M):=by
    change (↑(b k 0):ℝ)/(z-b k 0)=_
    rw [f0];norm_cast
  have xx:4*x^2=2*(q:ℝ)*x+q:=by
    rw [fx]
    field_simp [ne_of_gt (sub_pos.mpr low)]
    linear_combination -sq
  have px:0<x:=lt_of_lt_of_le zero_lt_one (Sykora.orbit hk hs 1).2
  have odd_false:¬Odd q:=by
    rintro ⟨w,hw⟩
    have qw:(q:ℝ)=2*w+1:=by exact_mod_cast hw
    have wp:0<w:=by omega
    have wr:0<(w:ℝ):=by exact_mod_cast wp
    have rel:(x-w)*(4*x+2)=4*x+1:=by rw [qw] at xx;linear_combination xx
    have del:0<x-(w:ℝ):=by
      apply (mul_pos_iff_of_pos_right (show 0<4*x+2 by linarith)).mp
      rw [rel];linarith
    have du:x<(w:ℝ)+1:=by
      by_contra! hn
      nlinarith [mul_nonneg (show 0≤x-w-1 by linarith) (show 0≤4*x+2 by linarith)]
    have digit1:b k 1=w:=Int.floor_eq_iff.mpr ⟨by exact_mod_cast (show (w:ℝ)≤x by linarith),by exact_mod_cast du⟩
    let y:=r k 2
    have yy:y=(w:ℝ)+w/(4*x+1):=by
      change (↑(b k 1):ℝ)/(x-b k 1)=_
      rw [digit1];push_cast;field_simp [ne_of_gt del,ne_of_gt (show 0<4*x+1 by linarith)]
      linear_combination -rel
    have part:0<(w:ℝ)/(4*x+1):=by positivity
    have su:(w:ℝ)/(4*x+1)<1:=(div_lt_one (by linarith)).mpr (by linarith)
    have digit2:b k 2=w:=by
      apply Int.floor_eq_iff.mpr
      change _≤y ∧ y<_
      rw [yy];push_cast;constructor <;> linarith
    have third:r k 3=4*x+1:=by
      change (↑(b k 2):ℝ)/(y-b k 2)=_
      rw [digit2,yy];push_cast;field_simp;ring
    have s3: q < b k 3 := by
      apply Int.add_one_le_iff.mp
      apply Int.le_floor.mpr
      rw [third];push_cast
      have one:(1:ℝ)≤w:=by exact_mod_cast wp
      linarith
    exact (not_lt_of_ge (bound 3)) s3
  obtain ⟨j,jj⟩:=Nat.not_odd_iff_even.mp odd_false
  have qj:q=2*j:=by omega
  let d:=k-M^2
  have g:M^2<k:=by
    have h: (M^2:ℝ)<k:=by nlinarith [mul_pos (sub_pos.mpr low) (show 0<z+(M:ℝ) by linarith)]
    exact_mod_cast h
  have kk:k=M^2+d:=by dsimp [d];omega
  have dpos:0<d:=by dsimp [d];omega
  have cap:d≤2*M:=by
    have e:(k:ℝ)<((M:ℝ)+1)^2:=by nlinarith [sq_lt_sq' (by linarith : -((M:ℝ)+1)<z) z1]
    have e':k<(M+1)^2:=by exact_mod_cast e
    nlinarith
  have dj:d*j=2*M^2:=by
    rw [qj,kk] at ratio
    nlinarith
  obtain ⟨h0,h1,tail⟩:=Sykora.explicit_two dpos cap dj
  rw [←kk] at h0 h1 tail
  exact ⟨j,qj,h0,h1,fun t ht=>qj ▸ tail t ht⟩
end SykoraTerminal
#print axioms SykoraTerminal.square_ratio

namespace SykoraTerminal
open OMA.S_oeis_a233592

theorem squarefree_terminal {k n q:ℕ} (hk:1≤k) (hs:¬IsSquare k)
    (digit:b k n=q) (per:∃ p > 0, ∀ j ≥ n,b k (j+p)=b k j)
    (hf:Squarefree (q+4)) :
    ∃ M j:ℕ,q=2*j ∧ k=M^2+2*M^2/j ∧ b k 0=M ∧ b k 1=j ∧ ∀ t≥2,b k t=q :=by
  obtain ⟨W,eqn⟩:=(SykoraForm.terminal_field hk hs digit per).2
  have div:(q+4)∣W:= (hf.dvd_pow_iff_dvd (n:=2) (by decide)).mp
    ⟨k*q,by rw [pow_two,←eqn];ring⟩
  obtain ⟨M,hM⟩:=div
  rw [hM] at eqn
  have ratio:k*q=M^2*(q+4):=by
    apply Nat.eq_of_mul_eq_mul_right (show 0<q+4 by omega)
    linear_combination eqn
  obtain ⟨j,qj,h0,h1,tail⟩:=square_ratio hk hs digit per ratio
  have jp:0<j:=by
    have pos:=Sykora.digit_pos hk hs n
    rw [digit,qj] at pos
    exact_mod_cast (by omega : (0:ℤ)<j)
  have a:M^2≤k:=by
    by_contra! ne
    rw [qj] at ratio
    nlinarith [Nat.mul_lt_mul_of_pos_right ne jp]
  have v:(k-M^2)*j=2*M^2:=by
    have kk:=Nat.sub_add_cancel a
    rw [qj] at ratio
    nlinarith [congrArg (fun t:ℕ=>t*j) kk]
  exact ⟨M,j,qj,by rw [←v,Nat.mul_div_cancel _ jp];omega,h0,h1,tail⟩
end SykoraTerminal
#print axioms SykoraTerminal.squarefree_terminal

namespace SykoraTerminal
open OMA.S_oeis_a233592

/-- Squarefreeness is needed only after canceling the common divisor of
the terminal digit q and q+4. -/
theorem reduced_squarefree_terminal {k n q:ℕ} (hk:1≤k) (hs:¬IsSquare k)
    (digit:b k n=q) (per:∃ p > 0, ∀ j ≥ n,b k (j+p)=b k j)
    (hf:Squarefree ((q+4)/Nat.gcd q 4)) :
    ∃ M j:ℕ,q=2*j ∧ b k 0=M ∧ b k 1=j ∧ ∀ t≥2,b k t=q :=by
  let g:=Nat.gcd q 4
  let e:=q/g
  let d:=(q+4)/g
  have dg:g∣q:=Nat.gcd_dvd_left q 4
  have dg':g∣q+4:=dvd_add dg (Nat.gcd_dvd_right q 4)
  have hq:g*e=q:=Nat.mul_div_cancel' dg
  have hd:g*d=q+4:=Nat.mul_div_cancel' dg'
  have gp:0<g:=Nat.gcd_pos_of_pos_right q (by decide)
  have dp:0<d:=by
    apply Nat.pos_of_ne_zero
    intro hd0
    rw [hd0,mul_zero] at hd
    omega
  obtain ⟨W,eqn⟩:=(SykoraForm.terminal_field hk hs digit per).2
  have eq':g^2*(k*e*d)=W*W:=by rw [←eqn,←hd,←hq];ring
  have sq:IsSquare (k*e*d):=by
    apply Rat.isSquare_natCast_iff.mp
    refine ⟨(W:ℚ)/g,?_⟩
    push_cast
    have nz:(g:ℚ)≠0:=by exact_mod_cast gp.ne'
    field_simp [nz]
    exact_mod_cast (by linear_combination eq' : k*e*d*g^2=W^2)
  obtain ⟨s,ss⟩:=sq
  have div:d∣s:=(hf.dvd_pow_iff_dvd (n:=2) (by decide)).mp ⟨k*e,by rw [pow_two,←ss];ring⟩
  obtain ⟨M,hm⟩:=div
  rw [hm] at ss
  have m:k*e=M^2*d:=Nat.eq_of_mul_eq_mul_right dp (by linear_combination ss)
  obtain ⟨j,jq,j0,j1,tail⟩:=square_ratio hk hs digit per (M:=M) (by
    rw [←hd,←hq]
    linear_combination g*m)
  exact ⟨M,j,jq,j0,j1,tail⟩
end SykoraTerminal
#print axioms SykoraTerminal.reduced_squarefree_terminal
