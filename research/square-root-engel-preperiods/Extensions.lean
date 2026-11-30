import Mathlib
namespace SykoraExtensions
open Polynomial

private theorem integer_root (x:ℚ) (A B:ℤ) (eq:x^2-(A:ℚ)*x+B=0) : ∃ h:ℤ,(h:ℚ)=x := by
  apply (IsIntegrallyClosed.isIntegral_iff (R:=ℤ) (K:=ℚ)).mp
  refine ⟨X^2 + (C (-A)*X+C B), monic_X_pow_add (by compute_degree!),?_⟩
  simp only [eval₂_add,eval₂_pow,eval₂_mul,eval₂_X,eval₂_C]
  change x^2+(((-A:ℤ):ℚ)*x+(B:ℚ))=0
  push_cast
  linear_combination eq

/-- A positive irregular terminal trace after appending x to a fixed matrix
has a certificate indexed by a divisor of a nonzero number depending only
on the original matrix and an index j strictly between 0 and b. -/
theorem sieve (a b d x t v : ℤ) (ap:0<a) (bp:0<b) (dp:0<d) (xp:0<x) (tp:0<t) (vp:0<v) :
    let g:=a*x
    let l:=b+g
    (t+v)*g*(l*t+g)=(l^2-d^2)*t^2 ∧ t*d≠g ↔
      ∃ j e:ℤ, 0<j ∧ j<b ∧ j≠d ∧ 0<e ∧
        e ∣ (b-j)*(j^2-d^2) ∧ e=j*l-d^2 ∧
        t*e=g*(l-j) ∧ v*e=(b-j)*(l-j) := by
  intro g l
  have gp:0<g:=mul_pos ap xp
  have bl:b<l:=by dsimp [l];omega
  constructor
  · rintro ⟨tr,irr⟩
    let y:ℚ:=b-(g:ℚ)*v/t
    have nt:(t:ℚ)≠0:=by exact_mod_cast tp.ne'
    have row:((b:ℚ)-y)*t=g*v:=by dsimp [y];field_simp;ring
    have rel:(t:ℚ)*(y*l-d^2)=g*((l:ℚ)-y):=by
      dsimp [y];field_simp
      have eq:((t:ℚ)+v)*g*(l*t+g)=(l^2-(d:ℚ)^2)*t^2:=by exact_mod_cast tr
      have leq:(l:ℚ)=b+g:=by exact_mod_cast (rfl:l=b+g)
      rw [leq] at eq ⊢
      linear_combination (norm:=ring_nf) -eq
    have obs:(v:ℚ)*(y*l-d^2)=((b:ℚ)-y)*(l-y):=by
      apply mul_left_cancel₀ (show (g:ℚ)≠0 by exact_mod_cast gp.ne')
      linear_combination (y*l-d^2)*(-row)+((b:ℚ)-y)*rel
    have sq:y^2-((b+l+v*l:ℤ):ℚ)*y+((b*l+v*d^2:ℤ):ℚ)=0:=by push_cast;linear_combination -obs
    obtain ⟨j,hj⟩:=integer_root y _ _ sq
    rw [←hj] at row rel obs
    have r:(b-j)*t=g*v:=by exact_mod_cast row
    have s:t*(j*l-d^2)=g*(l-j):=by exact_mod_cast rel
    have z:v*(j*l-d^2)=(b-j)*(l-j):=by exact_mod_cast obs
    have bj:0<b-j:=pos_of_mul_pos_left (r.symm ▸ mul_pos gp vp) tp.le
    have lj:0<l-j:=by omega
    have ep:0<j*l-d^2:=pos_of_mul_pos_right (z.symm ▸ mul_pos bj lj) vp.le
    have lp:0<l:=by omega
    have jp:0<j:=by
      by_contra! no
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg no lp.le,sq_nonneg d,ep]
    have jd:j≠d:=by
      rintro rfl
      apply irr
      apply mul_right_cancel₀ lj.ne'
      linear_combination s
    have div:(j*l-d^2)∣(b-j)*(j^2-d^2):=
      ⟨b-j-j*v,by linear_combination j*z⟩
    exact ⟨j,_,jp,by omega,jd,ep,div,rfl,s,z⟩
  · rintro ⟨j,e,jp,jb,jd,ep,_,rfl,s,z⟩
    have row:(b-j)*t=g*v:=by
      apply mul_right_cancel₀ ep.ne'
      linear_combination (b-j)*s-g*z
    have tr:(t+v)*g*(l*t+g)=(l^2-d^2)*t^2:=by
      dsimp only [l] at row s ⊢
      linear_combination (norm:=ring_nf) (-(b+g)*t-g)*row-t*s
    refine ⟨tr,?_⟩
    intro eq
    apply jd
    have prod:(j-d)*(t*l+g)=0:=by linear_combination s+(d-l)*eq
    have lp:0<l:=by omega
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (by positivity))

/-- The two left-hand tests use the actual one-step continued-fraction
matrix after appending x to the given proper prefix. -/
theorem matrix_sieve (A B C D x t q : ℤ) (hA:0<A) (hB:0<B) (hC:0<C) (hD:0<D)
    (det:A*D≠B*C) (hx:0<x) (ht:0<t) (hq:t<q) :
    let u:=A*x+B
    let v:=A*x
    let w:=C*x+D
    let z:=C*x
    let a:=2*A*C
    let b:=A*D+B*C
    let d:=|A*D-B*C|
    let l:=b+a*x
    q*((u*z+v*w)*t+2*v*z)=2*u*w*t^2 ∧ t*|u*z-v*w|≠2*v*z ↔
      ∃ j e:ℤ, 0<j ∧ j<b ∧ j≠d ∧ 0<e ∧ e∣(b-j)*(j^2-d^2) ∧
        e=j*l-d^2 ∧ t*e=a*x*(l-j) ∧ (q-t)*e=(b-j)*(l-j) := by
  intro u v w z a b d l
  have ap:0<a:=by dsimp [a];positivity
  have bp:0<b:=by dsimp [b];positivity
  have dp:0<d:=abs_pos.mpr (sub_ne_zero.mpr det)
  have E:u*z+v*w=x*l:=by dsimp [u,v,w,z,l,b,a];ring
  have G:2*v*z=x*(a*x):=by dsimp [v,z,a];ring
  have de:|u*z-v*w|=x*d:=by
    rw [show u*z-v*w= -x*(A*D-B*C) by dsimp [u,v,w,z];ring,abs_mul,abs_neg,abs_of_pos hx]
  have norm:2*u*w*(a*x)=x*(l^2-d^2):=by
    dsimp [u,w,a,l,b,d];rw [sq_abs];ring
  refine Iff.trans ?_ (sieve a b d x t (q-t) ap bp dp hx ht (by omega))
  rw [E,G,de,show t+(q-t)=q by omega]
  constructor
  · rintro ⟨eq,ne⟩
    constructor
    · apply mul_left_cancel₀ hx.ne'
      linear_combination (a*x)*eq+t^2*norm
    · intro eq
      apply ne
      linear_combination x*eq
  · rintro ⟨eq,ne⟩
    constructor
    · apply mul_right_cancel₀ (show a*x≠0 by positivity)
      linear_combination x*eq-t^2*norm
    · intro eq
      apply ne
      apply mul_left_cancel₀ hx.ne'
      linear_combination eq
/-- All three unknown digits have effective bounds independent of the
choice of x. In particular each prefix has only finitely many sporadic
trace extensions even without requiring an integral radicand. -/
theorem uniform_bound (a b d x t v : ℤ) (ap:0<a) (bp:0<b) (dp:0<d)
    (xp:0<x) (tp:0<t) (vp:0<v) :
    let g:=a*x
    let l:=b+g
    let K:=d^2+(b-1)*max (b^2) (d^2)
    (t+v)*g*(l*t+g)=(l^2-d^2)*t^2 → t*d≠g →
    l≤K ∧ x≤K ∧ t≤K^2 ∧ t+v≤2*K^2 := by
  intro g l K tr irr
  obtain ⟨j,e,jp,jb,jd,ep,ed,el,te,ve⟩:=(sieve a b d x t v ap bp dp xp tp vp).mp ⟨tr,irr⟩
  have gp:0<g:=mul_pos ap xp
  have gl:g<l:=by dsimp [l];omega
  have lj:0<l-j:=by dsimp [l];omega
  change e=j*l-d^2 at el
  change t*e=g*(l-j) at te
  change v*e=(b-j)*(l-j) at ve
  have nd:j^2-d^2≠0:=by
    intro eq
    have z:(j-d)*(j+d)=0:=by linear_combination eq
    rcases mul_eq_zero.mp z with h|h <;> omega
  have epb:e≤|(b-j)*(j^2-d^2)|:=Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (by omega) nd)) ((dvd_abs _ _).2 ed)
  rw [abs_mul,abs_of_pos (show 0<b-j by omega)] at epb
  have js:j^2≤b^2:=by nlinarith [mul_nonneg (show 0≤b-j by omega) (show 0≤b+j by omega)]
  have m:|j^2-d^2| ≤ max (b^2) (d^2):=abs_le.mpr ⟨by nlinarith [le_max_right (b^2) (d^2), sq_nonneg j],by nlinarith [le_max_left (b^2) (d^2),sq_nonneg d]⟩
  have ef:e≤(b-1)*max (b^2) (d^2):=epb.trans (mul_le_mul (by omega) m (abs_nonneg _) (by omega))
  have lk:l≤K:=by
    dsimp only [K]
    rw [el] at ef
    nlinarith only [ef,mul_nonneg (show 0≤j-1 by omega) (show 0≤l by omega)]
  have sq:l^2≤K^2:=by nlinarith only [mul_nonneg (show 0≤K-l by omega) (show 0≤K+l by omega)]
  have ts:t≤l^2:=by nlinarith only [te,mul_nonneg (show 0≤e-1 by omega) tp.le, mul_nonneg (show 0≤l-g by omega) (show 0≤l by omega),mul_nonneg gp.le jp.le]
  have vs:v≤l^2:=by nlinarith only [ve,mul_nonneg (show 0≤e-1 by omega) vp.le, mul_nonneg (show 0≤l-(b-j) by dsimp [l];omega) (show 0≤l by omega),mul_nonneg (show 0≤b-j by omega) jp.le]
  have xg:x≤g:=by dsimp [g];nlinarith only [mul_nonneg (show 0≤a-1 by omega) xp.le]
  omega
end SykoraExtensions
#print axioms SykoraExtensions.matrix_sieve
#print axioms SykoraExtensions.uniform_bound
