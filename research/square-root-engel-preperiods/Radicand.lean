import Extensions

namespace SykoraExtensions
/-- An integral value yields an additional finite divisor-of-the-proper-prefix
test. This holds for the signed determinant of either parity. -/
theorem radicand (A B C D x t k j e : ℤ) (hA:0<A) (hB:0<B) (hC:0<C) (hD:0<D)
    (hx:0<x) (he:0<e) :
    let u:=A*x+B
    let v:=A*x
    let w:=C*x+D
    let z:=C*x
    let a:=2*A*C
    let b:=A*D+B*C
    let delta:=A*D-B*C
    let l:=b+a*x
    e=j*l-delta^2 → t*e=a*x*(l-j) →
    (k*w*(w*t+2*z)=u*(u*t+2*v) ↔
      (A^2-k*C^2)*(l+j+2*delta)=4*delta*A^2) := by
  intro u v w z a b delta l el te
  have up:0<u:=by dsimp [u];positivity
  have wp:0<w:=by dsimp [w];positivity
  have p:e*(u*t+2*v)=2*A^2*x*w*(l+j-2*delta):=by
    rw [show e*(u*t+2*v)=u*(t*e)+2*v*e by ring,te,el]
    dsimp [u,v,w,l,a,b,delta];ring
  have q:e*(w*t+2*z)=2*C^2*x*u*(l+j+2*delta):=by
    rw [show e*(w*t+2*z)=w*(t*e)+2*z*e by ring,te,el]
    dsimp [u,w,z,l,a,b,delta];ring
  have id : e*(k*w*(w*t+2*z)-u*(u*t+2*v))=
       2*x*u*w*(4*delta*A^2-(A^2-k*C^2)*(l+j+2*delta)):=by
    linear_combination k*w*q-u*p
  have nz:2*x*u*w≠0:=by positivity
  constructor
  · intro h
    rw [sub_eq_zero.mpr h,mul_zero] at id
    exact (sub_eq_zero.mp ((mul_eq_zero.mp id.symm).resolve_left nz)).symm
  · intro h
    rw [sub_eq_zero.mpr h.symm,mul_zero] at id
    exact sub_eq_zero.mp ((mul_eq_zero.mp id).resolve_left he.ne')
end SykoraExtensions
#print axioms SykoraExtensions.radicand
