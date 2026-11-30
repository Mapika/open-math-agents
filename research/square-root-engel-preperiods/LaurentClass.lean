import Mathlib
open Polynomial LaurentPolynomial
open scoped LaurentPolynomial
namespace SykoraOffsets

/-- The classical unit classification over a field, by clearing negative
exponents and factoring a power of X in the ordinary polynomial ring. -/
theorem laurent_monomial {V : ℚ[T;T⁻¹]} (hv : IsUnit V) :
    ∃ c:ℚ, c≠0 ∧ ∃ h:ℤ, V=LaurentPolynomial.C c*T h := by
  obtain ⟨W,hw⟩:=isUnit_iff_exists_inv.mp hv
  obtain ⟨n,p,hp⟩:=exists_T_pow V
  obtain ⟨m,q,hq⟩:=exists_T_pow W
  have pro:p*q=(X:ℚ[X])^(n+m):= by
    apply Polynomial.toLaurent_injective
    rw [map_mul,hp,hq,Polynomial.toLaurent_X_pow,Nat.cast_add,T_add,←one_mul (T _*T _),←hw];ring
  obtain ⟨k,_,ass⟩:=(dvd_prime_pow (Polynomial.prime_X (R:=ℚ)) (n+m)).mp (show p∣X^(n+m) from ⟨q,pro.symm⟩)
  obtain ⟨s,hs⟩:=ass.symm
  obtain ⟨c,hc,cs⟩:=Polynomial.isUnit_iff.mp s.isUnit
  refine ⟨c,hc.ne_zero,k-(n:ℤ),?_⟩
  have ee:Polynomial.toLaurent p=LaurentPolynomial.C c*T (k:ℤ):=by
    rw [←hs,←cs,mul_comm,Polynomial.toLaurent_C_mul_X_pow]
  calc
    V = V*(T n*T (-n)) := by rw [←T_add,add_neg_cancel,T_zero,mul_one]
    _ = LaurentPolynomial.C c*T (k-(n:ℤ)) := by rw [←mul_assoc,←hp,ee,mul_assoc,←T_add,sub_eq_add_neg]
/-- A nonconstant rational function with inversion-invariant Laurent trace
is a signed integer power of the coordinate. The growth step in the written
argument selects the positive sign and positive exponent. -/
theorem reciprocal_unit (V : FractionRing ℚ[T;T⁻¹]) (nz:V≠0) (P : ℚ[T;T⁻¹])
    (invar:invert P=P) (trace:V+V⁻¹=algebraMap _ _ P)
    (nc:∀ c:ℚ,V≠algebraMap ℚ[T;T⁻¹] (FractionRing ℚ[T;T⁻¹]) (LaurentPolynomial.C c)) :
    ∃ h:ℤ,h≠0 ∧ (V=algebraMap ℚ[T;T⁻¹] (FractionRing ℚ[T;T⁻¹]) (T h) ∨ V= -algebraMap ℚ[T;T⁻¹] (FractionRing ℚ[T;T⁻¹]) (T h)) := by
  let L:=ℚ[T;T⁻¹]
  let K:=FractionRing ℚ[T;T⁻¹]
  let f:=algebraMap L K
  have inj:Function.Injective f:=IsFractionRing.injective _ _
  let : IsIntegrallyClosed L:=isIntegrallyClosed_of_isLocalization _ (Submonoid.powers (X:ℚ[X])) (by
    rintro _ ⟨n,rfl⟩;exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ X_ne_zero))
  have root (a b:K) (ab:a*b=1) (sum:a+b=f P) : IsIntegral L a :=by
    refine ⟨X^2+(Polynomial.C (-P)*X+1),monic_X_pow_add (by compute_degree!),?_⟩
    simp only [eval₂_add,eval₂_pow,eval₂_mul,eval₂_X,Polynomial.eval₂_neg,Polynomial.eval₂_C,eval₂_one,map_neg]
    change a^2+(-(f P)*a+1)=0
    linear_combination a*sum-ab
  obtain ⟨S,hs⟩:=(IsIntegrallyClosed.isIntegral_iff (R:=L) (K:=K)).mp (root V V⁻¹ (mul_inv_cancel₀ nz) trace)
  obtain ⟨W,hw⟩:=(IsIntegrallyClosed.isIntegral_iff (R:=L) (K:=K)).mp (root V⁻¹ V (inv_mul_cancel₀ nz) ((add_comm _ _).trans trace))
  change f S=V at hs
  change f W=V⁻¹ at hw
  have prod:S*W=(1:ℚ[T;T⁻¹]) :=by apply inj; rw [map_mul,map_one,hs,hw,mul_inv_cancel₀ nz]
  have sum:S+W=P:=by apply inj;rw [map_add,hs,hw];exact trace
  obtain ⟨c,ch,h,eq⟩:=laurent_monomial (isUnit_iff_exists_inv.mpr ⟨W,prod⟩)
  have nh:h≠0:=by rintro rfl;rw [eq,T_zero,mul_one] at hs;exact nc c hs.symm
  have fixed:invert S≠S:=by
    intro same
    rw [eq,map_mul,invert_C,invert_T] at same
    have d:=congrArg LaurentPolynomial.degree same
    rw [degree_C_mul_T _ _ ch,degree_C_mul_T _ _ ch] at d
    have e:(-h:ℤ)=h:=WithBot.coe_inj.mp d
    omega
  have ip:invert S*invert W=(1:ℚ[T;T⁻¹]):=by rw [←map_mul,prod,map_one]
  have is:invert S+invert W=S+W:=by rw [←map_add,sum,invar]
  have polynomial:(invert S-S)*(invert S-W)=0:=by
    linear_combination (invert S)*is-ip+prod
  have sw:= (mul_eq_zero.mp polynomial).resolve_left (sub_ne_zero.mpr fixed)
  have invW:invert S=W:=sub_eq_zero.mp sw
  have c2:LaurentPolynomial.C (c*c)=(1:ℚ[T;T⁻¹]):=by
    rw [←invW,eq,map_mul,invert_C,invert_T] at prod
    rw [map_mul]
    calc
      _ = LaurentPolynomial.C c*LaurentPolynomial.C c*(T h*T (-h)) :=by rw [←T_add,add_neg_cancel,T_zero,mul_one]
      _ = 1 :=by convert prod using 1; ring
  have cc:c*c=1:=by
    have hh:=congrArg (fun p:ℚ[T;T⁻¹]=>p.coeff 0) c2
    change (Finsupp.single (0:ℤ) (c*c)) 0=(Finsupp.single (0:ℤ) (1:ℚ)) 0 at hh
    simpa only [Finsupp.single_eq_same] using hh
  have signs:(c-1)*(c+1)=0:=by linear_combination cc
  refine ⟨h,nh,?_⟩
  rcases mul_eq_zero.mp signs with pos|neg
  · left;have pc:c=1:=by linarith
    rw [←hs,eq,pc,map_one,one_mul]
  · right;have mc:c= -1:=by linarith
    rw [←hs,eq,mc,map_neg,map_one,neg_one_mul,map_neg]
end SykoraOffsets
#print axioms SykoraOffsets.reciprocal_unit
