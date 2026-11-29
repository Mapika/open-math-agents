import OMAStatements.S_oeis_a306861

/-!
# Reducible quadratic wrapping polynomials for decimal prime centers

The source is David James Sycamore's A306861. Hans Havermann reported the center
1249, Chai Wah Wu supplied related repunit factorizations at A272232, and
Patrick A. Thomas lists the prime exponents for the first family at A296029.
This proof classifies all rationally reducible wrapping polynomials for prime
centers of at least three digits. It does not assume that either of the two
families of primes is infinite.

Sources: https://oeis.org/A306861, https://oeis.org/A272232, https://oeis.org/A296029,
and https://gladhoboexpress.blogspot.com/2019/05/prime-sandwiches-made-with-one-derbread.html.
-/

namespace SandwichClass

/-- Exact integral factor constraints from (aX+1)(bX-1). -/
def Witness (d p a b : ℕ) : Prop :=
  0<a ∧ 1<b ∧ a*b=10^d ∧ (a+1)*(b-1)=9*p

private theorem divides_nine {x y p : ℕ} (hp : 0<p) (h : x*y=9*p)
    (hd : p∣x) : y∣9 := by
  obtain ⟨t,rfl⟩:=hd
  refine ⟨t,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hp
  linear_combination -h

theorem classify {p d a b : ℕ} (prime : p.Prime) (digits : 3≤d)
    (low : 10^(d-1)≤p) (h : Witness d p a b) :
    (a=8 ∧ p=10^d/8-1) ∨ (b=10 ∧ p=10^(d-1)+1) := by
  obtain ⟨apos,bpos,ab,mul⟩ := h
  have divs {u : ℕ} (H:u∣9) : u=1 ∨ u=3 ∨ u=9 := by
    have h := Nat.le_of_dvd (by decide : 0<9) H
    interval_cases u <;> norm_num at *
  have power : 10^d=10^(d-1)*10 := by
    conv_lhs => rw [show d=(d-1)+1 by omega,pow_succ]
  have large : 100≤10^(d-1) := by
    calc 100 = (10:ℕ)^2 := by decide
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have div : p∣(a+1)*(b-1) := mul ▸ dvd_mul_left p 9
  rcases prime.dvd_mul.mp div with ha|hb
  · rcases divs (divides_nine prime.pos mul ha) with H|H|H
    · have : b=2 := by omega
      subst b; simp at mul ab; omega
    · have : b=4 := by omega
      subst b; simp at mul ab; omega
    · have : b=10 := by omega
      subst b; simp at mul ab; omega
  · have m : (b-1)*(a+1)=9*p := (Nat.mul_comm ..).trans mul
    rcases divs (divides_nine prime.pos m hb) with H|H|H
    · omega
    · have : a=2 := by omega
      subst a
      have ten : 10^d%3=1 := by simp [Nat.pow_mod]
      omega
    · have : a=8 := by omega
      subst a; simp at mul ab; omega

end SandwichClass

namespace SandwichClass
theorem witnesses_iff {d p : ℕ} (hp : p.Prime) (hd : 3≤d) (lo : 10^(d-1)≤p) :
    (∃ a b, Witness d p a b) ↔ p=10^d/8-1 ∨ p=10^(d-1)+1 := by
  constructor
  · rintro ⟨a,b,h⟩
    exact (classify hp hd lo h).imp And.right And.right
  · rintro (eqn|eqn)
    · have e : 8∣10^d := dvd_trans (by decide : 8∣10^3) (pow_dvd_pow 10 hd)
      have h:=Nat.div_mul_cancel e
      refine ⟨8,10^d/8,by decide,by have :=hp.two_le; omega,by omega,?_⟩
      omega
    · have e : 10^d=10^(d-1)*10 := by
        conv_lhs => rw [show d=(d-1)+1 by omega,pow_succ]
      exact ⟨10^(d-1),10,by positivity,by decide,e.symm,by omega⟩
end SandwichClass

open Polynomial
namespace SandwichClass
noncomputable section

def wrapPoly (d p : ℕ) : ℤ[X] :=
  C ((10:ℤ)^d)*X^2+C (9*(p:ℤ)+1-10^d)*X+C (-1)
def rationalPoly (d p : ℕ) : ℚ[X] := (wrapPoly d p).map (Int.castRingHom ℚ)

private theorem rational_eq (d p : ℕ) : rationalPoly d p =
    C ((10:ℚ)^d)*X^2+C (9*(p:ℚ)+1-10^d)*X+C (-1) := by
  simp [rationalPoly,wrapPoly,C_ofNat]
private theorem degree_two (d p : ℕ) : (rationalPoly d p).natDegree=2 := by
  rw [rational_eq,natDegree_quadratic (by positivity)]
private theorem reducible_iff_root (d p : ℕ) : ¬Irreducible (rationalPoly d p) ↔
    ∃ x:ℚ, (10:ℚ)^d*x^2+(9*(p:ℚ)+1-10^d)*x-1=0 := by
  have deg:=degree_two d p
  have ne : rationalPoly d p≠0 := fun h => by simp [h] at deg
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega : (rationalPoly d p).natDegree ≤ 3)]
  constructor
  · intro h
    obtain ⟨x,hx⟩:=Multiset.exists_mem_of_ne_zero h
    exact ⟨x,by simpa [Polynomial.IsRoot,rational_eq,sub_eq_add_neg] using isRoot_of_mem_roots hx⟩
  · rintro ⟨x,h⟩ e
    have root : IsRoot (rationalPoly d p) x := by simpa [Polynomial.IsRoot,rational_eq,sub_eq_add_neg] using h
    have hx := (mem_roots ne).mpr root
    simp [e] at hx

private theorem parity_square (z : ℤ) : z^2%2=z%2 := by
  rcases (show z%2=0 ∨ z%2=1 by omega) with h|h <;> rw [sq,Int.mul_emod,h] <;> decide

private theorem integral_pair {A B : ℤ} (hA : 0<A) {x : ℚ}
    (h : (A:ℚ)*x^2+(B:ℚ)*x-1=0) :
    ∃ a b : ℤ, 0<a ∧ 0<b ∧ a*b=A ∧ b-a=B := by
  have discr : IsSquare ((B^2+4*A:ℤ):ℚ) := by
    refine ⟨2*(A:ℚ)*x+B,?_⟩
    push_cast
    linear_combination -4*(A:ℚ)*h
  obtain ⟨z,he⟩:=Rat.isSquare_intCast_iff.mp discr
  let k:=|z|
  have ks : k^2=B^2+4*A := by dsimp [k]; rw [sq_abs]; nlinarith
  have ab : |B|<k := (sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by rw [sq_abs]; omega)
  have low : -k<B ∧ B<k := abs_lt.mp ab
  have parity : k%2=B%2 := by
    rw [←parity_square k,ks,Int.add_emod,show (4*A)%2=0 by omega,←parity_square B]
    omega
  let a:=(k-B)/2
  let b:=(k+B)/2
  have e1 : 2*a=k-B := by dsimp [a]; omega
  have e2 : 2*b=k+B := by dsimp [b]; omega
  exact ⟨a,b,by omega,by omega,by nlinarith [congrArg₂ (·*·) e1 e2],by omega⟩

theorem rational_iff_witness {d p : ℕ} (hp : 0<p) :
    ¬Irreducible (rationalPoly d p) ↔ ∃ a b, Witness d p a b := by
  rw [reducible_iff_root]
  constructor
  · rintro ⟨x,h⟩
    have converted : (((10:ℤ)^d:ℤ):ℚ)*x^2+((9*(p:ℤ)+1-10^d:ℤ):ℚ)*x-1=0 := by
      push_cast; exact h
    obtain ⟨a,b,pa,pb,ab,diff⟩ := integral_pair (by positivity) converted
    obtain ⟨a,rfl⟩:=Int.eq_ofNat_of_zero_le pa.le
    obtain ⟨b,rfl⟩:=Int.eq_ofNat_of_zero_le pb.le
    have bbig : 1<b := by
      by_contra! hle
      have : b=1 := by omega
      subst b; simp at ab diff; omega
    refine ⟨a,b,by omega,bbig,by exact_mod_cast ab,?_⟩
    zify [show 1≤b by omega]
    nlinarith
  · rintro ⟨a,b,_,pb,ab,mul⟩
    have aQ : (a:ℚ)*b=(10:ℚ)^d := by exact_mod_cast ab
    have mQ : ((a:ℚ)+1)*((b:ℚ)-1)=9*(p:ℚ) := by
      exact_mod_cast (by zify [show 1≤b by omega] at mul; exact mul :
        ((a:ℤ)+1)*((b:ℤ)-1)=9*(p:ℤ))
    refine ⟨(b:ℚ)⁻¹,?_⟩
    field_simp [show (b:ℚ)≠0 by exact_mod_cast (by omega : b≠0)]
    rw [←aQ]
    linear_combination - (b:ℚ) * mQ

theorem factorization {d p a b : ℕ} (hw : Witness d p a b) :
    wrapPoly d p=(C (a:ℤ)*X+1)*(C (b:ℤ)*X-1) := by
  obtain ⟨_,hb,ab,m⟩:=hw
  have abZ : (a:ℤ)*b=(10:ℤ)^d := by exact_mod_cast ab
  zify [show 1≤b by omega] at m
  have linear : 9*(p:ℤ)+1-(10:ℤ)^d=(b:ℤ)-a := by nlinarith
  rw [wrapPoly,linear,←abZ,map_mul,map_sub,map_neg,map_one]
  ring

theorem rational_classification {d p : ℕ} (hp : p.Prime) (hd : 3≤d) (lo : 10^(d-1)≤p) :
    ¬Irreducible (rationalPoly d p) ↔ p=10^d/8-1 ∨ p=10^(d-1)+1 :=
  (rational_iff_witness hp.pos).trans (witnesses_iff hp hd lo)
theorem wrapPoly_primitive (d p : ℕ) : (wrapPoly d p).IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro r h
  have hh := (C_dvd_iff_dvd_coeff _ _).mp h 0
  simpa [wrapPoly,isUnit_iff_dvd_one] using hh

theorem at_digits {p : ℕ} (hp : p.Prime) (hd : 3≤(Nat.digits 10 p).length) :
    let d := (Nat.digits 10 p).length
    ¬Irreducible (rationalPoly d p) ↔ p=10^d/8-1 ∨ p=10^(d-1)+1 := by
  let d := (Nat.digits 10 p).length
  change 3≤d at hd
  have h : 10^d≤10*p := Nat.base_pow_length_digits_le 10 p (by decide) hp.ne_zero
  have eqn : 10^d=10^(d-1)*10 := by
    conv_lhs => rw [show d=(d-1)+1 by omega,pow_succ]
  exact rational_classification (d:=d) hp hd (by omega)

end
end SandwichClass

namespace SandwichClass
open Polynomial OMA.S_oeis_a306861

theorem integer_at_digits {p : ℕ} (hp : p.Prime) (hd : 3≤(Nat.digits 10 p).length) :
    let d := (Nat.digits 10 p).length
    ¬Irreducible (wrapPoly d p) ↔ p=10^d/8-1 ∨ p=10^(d-1)+1 := by
  let d := (Nat.digits 10 p).length
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (wrapPoly_primitive d p)).not.trans
    (at_digits hp hd)

theorem eval_wrap (p k : ℕ) :
    (wrapPoly (Nat.digits 10 p).length p).eval ((10:ℤ)^k) = 9*(wrap k p : ℤ) := by
  have h : 9*repunit k+1=10^k := by
    have hm := (show 10 ≡ 1 [MOD 9] by decide).pow k
    have hmod : 10^k%9=1 := by simpa [Nat.ModEq] using hm
    have := Nat.mod_add_div (10^k) 9
    unfold repunit; omega
  let r := repunit k
  have eqn : 9*(r:ℤ)+1=(10:ℤ)^k := by exact_mod_cast h
  simp [wrapPoly,wrap,pow_add]
  change _ = 9*((r:ℤ)*((10:ℤ)^(Nat.digits 10 p).length*10^k)+p*10^k+r)
  rw [←eqn]
  ring
end SandwichClass
