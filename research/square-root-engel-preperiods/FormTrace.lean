import Four

/-! A local recognition test for Stanislav Sykora's square-root Engel map.
Purely periodic tails satisfy the classical Engel quadratic equation.
Here the two divisibilities recognize the next periodic tail of a reduced
quadratic complete quotient, for any positive period in source #87575. -/
namespace SykoraForm
open OMA.S_oeis_a233592

private theorem vanish {x:ℝ} (hi:Irrational x) (a b:ℤ)
    (rel:(a:ℝ)*x+b=0) : a=0 ∧ b=0 := by
  have z : a=0 := by
    by_contra hn
    apply hi.ne_rat (-(b:ℚ)/a)
    push_cast
    apply (eq_div_iff (by exact_mod_cast hn : (a:ℝ)≠0)).mpr
    linarith
  subst a
  simpa using rel

private theorem positive_fixed {k s:ℕ} (hk:1≤k) (hs:¬IsSquare k)
    (q:ℤ) (hq:0<q) (eqn:(r k s)^2=(q:ℝ)*(r k s+1)) :
    ∃ p>0, ∀ j≥s,b k (j+p)=b k j := by
  let y:=r k s
  have hy:0<y:=lt_of_lt_of_le zero_lt_one (Sykora.orbit hk hs s).2
  change y^2=(q:ℝ)*(y+1) at eqn
  have Q:0<(q:ℝ):=by exact_mod_cast hq
  have prod:y*(y-q)=q:=by linarith
  have pos:0<y-q:=(mul_pos_iff_of_pos_left hy).mp (by rw [prod];exact Q)
  have small:y-q<1:=by
    apply (mul_lt_mul_iff_right₀ hy).mp
    rw [prod,mul_one];linarith
  have fl:⌊y⌋=q:=Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  have still:∀ t:ℕ,r k (s+t)=y:=by
    intro t
    induction t with
    | zero=>rfl
    | succ t ih=>
      change (↑⌊r k (s+t)⌋:ℝ)/(r k (s+t)-⌊r k (s+t)⌋)=y
      rw [ih,fl]
      exact (div_eq_iff (ne_of_gt pos)).mpr prod.symm
  refine ⟨1,by decide,?_⟩
  intro j hj
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le hj
  change ⌊r k (s+t+1)⌋=⌊r k (s+t)⌋
  rw [Nat.add_assoc,still,still]

theorem next_iff {k i:ℕ} (hk:1≤k) (hs:¬IsSquare k)
    {A B C:ℤ} (ha:0<A) (hc:0<C)
    (eqn:(A:ℝ)*(r k i)^2=(B:ℝ)*r k i+C) :
    (∃ p>0, ∀ j≥i+1,b k (j+p)=b k j) ↔ A*b k i=B ∧ C∣A*(b k i)^2 := by
  let x:=r k i
  let w:=b k i
  let y:=r k (i+1)
  have wp:0<w:=Sykora.digit_pos hk hs i
  have xp:= (Sykora.orbit hk hs i).1
  have hp:0<(A:ℝ):=by exact_mod_cast ha
  have cp:0<(C:ℝ):=by exact_mod_cast hc
  have wr:0<(w:ℝ):=by exact_mod_cast wp
  change (A:ℝ)*x^2=(B:ℝ)*x+C at eqn
  constructor
  · intro per
    let q:=b k (i+1)
    have qp : 0<q:=Sykora.digit_pos hk hs _
    have h:=Sykora.backwards hk hs (Sykora.fixed_quad hk hs per)
    dsimp only at h
    push_cast at h
    change -(q:ℝ)*x^2+w*(-q-2* -q)*x+w^2*(1- -q+ -q)=0 at h
    have e:(↑(q*(B-A*w)):ℝ)*x+↑(q*C-A*w^2)=0:=by
      push_cast
      linear_combination -q*eqn-A*h
    obtain ⟨e1,e2⟩:=vanish xp _ _ e
    have b0:B-A*w=0:=(mul_eq_zero.mp e1).resolve_left qp.ne'
    refine ⟨by linarith,⟨q,by dsimp only [w] at e2 ⊢; nlinarith⟩⟩
  · rintro ⟨hB,⟨q,hq⟩⟩
    change A*w=B at hB
    change A*w^2=C*q at hq
    have posq:0<q:=by
      have hl:0<A*w^2:=by positivity
      rw [hq] at hl
      exact (mul_pos_iff_of_pos_left hc).mp hl
    have eqr : (A:ℝ)*w^2=C*q:=by exact_mod_cast hq
    rw [←hB] at eqn
    push_cast at eqn
    apply positive_fixed hk hs q posq
    have ne:x-(w:ℝ)≠0:=sub_ne_zero.mpr (xp.ne_int w)
    change ((w:ℝ)/(x-w))^2=q*((w:ℝ)/(x-w)+1)
    field_simp [ne]
    apply (mul_left_cancel₀ hp.ne')
    linear_combination -q*eqn+eqr
end SykoraForm
#print axioms SykoraForm.next_iff

namespace SykoraForm
open OMA.S_oeis_a233592

theorem reduced_iff {k i:ℕ} (hk:1≤k) (hs:¬IsSquare k)
    {A B C:ℤ} (ha:0<A) (hc:0<C) (red:C<A+B)
    (eqn:(A:ℝ)*(r k i)^2=(B:ℝ)*r k i+C) :
    (∃ p>0, ∀ j≥i+1,b k (j+p)=b k j) ↔ A∣B ∧ A*C∣B^2 := by
  rw [next_iff hk hs ha hc eqn]
  constructor
  · rintro ⟨hw,q,hq⟩
    subst B
    exact ⟨⟨_,rfl⟩,⟨q,by linear_combination A*hq⟩⟩
  · rintro ⟨⟨w,hw⟩,q,hq⟩
    rw [hw] at hq red eqn
    push_cast at eqn
    let x:=r k i
    change (A:ℝ)*x^2=A*w*x+C at eqn
    have X:0<x:=lt_of_lt_of_le zero_lt_one (Sykora.orbit hk hs i).2
    have H:0<(A:ℝ):=by exact_mod_cast ha
    have K:0<(C:ℝ):=by exact_mod_cast hc
    have L:(C:ℝ)<A+A*w:=by exact_mod_cast red
    have prod:(A:ℝ)*x*(x-w)=C:=by linarith
    have pos:0<x-w:=(mul_pos_iff_of_pos_left (mul_pos H X)).mp (by rw [prod];exact K)
    have gap:x<(w:ℝ)+1:=by
      by_contra! hn
      have a:0≤x-w-1:=by linarith
      have b:0≤(A:ℝ)*x*(x-w-1):=mul_nonneg (mul_pos H X).le a
      nlinarith [mul_nonneg H.le a]
    have floor:b k i=w:=Int.floor_eq_iff.mpr ⟨by change (w:ℝ)≤x;linarith,gap⟩
    rw [floor]
    refine ⟨hw.symm,⟨q,?_⟩⟩
    exact mul_left_cancel₀ ha.ne' (by linear_combination hq : A*(A*w^2)=A*(C*q))

structure Form where
  a:ℤ
  b:ℤ
  c:ℤ
  deriving Repr, DecidableEq

def Form.step (F:Form) (w:ℤ) : Form :=
  ⟨F.b*w+F.c-F.a*w^2, w*(2*F.a*w-F.b), F.a*w^2⟩

noncomputable def coeffs (k:ℕ) : ℕ→Form
  | 0=>⟨1,0,k⟩
  | i+1=>(coeffs k i).step (b k i)

theorem coeffs_correct {k:ℕ} (hk:1≤k) (hs:¬IsSquare k) (i:ℕ) :
    let F:=coeffs k i
    0<F.a ∧ 0<F.c ∧ (F.a:ℝ)*(r k i)^2=(F.b:ℝ)*r k i+F.c := by
  induction i with
  | zero=>
    refine ⟨by norm_num [coeffs],by simp only [coeffs,Int.natCast_pos];omega,?_⟩
    simp [coeffs,r,Real.sq_sqrt (show 0≤(k:ℝ) by positivity)]
  | succ i ih=>
    obtain ⟨ap,cp,eqn⟩:=ih
    let F:=coeffs k i
    let x:=r k i
    let w:=b k i
    change (F.a:ℝ)*x^2=F.b*x+F.c at eqn
    have wr:0<w:=Sykora.digit_pos hk hs _
    have wp:0<(w:ℝ):=by exact_mod_cast wr
    have ar:0<(F.a:ℝ):=by exact_mod_cast ap
    have cr:0<(F.c:ℝ):=by exact_mod_cast cp
    have xp:0<x:=lt_of_lt_of_le zero_lt_one (Sykora.orbit hk hs i).2
    have lo:0<x-w:=sub_pos.mpr (lt_of_le_of_ne (Int.floor_le x) ((Sykora.orbit hk hs i).1.ne_int w).symm)
    have xb:0<(F.a:ℝ)*x-F.b:=by
      apply (mul_pos_iff_of_pos_left xp).mp
      nlinarith
    have aa: 0<(F.b:ℝ)*w+F.c-F.a*w^2:=by
      nlinarith [mul_pos lo (show 0<(F.a:ℝ)*x-F.b+F.a*w by positivity)]
    refine ⟨by change 0<F.b*w+F.c-F.a*w^2;exact_mod_cast aa,
      by change 0<F.a*w^2;positivity,?_⟩
    change ((F.b*w+F.c-F.a*w^2:ℤ):ℝ)*((w:ℝ)/(x-w))^2=
        ((w*(2*F.a*w-F.b):ℤ):ℝ)*((w:ℝ)/(x-w))+↑(F.a*w^2)
    push_cast
    field_simp [ne_of_gt lo]
    linear_combination -eqn

theorem coeffs_reduced {k:ℕ} (hk:1≤k) (hs:¬IsSquare k) (i:ℕ) :
    (coeffs k (i+1)).c < (coeffs k (i+1)).a + (coeffs k (i+1)).b := by
  have h:0<(coeffs k i).c:=(coeffs_correct hk hs i).2.1
  simp only [coeffs, Form.step]
  linarith

theorem canonical {k i:ℕ} (hk:1≤k) (hs:¬IsSquare k) (hi : 0 < i) :
    (∃ p > 0, ∀ j ≥ i+1,b k (j+p)=b k j) ↔
    (coeffs k i).a ∣ (coeffs k i).b ∧
      (coeffs k i).a*(coeffs k i).c ∣ (coeffs k i).b^2 := by
  obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨ha,hc,eqn⟩:=coeffs_correct hk hs (i+1)
  exact reduced_iff hk hs ha hc (coeffs_reduced hk hs i) eqn
end SykoraForm
#print axioms SykoraForm.canonical

namespace SykoraForm
open OMA.S_oeis_a233592

def Form.digit (F:Form) : ℤ :=
  (F.b+Int.sqrt (F.b^2+4*F.a*F.c))/(2*F.a)

def data (k:ℕ) : ℕ→Form
  | 0=>⟨1,0,k⟩
  | i+1=>let F:=data k i; F.step F.digit

theorem floor_root {x:ℝ} (hx:0<x) {A B C:ℤ} (ha:0<A) (hc:0<C)
    (eqn:(A:ℝ)*x^2=(B:ℝ)*x+C) : ⌊x⌋=(Form.mk A B C).digit := by
  let Δ:=B^2+4*A*C
  have disc:0≤Δ:=by dsimp only [Δ];positivity
  have AR:0<(A:ℝ):=by exact_mod_cast ha
  have CR:0<(C:ℝ):=by exact_mod_cast hc
  have xp:0<(A:ℝ)*x-B:=by
    apply (mul_pos_iff_of_pos_left hx).mp
    nlinarith
  have lin:0≤2*(A:ℝ)*x-B:=by nlinarith [mul_pos AR hx]
  have sq:((Δ:ℤ):ℝ)=(2*(A:ℝ)*x-B)^2:=by
    dsimp only [Δ];push_cast;linear_combination -4*A*eqn
  have root:Real.sqrt (Δ:ℝ)=2*(A:ℝ)*x-B:=by rw [sq,Real.sqrt_sq lin]
  have formula:x=((B:ℝ)+Real.sqrt (Δ:ℝ))/((2*A:ℤ):ℝ):=by
    rw [root];push_cast;field_simp;ring
  have rnd:⌊Real.sqrt (Δ:ℝ)⌋=Int.sqrt Δ:=by
    have E:(Δ.toNat:ℤ)=Δ:=Int.toNat_of_nonneg disc
    rw [←E]
    norm_cast
    exact Real.floor_real_sqrt_eq_nat_sqrt
  rw [formula,Int.floor_div_cast_of_nonneg (by omega : 0≤2*A),Int.floor_intCast_add,rnd]
  simp [Form.digit,Δ,add_comm]

theorem data_eq (k:ℕ) (hk:1≤k) (hs:¬IsSquare k) (i:ℕ) : data k i=coeffs k i := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    simp only [data,coeffs,ih]
    congr 1
    obtain ⟨hp,hc,eqn⟩:=coeffs_correct hk hs i
    exact (floor_root (lt_of_lt_of_le zero_lt_one (Sykora.orbit hk hs i).2) hp hc eqn).symm

/-- Arbitrary-period, arbitrary-index recognition by two divisibility tests,
using only integer square roots and arithmetic on the radicand itself. -/
theorem periodic_iff_divisibility {k i:ℕ} (hk:1≤k) (hs:¬IsSquare k) (hi : 0 < i) :
    (∃ p > 0, ∀ j ≥ i+1,b k (j+p)=b k j) ↔
    (data k i).a ∣ (data k i).b ∧ (data k i).a*(data k i).c ∣ (data k i).b^2 := by
  rw [data_eq k hk hs i];exact canonical hk hs hi
end SykoraForm
#print axioms SykoraForm.periodic_iff_divisibility
