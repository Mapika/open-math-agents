import FormTrace

/-! The fixed terminal digit determines a quadratic field containing the square
root. The square test below is derived from the discriminant of the integer
quadratic forms attached to the actual registered orbit. -/
namespace SykoraForm
open OMA.S_oeis_a233592 Finset
open private vanish from FormTrace

def Form.disc (F:Form) : ℤ := F.b^2+4*F.a*F.c

theorem step_disc (F:Form) (w:ℤ) : (F.step w).disc=w^2*F.disc :=by
  simp only [Form.step,Form.disc]
  ring

theorem data_disc {k:ℕ} (hk:1≤k) (hs:¬IsSquare k) (n:ℕ) :
    (data k n).disc=4*k*(∏ i ∈ range n,b k i)^2 :=by
  rw [data_eq k hk hs n]
  induction n with
  | zero=>simp [coeffs,Form.disc]
  | succ n ih=>
    simp only [coeffs,step_disc,prod_range_succ,ih]
    ring

/-- The terminal digit bounds the radicand and determines its square class;
the starting index and the positive period are arbitrary. -/
theorem terminal_field {k n q:ℕ} (hk:1≤k) (hs:¬IsSquare k)
    (digit:b k n=q) (per:∃ p > 0, ∀ j ≥ n,b k (j+p)=b k j) :
    k < (q+1)^2 ∧ IsSquare (k*q*(q+4)) :=by
  let x:=r k n
  have hmon:=Sykora.digit_mono hk hs (Nat.zero_le n)
  change b k 0 ≤ b k n at hmon
  rw [digit] at hmon
  have top:Real.sqrt (k:ℝ)<(q:ℝ)+1:=
    lt_of_lt_of_le (Int.lt_floor_add_one _) (by
      have h : (↑(b k 0):ℝ) ≤ (q:ℝ):=by exact_mod_cast hmon
      change (↑(b k 0):ℝ)+1 ≤ (q:ℝ)+1;linarith)
  constructor
  · have r0:=Real.sqrt_nonneg (k:ℝ)
    have kk:=Real.sq_sqrt (show 0≤(k:ℝ) by positivity)
    have eq:(k:ℝ)<((q:ℝ)+1)^2:=by nlinarith [sq_lt_sq' (by linarith : -((q:ℝ)+1)<Real.sqrt (k:ℝ)) top]
    exact_mod_cast eq
  let F:=coeffs k n
  let J:=∏ i ∈ range n,b k i
  have ap:0<F.a:=(coeffs_correct hk hs n).1
  have ep:= (coeffs_correct hk hs n).2.2
  change (F.a:ℝ)*x^2=F.b*x+F.c at ep
  have eqn:=Sykora.fixed_quad hk hs per
  dsimp only at eqn
  rw [digit] at eqn
  push_cast at eqn
  change 1*x^2+ -(q:ℝ)*x+ -(q:ℝ)=0 at eqn
  have e:(↑(F.b-F.a*(q:ℤ)):ℝ)*x+↑(F.c-F.a*(q:ℤ))=0:=by
    push_cast
    linear_combination F.a*eqn-ep
  obtain ⟨b0,c0⟩:=vanish (Sykora.orbit hk hs n).1 _ _ e
  have disc:=data_disc hk hs n
  rw [data_eq k hk hs n] at disc
  change F.b^2+4*F.a*F.c=4*(k:ℤ)*J^2 at disc
  rw [sub_eq_zero.mp b0,sub_eq_zero.mp c0] at disc
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨(2*(k:ℚ)*J)/F.a,?_⟩
  have ar:(F.a:ℚ)≠0:=by exact_mod_cast ap.ne'
  have dr: ((F.a:ℚ)*q)^2+4*F.a*(F.a*q)=4*(k:ℚ)*J^2:=by exact_mod_cast disc
  push_cast
  field_simp [ar]
  linear_combination dr
end SykoraForm
#print axioms SykoraForm.terminal_field

namespace SykoraForm
open OMA.S_oeis_a233592
open private positive_fixed vanish from FormTrace

theorem data_digit {k:ℕ} (hk:1≤k) (hs:¬IsSquare k) (i:ℕ) :
    (data k i).digit=b k i :=by
  rw [data_eq k hk hs i]
  obtain ⟨hp,hc,eqn⟩:=coeffs_correct hk hs i
  exact (floor_root (lt_of_lt_of_le zero_lt_one (Sykora.orbit hk hs i).2) hp hc eqn).symm

theorem fixed_test {k i:ℕ} (hk:1≤k) (hs:¬IsSquare k) :
    (∃ p > 0, ∀ j ≥ i, b k (j+p)=b k j) ↔
    (data k i).b=(data k i).a*(data k i).digit ∧ (data k i).c=(data k i).b :=by
  rw [data_digit hk hs i,data_eq k hk hs i]
  let F:=coeffs k i
  let q:=b k i
  let x:=r k i
  have ⟨ap,cp,eqn⟩:=coeffs_correct hk hs i
  change (F.a:ℝ)*x^2=F.b*x+F.c at eqn
  change _ ↔ F.b=F.a*q ∧ F.c=F.b
  constructor
  · intro h
    have e:=Sykora.fixed_quad hk hs h
    dsimp only at e
    push_cast at e
    change 1*x^2+ -(q:ℝ)*x+ -(q:ℝ)=0 at e
    have eq':(↑(F.b-F.a*q):ℝ)*x+↑(F.c-F.a*q)=0:=by
      push_cast
      linear_combination F.a*e-eqn
    obtain ⟨L,R⟩:=vanish (Sykora.orbit hk hs i).1 _ _ eq'
    exact ⟨sub_eq_zero.mp L,(sub_eq_zero.mp R).trans (sub_eq_zero.mp L).symm⟩
  · rintro ⟨L,R⟩
    rw [R,L] at eqn
    push_cast at eqn
    apply positive_fixed hk hs q (Sykora.digit_pos hk hs i)
    apply (mul_left_cancel₀ (show (F.a:ℝ)≠0 by exact_mod_cast ap.ne'))
    change (F.a:ℝ)*x^2=F.a*(q*(x+1))
    linear_combination eqn

/-- With a ceiling on the terminal digit, the integer algorithm terminates
for every genuine radicand without any assumption about its preperiod. -/
theorem search_terminates {k:ℕ} (hk:1≤k) (hs:¬IsSquare k) (Q:ℤ) :
    ∃ i, Q<(data k i).digit ∨
       ((data k i).b=(data k i).a*(data k i).digit ∧ (data k i).c=(data k i).b) :=by
  by_cases beyond:∃ i,Q<b k i
  · obtain ⟨i,hi⟩:=beyond
    exact ⟨i,Or.inl ((data_digit hk hs i).symm ▸ hi)⟩
  push_neg at beyond
  obtain ⟨ub,⟨i,hi⟩,bd⟩:=Int.exists_greatest_of_bdd (P:=fun z=>∃j,b k j=z)
    ⟨Q,fun z ⟨j,hj⟩=>hj ▸ beyond j⟩ ⟨b k 0,0,rfl⟩
  have stay (j:ℕ) (hj:i≤j):b k j=ub:=le_antisymm (bd _ ⟨j,rfl⟩) (hi ▸ Sykora.digit_mono hk hs hj)
  exact ⟨i,Or.inr ((fixed_test hk hs).mp ⟨1,by decide,fun j hj=>(stay _ (by omega)).trans (stay _ hj).symm⟩)⟩
end SykoraForm
#print axioms SykoraForm.search_terminates
