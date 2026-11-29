import Mathlib

/-!
# A finite-node p-adic interpolation bound

This is the uniform branch-counting step in the almost-all result for A130654.
The integer-valued factors of a finite polynomial presentation are reduced
modulo a monic node polynomial before rational Lagrange interpolation.
-/
namespace BernoulliInterpolation
open Finset Polynomial
variable (p : ℕ) [Fact p.Prime]

private theorem norm_prod {ι} (s : Finset ι) (f : ι→ℚ) :
    padicNorm p (∏ i∈s,f i)=∏ i∈s,padicNorm p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi e => simp [hi,e]

theorem inverse_difference_le {i j L:ℕ} (hi:i≤L) (hj:j≤L) (ne:i≠j) :
    padicNorm p (((i:ℚ)-j)⁻¹)≤L := by
  let z:ℤ := i-j
  have hn : z≠0 := by dsimp [z];omega
  have A : z.natAbs≤L := by
    rcases le_or_gt i j with H|H
    · rw [show z= -((j-i:ℕ):ℤ) by dsimp [z];omega,Int.natAbs_neg,Int.natAbs_natCast];omega
    · rw [show z=((i-j:ℕ):ℤ) by dsimp [z];omega,Int.natAbs_natCast];omega
  have e : p^padicValNat p z.natAbs≤z.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) pow_padicValNat_dvd
  have hz : (z:ℚ)≠0 := by exact_mod_cast hn
  rw [show ((i:ℚ)-j)=(z:ℚ) by dsimp [z];push_cast;rfl,padicNorm.eq_zpow_of_nonzero (inv_ne_zero hz),padicValRat.inv,neg_neg,padicValRat.of_int]
  change (p:ℚ)^((padicValNat p z.natAbs : ℕ):ℤ)≤L
  exact_mod_cast e.trans A

theorem lagrange_bound (s : Finset ℕ) (hs:s.Nonempty) (L:ℕ) (bound:∀ i∈s,i≤L)
    (Q : ℚ[X]) (degree:Q.degree<s.card) :
    ∃ i∈s, padicNorm p (Q.eval 0) ≤ padicNorm p (Q.eval i)*(L:ℚ)^(s.card-1) := by
  classical
  have inj : Set.InjOn (fun i:ℕ => (i:ℚ)) s := fun i _ j _ h => by change (i:ℚ)=(j:ℚ) at h;exact_mod_cast h
  let w (i:ℕ) : ℚ := (Lagrange.basis s (fun i:ℕ=>(i:ℚ)) i).eval 0
  have wbound (i:ℕ) (hi:i∈s) : padicNorm p (w i) ≤ (L:ℚ)^(s.card-1) := by
    change padicNorm p ((evalRingHom 0) (∏ j∈s.erase i,Lagrange.basisDivisor (i:ℚ) j)) ≤ _
    rw [map_prod,norm_prod]
    calc _ ≤ ∏ _j∈s.erase i,(L:ℚ) := by
              apply prod_le_prod (fun _ _ => padicNorm.nonneg _)
              intro j hj
              obtain ⟨nne,mem⟩ := mem_erase.1 hj
              change padicNorm p (Polynomial.eval (0:ℚ) (Lagrange.basisDivisor (i:ℚ) j))≤_
              simp only [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,zero_sub,padicNorm.mul,padicNorm.neg]
              calc _ ≤ padicNorm p (((i:ℚ)-j)⁻¹)*1 :=
                           mul_le_mul_of_nonneg_left (padicNorm.of_nat _) (padicNorm.nonneg _)
                   _ ≤ _ := by simpa using inverse_difference_le p (bound _ hi) (bound _ mem) nne.symm
         _ = _ := by simp [Finset.card_erase_of_mem hi]
  have h := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate inj degree)
  rw [Lagrange.interpolate_apply,eval_finsetSum] at h
  simp only [eval_mul,eval_C] at h
  by_contra! bad
  have impossible := padicNorm.sum_lt (p:=p) hs (F:=fun i:ℕ => Q.eval (i:ℚ) * w i)
    (fun i hi => by rw [padicNorm.mul];exact (mul_le_mul_of_nonneg_left (wbound i hi) (padicNorm.nonneg _)).trans_lt (bad i hi))
  change padicNorm p (∑ i∈s, Q.eval (i:ℚ) * (Lagrange.basis s (fun j:ℕ => (j:ℚ)) i).eval 0) < _ at impossible
  rw [←h] at impossible
  exact (lt_irrefl _ impossible)
end BernoulliInterpolation

namespace BernoulliInterpolation
open Finset Polynomial
variable (p : ℕ) [Fact p.Prime]

/-- A finite sum of rationally weighted integer polynomials, sampled at integers. -/
def sample {ι:Type*} (s:Finset ι) (L:ℚ[X]) (w:ι→ℚ) (R:ι→ℤ[X]) (z:ℤ) : ℚ :=
  L.eval (z:ℚ)+∑ i∈s,w i*(R i).eval z

theorem finite_interpolation {ι:Type*} (I:Finset ι) (s:Finset ℕ) (hs:s.Nonempty)
    (M:ℕ) (bounded:∀ i∈s,i≤M) (L:ℚ[X]) (dl:L.degree<s.card)
    (w:ι→ℚ) (R:ι→ℤ[X]) (hn:0<padicNorm p (L.eval 0))
    (small:∀ i∈I,padicNorm p (w i)<padicNorm p (L.eval 0)) :
    ∃ j∈s, padicNorm p (L.eval 0) ≤
      padicNorm p (sample I L w R j)*(M:ℚ)^(s.card-1) := by
  classical
  let g : ℤ[X] := ∏ j∈s,(X-C (j:ℤ))
  have mono : g.Monic := monic_prod_of_monic s _ (fun j _ => monic_X_sub_C _)
  have gd : g.degree=s.card :=
    by rw [degree_eq_natDegree mono.ne_zero];congr 1;exact natDegree_finsetProd_X_sub_C_eq_card s (fun j => (j:ℤ))
  let U (i:ι) := R i %ₘ g
  have du (i:ι) : (U i).degree<s.card := by
    rw [←gd];exact degree_modByMonic_lt _ mono
  let P : ℚ[X] := L+∑ i∈I,C (w i)*(U i).map (Int.castRingHom ℚ)
  have dp : P.degree<s.card := by
    apply (degree_add_le _ _).trans_lt (max_lt dl ?_)
    apply (degree_sum_le _ _).trans_lt
    apply (Finset.sup_lt_iff (by simp)).mpr
    intro i _
    by_cases hw:w i=0
    · simp [hw]
    · rw [degree_C_mul hw]
      exact degree_map_le.trans_lt (du i)
  have ep (z:ℤ) : P.eval (z:ℚ)=sample I L w U z := by
    simp only [P,sample,eval_add,eval_finsetSum,eval_mul,eval_C,eval_map]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact eval₂_at_apply (Int.castRingHom ℚ) z
  have eqnode (j:ℕ) (hj:j∈s) : P.eval (j:ℚ)=sample I L w R j := by
    rw [←Int.cast_natCast (R:=ℚ) j,ep,sample,sample]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    have ez : (evalRingHom (j:ℤ)) g=0 := by
      rw [show g=∏ v∈s,(X-C (v:ℤ)) by rfl,map_prod]
      exact Finset.prod_eq_zero hj (by simp)
    have e := eval₂_modByMonic_eq_self_of_root (f:=RingHom.id ℤ) (p:=R i) (q:=g) (x:=(j:ℤ))
        (by simpa using ez)
    simpa [U] using e
  have tail : padicNorm p (∑ i∈I,w i*((U i).eval 0:ℤ))<padicNorm p (L.eval 0) := by
    apply padicNorm.sum_lt' _ hn
    intro i hi
    rw [padicNorm.mul]
    exact (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _)).trans_lt (small i hi)
  have e0 := ep 0
  simp only [sample,Int.cast_zero] at e0
  have norm0 : padicNorm p (P.eval 0)=padicNorm p (L.eval 0) := by
    rw [e0,padicNorm.add_eq_max_of_ne (ne_of_gt tail),max_eq_left tail.le]
  obtain ⟨j,hj,h⟩ := lagrange_bound p s hs M bounded P dp
  exact ⟨j,hj,by rwa [norm0,eqnode j hj] at h⟩
end BernoulliInterpolation

namespace BernoulliInterpolation
open Finset Polynomial

def mahler (a:ℕ→ℚ) (n:ℕ) : ℚ := ∑ j∈range (n+1),a j*n.choose j

/-- A branch with Kummer's finite-difference divisibility cannot be very small
on 2t+1 distinct integer nodes bounded by M, where t is the initial valuation. -/
theorem mahler_bound (p:ℕ) [Fact p.Prime] (hp:3≤p) (a:ℕ→ℚ) (t:ℕ)
    (nz:a 0≠0) (ht:padicValRat p (a 0)=t)
    (growth:∀ j, a j≠0 → (j:ℤ)≤padicValRat p (a j))
    (s:Finset ℕ) (M:ℕ) (card:s.card=2*t+1) (bnd:∀ j∈s,j≤M) :
    ∃ i∈s, padicNorm p (a 0) ≤ padicNorm p (mahler a i)*(M:ℚ)^(2*t) := by
  classical
  let d:=2*t+1
  let w (j:ℕ):ℚ := a j/j.factorial
  let R (j:ℕ) := descPochhammer ℤ j
  let L : ℚ[X] := ∑ j∈range d,C (w j)*(R j).map (Int.castRingHom ℚ)
  have hs:s.Nonempty := Finset.card_pos.mp (by omega)
  have dM:d≤M+1 := by
    have sub:s⊆range (M+1) := fun j hj => Finset.mem_range.mpr (by have := bnd j hj;omega)
    have h:=Finset.card_le_card sub
    simpa only [d,card,Finset.card_range] using h
  have E (j n:ℕ) : w j*((R j).eval (n:ℤ):ℤ)=a j*n.choose j := by
    rw [show (R j).eval (n:ℤ)=(n.descFactorial j:ℕ) from descPochhammer_eval_eq_descFactorial ℤ n j, Nat.descFactorial_eq_factorial_mul_choose]
    dsimp [w]
    push_cast
    field_simp
  have EL (n:ℕ) : L.eval (n:ℚ)=∑ j∈range d,a j*n.choose j := by
    simp only [L,eval_finsetSum,eval_mul,eval_C,eval_map]
    apply sum_congr rfl
    intro j _
    have e := eval₂_at_apply (p:=R j) (Int.castRingHom ℚ) (n:ℤ)
    rw [show (n:ℚ)=(Int.castRingHom ℚ) (n:ℤ) by simp,e]
    exact E j n
  have E0 : L.eval 0=a 0 := by
    simpa [d,Finset.sum_range_succ',Nat.choose_eq_zero_of_lt] using EL 0
  have dL : L.degree<s.card := by
    apply (degree_sum_le _ _).trans_lt
    apply (Finset.sup_lt_iff (by simp)).mpr
    intro j hj
    by_cases hw:w j=0
    · simp [hw]
    · rw [degree_C_mul hw]
      apply degree_map_le.trans_lt
      apply degree_le_natDegree.trans_lt
      rw [show (R j).natDegree=j from descPochhammer_natDegree ℤ j,card]
      exact_mod_cast Finset.mem_range.mp hj
  have hn : 0<padicNorm p (L.eval 0) := E0 ▸
    lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero nz).symm
  have sm (j:ℕ) (hj:j∈Ico d (M+1)) : padicNorm p (w j)<padicNorm p (L.eval 0) := by
    rw [E0]
    by_cases az:a j=0
    · simpa [w,az,E0] using E0 ▸ hn
    have gj := growth j az
    have fl := sub_one_mul_padicValNat_factorial (p:=p) j
    have hfac : 2*padicValNat p j.factorial≤j := by
      calc 2*padicValNat p j.factorial ≤ (p-1)*padicValNat p j.factorial :=
              Nat.mul_le_mul_right _ (by omega)
           _ ≤ j := fl ▸ Nat.sub_le j _
    have v : (t:ℤ)<padicValRat p (w j) := by
      dsimp [w]
      rw [padicValRat.div az (by positivity),padicValRat.of_nat]
      have := (mem_Ico.mp hj).1
      dsimp [d] at this
      omega
    rw [padicNorm.eq_zpow_of_nonzero (show w j≠0 from div_ne_zero az (by positivity)),padicNorm.eq_zpow_of_nonzero nz,ht]
    exact zpow_lt_zpow_right₀ (by exact_mod_cast (Fact.out:p.Prime).one_lt) (by omega)
  obtain ⟨j,hj,H⟩ := finite_interpolation p (Ico d (M+1)) s hs M bnd L dL w R hn sm
  have ej : sample (Ico d (M+1)) L w R j = mahler a j := by
    simp only [sample,Int.cast_natCast,EL,E,mahler]
    rw [Finset.sum_range_add_sum_Ico _ dM]
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by have := bnd j hj;omega))
    intro v _ no
    rw [Nat.choose_eq_zero_of_lt (by simp at no;omega)];simp
  refine ⟨j,hj,?_⟩
  simpa only [E0,ej,card,Nat.add_sub_cancel] using H
end BernoulliInterpolation

namespace BernoulliInterpolation
open Finset
/-- At most 2t integers can violate the interpolation threshold. This is
uniform in the prime and does not assume nonsingular Bernoulli branches. -/
theorem branch_card (p:ℕ) [Fact p.Prime] (hp:3≤p) (f:ℕ→ℚ) (t M:ℕ)
    (nz:f 0≠0) (val:padicValRat p (f 0)=t)
    (kummer:∀ j, (fwdDiff 1)^[j] f 0≠0 → (j:ℤ)≤padicValRat p ((fwdDiff 1)^[j] f 0)) :
    ((range (M+1)).filter fun i => padicNorm p (f i)*(M:ℚ)^(2*t)<padicNorm p (f 0)).card≤2*t := by
  let a (j:ℕ) := ((fwdDiff 1)^[j]) f 0
  have eq (n:ℕ) : mahler a n=f n := by
    simpa [mahler,a,nsmul_eq_mul,mul_comm] using (shift_eq_sum_fwdDiff_iter (1:ℕ) f n 0).symm
  by_contra! above
  let B := (range (M+1)).filter fun i => padicNorm p (f i)*(M:ℚ)^(2*t)<padicNorm p (f 0)
  obtain ⟨s,hsub,hs⟩ := Finset.exists_subset_card_eq (s:=B) (show 2*t+1≤B.card from above)
  have bd (i) (hi:i∈s) := (mem_filter.mp (hsub hi)).1
  obtain ⟨i,hi,viol⟩ := mahler_bound p hp a t nz val kummer s M hs
    (fun i hi => by have := mem_range.mp (bd i hi);omega)
  have lt := (mem_filter.mp (hsub hi)).2
  rw [eq] at viol
  exact (not_lt_of_ge viol) lt
end BernoulliInterpolation
