import PhaseTurns
namespace NanoconeFlow
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeRotation NanoconeRimOffsets NanoconeRimStarts NanoconeSectors NanoconeParity Equiv Finset
open private phaseIndex_inj from RimOffsets
open private end_inj from SpokeVertices

/-- Every spoke appears once in the three consecutive physical copies of the
template. This bijection concerns darts, even for two spokes ending at the same vertex. -/
theorem scheduled {g:Perm (Fin 3)} {n} (hn:0<n) (rot:g*g≠1)
    (v:ConeCount.Symmetric.fixed n g) {a} (ha:a∈outside v.1.out.val) (fwd:Bool)
    (word:boundaryWord v.1.out.val a=if fwd then boundary n else (boundary n).reverse)
    (F:Fin v.1.out.val.size→ℤ) :
    (∑d∈ends v.1.out.val,F d)=∑ j:Fin 3,∑u:Fin n,F (spokeEnd v.1.out.val (cubicAt a fwd j.val u)) :=by
  classical
  let M:=v.1.out.val
  let L:=2*n+1
  have hp:=v.1.out.property
  obtain ⟨_,phase⟩:=global_phase hn rot v ha fwd word
  let A (z : Fin 3 × Fin n) := cubicAt a fwd z.1.val z.2
  have inc (z) : A z∈cubic M :=by
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.pow_right⟩,?_⟩
    exact (phase z.1 (phaseIndex fwd z.2)).1.mpr ⟨_,rfl⟩
  have inj : Function.Injective A :=by
    rintro ⟨p,i⟩ ⟨q,j⟩ eqn
    let pos (x:Fin 3) (u:Fin n):=x.val*L+(phaseIndex fwd u).val
    have e := ((NanoconeEar.cyclic (face M) M.root).pow_apply_eq_pow_apply ha).1
      (show ((face M)^pos p i) a = ((face M)^pos q j) a from eqn)
    change pos p i ≡ pos q j [MOD (outside M).card] at e
    rw [show (outside M).card=3*L from outside_length hp] at e
    have lt (x) (u):pos x u<3*L:=calc
      _ < x.val*L+L:=Nat.add_lt_add_left (phaseIndex fwd u).isLt _
      _ = (x.val+1)*L:=by rw [Nat.add_mul];omega
      _ ≤ 3*L:=Nat.mul_le_mul_right _ x.isLt
    have bounds:= e.eq_of_lt_of_lt (lt p i) (lt q j)
    have quot (x:Fin 3) (u:Fin n) : pos x u/L=x.val:=by
      unfold pos
      rw [Nat.mul_comm x.val L,Nat.mul_add_div (show 0<L by dsimp [L];omega),Nat.div_eq_of_lt (phaseIndex fwd u).isLt,Nat.add_zero]
    have pq:p=q:=Fin.ext ((quot _ _).symm.trans ((congrArg (· /L) bounds).trans (quot _ _)))
    subst q
    congr 1
    apply phaseIndex_inj fwd
    apply Fin.ext
    exact Nat.add_left_cancel bounds
  have all:(univ.image A)=cubic M:=by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr (fun z _=>inc z)
    · rw [card_image_of_injective _ inj,cubic_count hp]
      simp
  change ∑ d∈(cubic M).image (spokeEnd M),F d=_
  rw [sum_image (fun a _ b _ h=>end_inj M h),←all,sum_image (fun a _ b _ h=>inj h)]
  exact Fintype.sum_prod_type _

end NanoconeFlow
#print axioms NanoconeFlow.scheduled
