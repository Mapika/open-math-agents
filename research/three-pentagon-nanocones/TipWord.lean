import RimStarts
/-! The side-one boundary in cubic-start coordinates. -/
open OMA.S_oeis_a197988 NanoconeRotation NanoconeRimStarts Equiv
namespace NanoconeTipWord
private theorem cyclic {k} (p : Perm (Fin k)) (d) : p.IsCycleOn (orbit p d) := by
  have mem u : u ∈ orbit p d ↔ p.SameCycle d u := by simp [orbit]
  refine ⟨⟨fun _ hu => (mem _).2 ((mem _).1 hu).apply_right,p.injective.injOn,?_⟩,
    fun _ ha _ hb => ((mem _).1 ha).symm.trans ((mem _).1 hb)⟩
  intro y hy
  exact ⟨p.symm y,(mem _).2 ((mem _).1 hy).symm_apply_right,p.apply_symm_apply y⟩

def u (M : MapData) (a : Fin M.size) (i : Fin 9) := (face M^i.val) a
private theorem powmod {M : MapData} (hp:IsPatch (boundary 1) M) {a} (ha:a∈outside M) (i:ℕ) :
    (face M^(i%9)) a=(face M^i) a := by
  have cc := (cyclic (face M) M.root).pow_card_apply ha
  change (face M^(outside M).card) a=a at cc
  rw [outside_length hp] at cc
  have nine : (face M^9) a=a := cc
  have times (k:ℕ) : ((face M^9)^k) a=a := by induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',Perm.mul_apply,ih,nine]
  conv_rhs => rw [←Nat.mod_add_div i 9,pow_add,pow_mul,Perm.mul_apply,times]

theorem add {M} (hp:IsPatch (boundary 1) M) {a} (ha:a∈outside M) (i j : Fin 9) :
    u M a (i+j)=(face M^j.val) (u M a i) := by
  change (face M^((i.val+j.val)%9)) a=_
  rw [powmod hp ha,Nat.add_comm,pow_add];rfl

theorem next {M} (hp:IsPatch (boundary 1) M) {a} (ha:a∈outside M) (i : Fin 9) :
    face M (u M a i)=u M a (i+1) := by simpa using (add hp ha i 1).symm

theorem inj {M} (hp:IsPatch (boundary 1) M) {a} (ha:a∈outside M) : Function.Injective (u M a) := by
  intro i j h
  have cyc := cyclic (face M) M.root
  have P : (orbit (face M) M.root).card=9 := outside_length hp
  exact Fin.ext (((cyc.pow_apply_eq_pow_apply ha).1 h).eq_of_lt_of_lt (by rw [P];exact i.isLt) (by rw [P];exact j.isLt))

theorem anchored {M a} (hp:IsPatch (boundary 1) M) (ha:a∈outside M) (cub:degree M a=3) :
    ∀i : Fin 9, degree M (u M a i)=if i.val%3=0 then 3 else 2 := by
  obtain ⟨t,ht,hword⟩ := hp.2.2.2.2.2.2.2.2.2.2.2.2
  have N : (outside M).card=9 := outside_length hp
  have E (i : Fin 9) : (boundaryWord M t)[i.val]?=some (degree M (u M t i)) := by
    simp [boundaryWord,u,N]
  obtain ⟨s,hs,eqn⟩ := (cyclic (face M) M.root).exists_pow_eq ht ha
  change s<(outside M).card at hs;rw [N] at hs
  let start : Fin 9 := ⟨s,hs⟩
  have back (i : Fin 9) : u M a i=u M t (start+i) := by rw [add hp ht];exact congrArg (face M^i.val) eqn.symm
  have deg0 : degree M (u M t start)=3 := by change degree M ((face M^s) t)=3;rw [eqn];exact cub
  rcases hword with fwd|rev
  · have W : ∀ j : Fin 9, degree M (u M t j)=if j.val%3=2 then 3 else 2 := by
      intro j;have G := E j;rw [fwd] at G
      fin_cases j <;> exact Option.some.inj G.symm
    rw [W] at deg0
    intro i;rw [back,W]
    have law : ∀ s i : Fin 9, (if s.val%3=2 then 3 else 2)=3 →
        (if (s+i).val%3=2 then 3 else 2)=(if i.val%3=0 then 3 else 2) := by decide
    exact law _ _ deg0
  · have W : ∀ j : Fin 9, degree M (u M t j)=if j.val%3=0 then 3 else 2 := by
      intro j;have G := E j;rw [rev] at G
      fin_cases j <;> exact Option.some.inj G.symm
    rw [W] at deg0
    intro i;rw [back,W]
    have law : ∀ s i : Fin 9, (if s.val%3=0 then 3 else 2)=3 →
        (if (s+i).val%3=0 then 3 else 2)=(if i.val%3=0 then 3 else 2) := by decide
    exact law _ _ deg0
end NanoconeTipWord
#print axioms NanoconeTipWord.anchored
