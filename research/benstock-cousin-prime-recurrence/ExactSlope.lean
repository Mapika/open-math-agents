import OMAStatements.S_oeis_a213536

/-! A finite-prefix barrier and the exact slope of any bounded-difference orbit in Benstock’s A213536. -/
namespace Benstock
open OMA.S_oeis_a213536
private def raw (j : ℕ) := a (j+1)
private def arg (j : ℕ) := if j%2=0 then j+7 else j+3
private def jump (j : ℕ) := Nat.gcd (arg j) (raw j)
private theorem step (j : ℕ) : raw (j+1) = raw j + jump j := by
  change a (j+2) = a (j+1) + _
  rw [a]
  simp [jump,arg,raw]
private theorem when_hit {j : ℕ} (hp : j%2=0) (e : raw j = 2*j+14) :
    jump j=j+7 := by
  unfold jump arg
  rw [if_pos hp,e,show 2*j+14 = (j+7)*2 by omega,Nat.gcd_mul_right_right]
private theorem invariant (j : ℕ) : 2*j+14 ≤ raw j ∧ raw j%2 = j%2 := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    have pos : 0 < arg j := by unfold arg; split <;> omega
    have posd : 0 < jump j := Nat.gcd_pos_of_pos_left _ pos
    have od : jump j % 2 = 1 := by
      by_contra h
      have dvd : 2 ∣ jump j := Nat.dvd_of_mod_eq_zero (by omega)
      by_cases he : j%2=0
      · have hd := dvd.trans (Nat.gcd_dvd_left (arg j) (raw j))
        simp [arg, he] at hd
        omega
      · have hd := dvd.trans (Nat.gcd_dvd_right (arg j) (raw j))
        omega
    by_cases eq : raw j=2*j+14
    · have dj := when_hit (by omega) eq
      rw [step,dj,eq]
      omega
    · rw [step]
      omega

end Benstock

namespace Benstock
open OMA.S_oeis_a213536
private theorem d_at (j : ℕ) : d (j+2) = jump j := by
  unfold d
  rw [show j+2-1=j+1 by omega]
  change raw (j+1)-raw j=jump j
  rw [step]; omega

/-- A factorial modulus retains every gcd in a bounded orbit. -/
private theorem bounded_period {B : ℕ} (bound : ∀ j, jump j ≤ B) :
    ∃ N T : ℕ, 0<T ∧ ∀ n, N ≤ n → d (n+T) = d n := by
  let L := (B+2).factorial
  have lp : 0 < L := Nat.factorial_pos _
  have parity : 2 ∣ L := Nat.dvd_factorial (by decide) (by omega)
  have divides (i : ℕ) : jump i ∣ L := by
    have pos : 0 < arg i := by unfold arg; split <;> omega
    exact Nat.dvd_factorial (Nat.gcd_pos_of_pos_left _ pos) ((bound i).trans (by omega))
  have equal {i j : ℕ} (hd : i ≡ j [MOD L]) (ha : raw i ≡ raw j [MOD L]) : jump i=jump j := by
    have par := hd.of_dvd parity
    have ag : arg i ≡ arg j [MOD L] := by
      unfold arg
      change i%2=j%2 at par
      rw [par]
      split
      · exact hd.add_right 7
      · exact hd.add_right 3
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd ((ag.dvd_iff (divides i)).mp (Nat.gcd_dvd_left _ _))
        ((ha.dvd_iff (divides i)).mp (Nat.gcd_dvd_right _ _))
    · exact Nat.dvd_gcd ((ag.dvd_iff (divides j)).mpr (Nat.gcd_dvd_left _ _))
        ((ha.dvd_iff (divides j)).mpr (Nat.gcd_dvd_right _ _))
  let state (i : ℕ) : Fin L × Fin L :=
    (⟨i%L,Nat.mod_lt _ lp⟩,⟨raw i%L,Nat.mod_lt _ lp⟩)
  obtain ⟨u,v,huv,he⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := state) (fun _ => Set.mem_univ _)
  have i0 : u ≡ v [MOD L] := congrArg (fun z : Fin L × Fin L => z.1.val) he
  have a0 : raw u ≡ raw v [MOD L] := congrArg (fun z : Fin L × Fin L => z.2.val) he
  have same (j : ℕ) : raw (u+j) ≡ raw (v+j) [MOD L] := by
    induction j with
    | zero => simpa using a0
    | succ j ih =>
      simp only [Nat.add_succ,step]
      have d := equal (i0.add_right j) ih
      rw [d]
      exact ih.add_right _
  refine ⟨u+2,v-u,by omega,?_⟩
  intro n hn
  let j := n-(u+2)
  have hn' : n=u+j+2 := by dsimp [j]; omega
  have hT : n+(v-u)=v+j+2 := by omega
  rw [hT,hn',d_at,d_at]
  exact (equal (i0.add_right j) (same j)).symm

private theorem unbounded_records (h : ∀ B : ℕ, ∃ n, B < d n) :
    {n | IsRecord n}.Infinite := by
  classical
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  let B := (Finset.range (N+3)).sup d
  let k := Nat.find (h B)
  have hk : B < d k := Nat.find_spec (h B)
  have past (i : ℕ) (hi : i<N+3) : d i≤B := Finset.le_sup (Finset.mem_range.mpr hi)
  have late : N+3 ≤ k := by by_contra! hh; exact (Nat.not_le_of_lt hk) (past k hh)
  refine ⟨k,⟨by omega,?_⟩,by omega⟩
  intro i _ hi
  exact lt_of_le_of_lt (not_lt.mp (Nat.find_min (h B) hi)) hk

theorem records_iff_aperiodic : {n | IsRecord n}.Infinite ↔
    ¬∃ N T : ℕ, 0<T ∧ ∀ n, N≤n → d (n+T)=d n := by
  constructor
  · rintro inf ⟨N,T,Tpos,period⟩
    let B := (Finset.range (N+T)).sup d
    have bound (i : ℕ) : d i≤B := by
      induction i using Nat.strong_induction_on with
      | h i ih =>
        by_cases lt : i<N+T
        · exact Finset.le_sup (Finset.mem_range.mpr lt)
        · have eq := period (i-T) (by omega)
          rw [show i-T+T=i by omega] at eq
          exact eq ▸ ih (i-T) (by omega)
    have f : {n | IsRecord n}.Finite := by
      apply Set.Finite.of_injOn (t := ↑(Finset.range (B+1))) (f:=d)
      · exact fun n _ => Finset.mem_range.mpr (by have := bound n; omega)
      · intro n hn m hm h
        change IsRecord n at hn
        change IsRecord m at hm
        rcases lt_trichotomy n m with l|e|g
        · exact False.elim ((ne_of_lt (hm.2 n hn.1 l)) h)
        · exact e
        · exact False.elim ((ne_of_lt (hn.2 m hm.1 g)) h.symm)
      · exact Finset.finite_toSet _
    exact inf f
  · intro nonperiod
    apply unbounded_records
    intro B
    by_contra! h
    apply nonperiod
    exact bounded_period (B:=B) fun j => d_at j ▸ h (j+2)
end Benstock

namespace Benstock
open OMA.S_oeis_a213536

private theorem gap_step {g z : ℤ} (hg : 4≤g) (_hz : 0<z) (odd : z%2=1)
    (div : (g%2=0 ∧ z ∣ g) ∨ (g%2=1 ∧ z ∣ g-8)) : z+2≤g := by
  rcases div with ⟨even,hd⟩ | ⟨go,hd⟩
  · have le := Int.le_of_dvd (by omega : 0<g) hd
    by_contra! bad
    have eq : g=z+1 := by omega
    rw [eq] at hd
    have one : z ∣ 1 := (dvd_add_right (dvd_refl z)).mp hd
    have := Int.le_of_dvd (by decide : (0:ℤ)<1) one
    omega
  · by_cases less : g<8
    · have dv : z ∣ 8-g := by simpa only [neg_sub] using dvd_neg.mpr hd
      have sz := Int.le_of_dvd (by omega : 0<8-g) dv
      omega
    · have sz := Int.le_of_dvd (by omega : 0<g-8) hd
      omega

private theorem increment_as_jump (j : ℕ) : d (j+2)=jump j := by
  unfold d
  rw [show j+2-1=j+1 by omega]
  change raw (j+1)-raw j=jump j
  rw [step]; omega

/-- Any even common multiple of the preceding differences bounds the excess over
the fundamental line, already on a finite prefix of the original recurrence. -/
theorem prefix_barrier {M n : ℕ} (hm : 4≤M) (em : M%2=0) (hn : 2≤n)
    (div : ∀ i : ℕ, 2 ≤ i → i < n → d i ∣ M) : a (n-1)+4 ≤ 2*n+10+M := by
  obtain ⟨j,rfl⟩ : ∃ j,n=j+2 := ⟨n-2,by omega⟩
  have bound (l : ℕ) (ll : l≤j) : raw l + 4 ≤ 2*l+14+M := by
    induction l with
    | zero => change 14+4 ≤ 2*0+14+M; omega
    | succ l ih =>
      have prev := ih (by omega)
      have dd := div (l+2) (by omega) (by omega)
      rw [increment_as_jump] at dd
      have jm : (jump l:ℤ) ∣ (M:ℤ) := by exact_mod_cast dd
      have ja : (jump l:ℤ) ∣ (arg l:ℤ) := by exact_mod_cast Nat.gcd_dvd_left (arg l) (raw l)
      have jr : (jump l:ℤ) ∣ (raw l:ℤ) := by exact_mod_cast Nat.gcd_dvd_right (arg l) (raw l)
      have pos : 0<jump l := Nat.gcd_pos_of_pos_left _ (by unfold arg; split <;> omega)
      have parity := (invariant l).2
      have jpar := (invariant (l+1)).2
      rw [step] at jpar
      let g : ℤ := 2*l+14+M-raw l
      have hdiv : (g%2=0 ∧ (jump l:ℤ) ∣ g) ∨ (g%2=1 ∧ (jump l:ℤ) ∣ g-8) := by
        by_cases ev : l%2=0
        · left
          rw [show arg l=l+7 by exact if_pos ev] at ja
          refine ⟨by dsimp [g]; omega,?_⟩
          have dv := dvd_sub (dvd_add (dvd_mul_of_dvd_right ja (2:ℤ)) jm) jr
          rw [show g= (2:ℤ)*((l+7:ℕ):ℤ)+(M:ℤ)-(raw l:ℤ) by dsimp [g]; ring]
          exact dv
        · right
          rw [show arg l=l+3 by exact if_neg ev] at ja
          refine ⟨by dsimp [g]; omega,?_⟩
          have dv := dvd_sub (dvd_add (dvd_mul_of_dvd_right ja (2:ℤ)) jm) jr
          rw [show g-8= (2:ℤ)*((l+3:ℕ):ℤ)+(M:ℤ)-(raw l:ℤ) by dsimp [g]; ring]
          exact dv
      have res := gap_step (g:=g) (z:=(jump l:ℤ)) (by dsimp [g]; omega)
        (by exact_mod_cast pos) (by omega) hdiv
      rw [step]
      dsimp [g] at res
      omega
  have h := bound j (by omega)
  
  rw [show j+2-1=j+1 by omega]
  change raw j +4 ≤ _
  omega
end Benstock

namespace Benstock
open OMA.S_oeis_a213536

theorem bounds_equivalent : (∃ B : ℕ, ∀ n : ℕ, 2 ≤ n → d n ≤ B) ↔
    ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → a (n-1) ≤ 2*n+10+C := by
  constructor
  · rintro ⟨B,bb⟩
    let M := 2*(B+2).factorial
    have M4 : 4 ≤ M := by
      have hd : 2 ∣ (B+2).factorial := Nat.dvd_factorial (by decide) (by omega)
      have hp := Nat.factorial_pos (B+2)
      dsimp [M]; omega
    refine ⟨M,fun n hn => ?_⟩
    have b := prefix_barrier M4 (by dsimp [M]; omega) hn (by
      intro i hi _
      obtain ⟨j,rfl⟩ : ∃ j,i=j+2 := ⟨i-2,by omega⟩
      have hp : 0 < d (j+2) := by
        rw [increment_as_jump]
        exact Nat.gcd_pos_of_pos_left _ (by unfold arg; split <;> omega)
      exact dvd_mul_of_dvd_right (Nat.dvd_factorial hp (by have := bb (j+2) hi; omega : d (j+2) ≤ B+2)) 2)
    omega
  · rintro ⟨C,cc⟩
    refine ⟨C+2,?_⟩
    intro n hn
    obtain ⟨j,rfl⟩ : ∃ j,n=j+2 := ⟨n-2,by omega⟩
    have high := cc (j+3) (by omega)
    have low := (invariant j).1
    change 2*j+14 ≤ a (j+1) at low
    unfold d
    rw [show j+2-1=j+1 by omega]
    rw [show j+3-1=j+2 by omega] at high
    omega

/-- Every affine tail of a bounded-difference orbit has exactly two units of
growth per index. This is an equality of integers for each prospective period. -/
theorem exact_slope {N T D : ℕ} (bound : ∃ B : ℕ, ∀ n : ℕ, 2 ≤ n → d n ≤ B)
    (aff : ∀ n : ℕ, N ≤ n → a (n+T)=a n+D) : D=2*T := by
  obtain ⟨C,cc⟩ := bounds_equivalent.mp bound
  let u := N+2
  have iter (r : ℕ) : a (u+r*T)=a u+r*D := by
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.succ_mul,Nat.succ_mul,←Nat.add_assoc,aff _ (by dsimp [u]; omega),ih]; omega
  have sandwich (r : ℕ) : 2*(u+r*T)+12 ≤ a u+r*D ∧ a u+r*D ≤ 2*(u+r*T)+12+C := by
    rw [←iter]
    have high := cc (u+r*T+1) (by dsimp [u]; omega)
    have low := (invariant (u+r*T-1)).1
    change 2*(u+r*T-1)+14 ≤ a (u+r*T-1+1) at low
    rw [show u+r*T-1+1=u+r*T by dsimp [u]; omega] at low
    simp only [Nat.add_sub_cancel] at high
    omega
  by_contra ne
  rcases lt_or_gt_of_ne ne with lo|hi
  · let r := a u+1
    have b := (sandwich r).1
    have loss := Nat.mul_le_mul_left r (show D+1≤2*T by omega)
    dsimp [r] at b loss
    nlinarith
  · let r := 2*u+13+C
    have b := (sandwich r).2
    have gain := Nat.mul_le_mul_left r (show 2*T+1≤D by omega)
    dsimp [r] at b gain
    nlinarith
end Benstock

namespace Benstock
open OMA.S_oeis_a213536
/-- Aperiodicity of the differences, equivalently infinitely many strict records,
can be replaced by unbounded excess over the line of slope two. -/
theorem records_iff_excess : {n | IsRecord n}.Infinite ↔
    ∀ C : ℕ, ∃ n : ℕ, 2 ≤ n ∧ 2*n+10+C < a (n-1) := by
  constructor
  · intro inf C
    by_contra! neg
    obtain ⟨B,bb⟩ := bounds_equivalent.mpr ⟨C,neg⟩
    exact records_iff_aperiodic.mp inf
      (bounded_period (B:=B) fun j => d_at j ▸ bb (j+2) (by omega))
  · intro h
    apply unbounded_records
    intro B
    by_contra! neg
    obtain ⟨C,cc⟩ := bounds_equivalent.mp ⟨B,fun n _ => neg n⟩
    obtain ⟨n,hn,big⟩ := h C
    exact big.not_ge (cc n hn)
end Benstock
