import OMAStatements.S_oeis_a309393

/-!
# Unbounded multiplicities and infinitely many record positions for OEIS A309393

STATUS: NEW. For the registered transformation that sums a number and its successive
decimal digit sums until a single digit, the positive preimage counts are unbounded.
Consequently the source's set of positive strict record positions is infinite.
See unbounded.md for the carry construction and its comparison to one-step junction numbers.
-/

namespace IteratedFibers
open OMA.S_oeis_a309393

theorem ds_split (n : ℕ) : digitSum n = n%10 + digitSum (n/10) := by
  rcases n.eq_zero_or_pos with rfl | h
  · rfl
  · unfold digitSum
    rw [Nat.digits_eq_cons_digits_div (by decide) h.ne', List.sum_cons]

theorem ds_append {r : ℕ} (q : ℕ) (hr : r<10) : digitSum (10*q+r) = r + digitSum q := by
  rw [ds_split (10*q+r)]
  congr 1 <;> congr 1 <;> omega

def fueled : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n => if n<10 then n else n+fueled k (digitSum n)

theorem cutoff (k n : ℕ) (hk : (digitSum^[k]) n < 10) :
    transformed n = fueled k n := by
  let stop := sInf {j : ℕ | (digitSum^[j]) n < 10}
  have hmin : ∀ i < stop, ¬((digitSum^[i]) n < 10) := by
    intro i hi h
    exact (Nat.sInf_le (s:={j : ℕ | (digitSum^[j]) n < 10}) h).not_gt hi
  have hex : (digitSum^[stop]) n < 10 :=
    Nat.sInf_mem (s:={j : ℕ | (digitSum^[j]) n < 10}) ⟨k,hk⟩
  have hle : stop ≤ k := Nat.sInf_le (s:={j : ℕ | (digitSum^[j]) n < 10}) hk
  change (∑ i ∈ Finset.range (stop+1), (digitSum^[i]) n) = _
  generalize he : stop = s at hex hmin hle ⊢
  clear he
  induction s generalizing k n with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at hex
    cases k <;> simp [fueled,hex]
  | succ s ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hn : ¬n<10 := hmin 0 (Nat.succ_pos _)
      rw [fueled, if_neg hn, Finset.sum_range_succ' _ (s+1)]
      simp only [Function.iterate_zero, id_eq,Function.iterate_succ_apply]
      rw [add_comm]
      congr 1
      exact ih k (digitSum n) (by simpa [Function.iterate_succ_apply] using hk)
        (by simpa [Function.iterate_succ_apply] using hex)
        (fun i hi => hmin (i+1) (by omega)) (by omega)


end IteratedFibers
namespace IteratedFibers
open OMA.S_oeis_a309393

theorem ds_le (n : ℕ) : digitSum n ≤ n := by
  unfold digitSum
  simpa [Nat.ofDigits_digits] using Nat.sum_le_ofDigits (Nat.digits 10 n) (by decide : 1 ≤ 10)

private theorem ds_lt (n : ℕ) (hn : 10 ≤ n) : digitSum n < n := by
  rw [ds_split]
  have := ds_le (n/10)
  omega

theorem hits (n : ℕ) : ∃ k : ℕ, (digitSum^[k]) n < 10 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<10
    · exact ⟨0,small⟩
    obtain ⟨k,hk⟩ := ih (digitSum n) (ds_lt n (by omega))
    exact ⟨k+1,by simpa [Function.iterate_succ_apply] using hk⟩

theorem large (n : ℕ) (hn : 10≤n) : transformed n = n+transformed (digitSum n) := by
  obtain ⟨k,hk⟩ := hits (digitSum n)
  rw [cutoff (k+1) n (by simpa [Function.iterate_succ_apply] using hk),cutoff k _ hk,
      fueled,if_neg (by omega)]

theorem small (n : ℕ) (hn : n<10) : transformed n=n := cutoff 0 n hn

theorem block (H u q : ℕ) (hu : u<10^H) :
    digitSum (10^H*q+u)=digitSum q+digitSum u := by
  induction H generalizing u with
  | zero =>
    have h : u=0 := by simpa using hu
    subst u
    simp [digitSum]
  | succ H ih =>
    rw [pow_succ] at hu ⊢
    have e : 10^H*10*q+u=10*(10^H*q+u/10)+(u%10) := by
      have := Nat.div_add_mod u 10
      nlinarith
    rw [e, ds_append _ (Nat.mod_lt _ (by decide)), ih _ (by omega), ds_split u]
    omega

theorem complement (H v : ℕ) (hv : v<10^H) :
    digitSum (10^H-1-v)+digitSum v=9*H := by
  induction H generalizing v with
  | zero =>
    have e : v=0 := by simpa using hv
    subst v; decide
  | succ H ih =>
    rw [pow_succ] at hv ⊢
    have a := ih (v/10) (by omega)
    have pos : 0<10^H := by positivity
    rw [show 10^H*10-1-v = 10*(10^H-1-v/10)+(9-v%10) by omega,
        ds_append _ (by omega),ds_split v]
    omega
end IteratedFibers
namespace IteratedFibers
open OMA.S_oeis_a309393

private theorem ds_mod (n : ℕ) : n%9 = digitSum n%9 :=
  Nat.modEq_digits_sum 9 10 (by decide) n

private theorem linear_pow (h : ℕ) : 20*(h+2) ≤ 10^(h+2) := by
  induction h with
  | zero => decide
  | succ h ih => rw [show h+1+2=h+2+1 by omega,pow_succ]; omega

private theorem pos_pow (j : ℕ) : j < 10^j := by
  induction j with
  | zero => decide
  | succ j ih => rw [pow_succ]; omega

theorem witnesses (s r B : ℕ) (hs : 1 ≤ s) :
    ∃ H k e : ℕ, B<10^H ∧ 10+k<10^H ∧ 1≤k ∧
      9*H+s-1 = e+digitSum (k-1) ∧ transformed e=k+r := by
  have finite : ∀ z : Fin 9, ∃ c : Fin 100, 10≤c.val ∧
      10≤digitSum c.val ∧ digitSum (digitSum c.val)<10 ∧
      (2*c.val+digitSum c.val+digitSum (digitSum c.val))%9=z.val := by decide +kernel
  obtain ⟨c,hc,hd,hd2,hres⟩ := finite ⟨(s+r)%9, Nat.mod_lt _ (by decide)⟩
  let j := 200*(s+r+B+100)
  let e := 10^j*c.val
  have eb : j<e := (pos_pow j).trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have jl : 200*(s+r+B+100)<e := eb
  have de : digitSum e=digitSum c.val := by
    simpa [e,digitSum] using block j 0 c.val (by positivity)
  have eq : transformed e=e+digitSum c.val+digitSum (digitSum c.val) := by
    rw [large e (by omega),de,large _ hd,small _ hd2]; omega
  let k := transformed e-r
  have kl : k+r=transformed e := by dsimp [k]; omega
  have kp : 0<k := by omega
  have ec : e%9=c.val%9 := by rw [ds_mod e,de,←ds_mod c.val]
  have dmod := ds_mod (k-1)
  let h := (e+digitSum (k-1)+1-s)/9
  have hm : 9*h+s = e+digitSum (k-1)+1 := by
    dsimp [h]
    change (2*c.val+digitSum c.val+digitSum (digitSum c.val))%9=(s+r)%9 at hres
    omega
  have hc' := ds_le c.val
  have hc'' := ds_le (digitSum c.val)
  have csmall := c.isLt
  have hpow := linear_pow (h-2)
  rw [show h-2+2=h by omega] at hpow
  exact ⟨h,k,e,by omega,by omega,kp,by omega,kl.symm⟩
end IteratedFibers
namespace IteratedFibers
open OMA.S_oeis_a309393

private theorem many (n s : ℕ) : ∃ (U : Finset ℕ) (r : ℕ), U.card = n+1 ∧
    ∀ u ∈ U, 10 ≤ u ∧ u + transformed (s+digitSum u) = r := by
  classical
  induction n generalizing s with
  | zero =>
    exact ⟨{10},10+transformed (s+digitSum 10),by simp,by simp⟩
  | succ n ih =>
    obtain ⟨U,r,card,hU⟩ := ih (s+1)
    obtain ⟨h,k,e,hB,hK,kp,hs,he⟩ := witnesses (s+1) r (U.sup id) (by omega)
    let N := 10^h
    have hh : ∀ u∈U, u<N := by
      intro u hu
      exact lt_of_le_of_lt (Finset.le_sup (f:=id) hu) hB
    let V := U.image (fun u => N+u)
    have miss : N-k∉V := by
      intro hm
      obtain ⟨u,_,eq⟩ := Finset.mem_image.mp hm
      dsimp [N] at eq
      omega
    refine ⟨insert (N-k) V,N+r,?_,?_⟩
    · rw [Finset.card_insert_of_notMem miss, Finset.card_image_of_injective _ (by intro a b h; dsimp at h; omega),card]
    · intro v hv
      rcases Finset.mem_insert.mp hv with eq|hv
      · subst v
        have d := complement h (k-1) (by omega)
        change 10 ≤ 10^h-k ∧ 10^h-k+transformed (s+digitSum (10^h-k))=10^h+r
        rw [show 10^h-1-(k-1)=10^h-k by omega] at d
        rw [show s+digitSum (10^h-k)=e by omega,he]
        omega
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨_,ht⟩ := hU u hu
        have d := block h u 1 (hh u hu)
        have one : digitSum 1=1 := by decide
        simp only [Nat.mul_one,one] at d
        change 10≤10^h+u ∧ 10^h+u+transformed (s+digitSum (10^h+u))=10^h+r
        rw [d,show s+(1+digitSum u)=(s+1)+digitSum u by omega]
        omega

theorem unbounded_preimages (n : ℕ) : ∃ y : ℕ, n < preimages y := by
  classical
  obtain ⟨U,r,hc,hu⟩ := many n 0
  refine ⟨r,?_⟩
  have sub : U ⊆ (Finset.Icc 1 r).filter (fun x => transformed x=r) := by
    intro u h
    obtain ⟨hl,he⟩ := hu u h
    simp only [Nat.zero_add] at he
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by rw [large u hl,he]⟩
  have := Finset.card_le_card sub
  change n < ((Finset.Icc 1 r).filter (fun x => transformed x=r)).card
  omega
end IteratedFibers
namespace IteratedFibers
open OMA.S_oeis_a309393

theorem infinite_records : Set.Infinite {y : ℕ | IsRecord y} := by
  classical
  apply Set.infinite_of_forall_exists_gt
  intro t
  let bound := (Finset.range (t+1)).sup preimages
  have h := unbounded_preimages bound
  let y := Nat.find h
  have hit : bound < preimages y := Nat.find_spec h
  have gt : t<y := by
    by_contra! hy
    have z : preimages y≤bound := Finset.le_sup (f:=preimages) (Finset.mem_range.mpr (by omega))
    omega
  refine ⟨y,⟨by omega,?_⟩,gt⟩
  intro m _ hm
  have z : ¬ bound < preimages m := Nat.find_min h hm
  omega
end IteratedFibers
#print axioms IteratedFibers.unbounded_preimages
#print axioms IteratedFibers.infinite_records
