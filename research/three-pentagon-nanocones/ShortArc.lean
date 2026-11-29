import RimStarts
/-! Counts of the two physical vertex degrees along a short boundary arc. -/
namespace NanoconeShortArc
open OMA.S_oeis_a197988 NanoconeRotation NanoconeRimStarts Equiv Finset
variable {M : MapData}
private theorem cycle (M : MapData) : (face M).IsCycleOn (outside M) := by
  let f := face M
  have mem u : u∈outside M ↔ f.SameCycle M.root u := by simp [outside,orbit,f]
  refine ⟨⟨fun _ hu => (mem _).2 ((mem _).1 hu).apply_right,f.injective.injOn,?_⟩,
    fun _ ha _ hb => ((mem _).1 ha).symm.trans ((mem _).1 hb)⟩
  intro y hy
  exact ⟨f.symm y,(mem _).2 ((mem _).1 hy).symm_apply_right,f.apply_symm_apply y⟩

private theorem len_side (n:ℕ) : (side n).length=2*n+1 := by
  induction n with
  | zero => rfl
  | succ n h => simp [side,List.replicate_succ,Nat.mul_succ] at h ⊢;omega
private theorem len_word (n) : (boundary n).length=6*n+3 := by simp [boundary,len_side];omega
private theorem alternating (n j : ℕ) :
    ((List.replicate n [2,3]).flatten : List ℕ)[j]? = some 2 ↔ j<2*n ∧ j%2=0 := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    cases j with
    | zero => simp [List.replicate_succ]
    | succ j =>
      cases j with
      | zero => simp [List.replicate_succ]
      | succ j => simp [List.replicate_succ,ih]; omega

private theorem at_side (s j : ℕ) : (side s)[j]?=some 2 ↔ j<2*s+1 ∧ (j=0 ∨ j%2=1) := by
  cases j <;> simp [side,alternating]
  omega

private def two (n j : ℕ) : Prop :=
  (j<2*n+1 ∧ (j=0 ∨ j%2=1)) ∨
  (2*n+1≤j ∧ j<4*n+2 ∧ (j=2*n+1 ∨ j%2=0)) ∨
  (4*n+2≤j ∧ j<6*n+3 ∧ (j=4*n+2 ∨ j%2=1))
private theorem at_word (n j) : (boundary n)[j]?=some 2 ↔ two n j := by
  simp only [boundary,List.getElem?_append,List.length_append,len_side]
  split <;> (try split) <;> simp only [at_side,two] <;> omega
private def next (n j : ℕ) := if j+1=6*n+3 then 0 else j+1
private theorem breaks (n j : ℕ) (hn:0<n) (hj:j<6*n+3) (fwd : Bool) :
    let w:=if fwd then boundary n else (boundary n).reverse
    w[j]?=some 2 ∧ w[next n j]?=some 2 ↔
    if fwd then j=0 ∨ j=2*n+1 ∨ j=4*n+2
    else j=2*n-1 ∨ j=4*n ∨ j=6*n+1 := by
  have hnext:next n j<6*n+3 := by unfold next;split <;>omega
  cases fwd
  · dsimp
    rw [List.getElem?_reverse (len_word n ▸ hj),List.getElem?_reverse (len_word n ▸ hnext),len_word,at_word,at_word]
    unfold next two
    split <;> omega
  · dsimp;rw [at_word,at_word];unfold next two;split <;>omega

private theorem calibrated {n} (hn:0<n) (hp : IsPatch (boundary n) M) {a} (ha:a∈outside M)
    (fwd:Bool) (cal:boundaryWord M a=if fwd then boundary n else (boundary n).reverse)
    (j : ℕ) (hj:j<6*n+3) (h1:degree M ((face M^j) a)=2) (h2:degree M ((face M^(j+1)) a)=2) :
    if fwd then j=0 ∨ j=2*n+1 ∨ j=4*n+2 else j=2*n-1 ∨ j=4*n ∨ j=6*n+1 := by
  have len : (outside M).card=6*n+3 := by rw [outside_length hp];ring
  have read (i) (hi:i<6*n+3) : (boundaryWord M a)[i]?=some (degree M ((face M^i) a)) := by
    simp [boundaryWord,show i<(outside M).card by omega]
  have hnext : next n j<6*n+3 := by unfold next;split <;>omega
  have eqn : ((face M^(next n j)) a)= ((face M^(j+1)) a) := by
    unfold next;split
    · rename_i eqn; rw [eqn,←len,(cycle M).pow_card_apply ha];rfl
    · rfl
  apply (breaks n j hn hj fwd).1
  rw [←cal,read j hj,read _ hnext,eqn,h1,h2]
  exact ⟨rfl,rfl⟩

private theorem one_break {n k} (hn:0<n) (hp : IsPatch (boundary n) M) {a} (ha:a∈outside M)
    (small:k<2*n+1) :
    Set.Subsingleton { i : ℕ | i<k ∧ degree M ((face M^i) a)=2 ∧ degree M ((face M^(i+1)) a)=2} := by
  obtain ⟨b,hb,cal⟩ := hp.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨t,ht,mv⟩ := (cycle M).exists_pow_eq hb ha
  have len : (outside M).card=6*n+3 := by rw [outside_length hp];ring
  rw [len] at ht
  let fwd : Bool := decide (boundaryWord M b=boundary n)
  have W : boundaryWord M b=if fwd then boundary n else (boundary n).reverse := by
    by_cases h : boundaryWord M b=boundary n
    · simp [fwd,h]
    · simpa [fwd,h] using cal.resolve_left h
  have cyc : (face M^(6*n+3)) b=b := len ▸ (cycle M).pow_card_apply hb
  have period (u) : (face M^(6*n+3+u)) b=(face M^u) b := by rw [Nat.add_comm,pow_add,Perm.mul_apply,cyc]
  have walk (i) : (face M^(t+i)) b=(face M^i) a := by rw [Nat.add_comm,pow_add,Perm.mul_apply,mv]
  have pos (i : ℕ) (hi:i<k) (D : degree M ((face M^i) a)=2) (E : degree M ((face M^(i+1)) a)=2) :
      if fwd then (t+i=0 ∨ t+i=2*n+1 ∨ t+i=4*n+2 ∨ t+i=6*n+3)
      else (t+i=2*n-1 ∨ t+i=4*n ∨ t+i=6*n+1 ∨ t+i=8*n+2) := by
    rw [←walk] at D E
    by_cases early : t+i<6*n+3
    · have C := calibrated hn hp hb fwd W (t+i) early D (by simpa [Nat.add_assoc] using E)
      split_ifs at C ⊢ <;> omega
    · let u := t+i-(6*n+3)
      have hE : 6*n+3+u=t+i := by dsimp [u];omega
      have ju : u<2*n+1 := by dsimp [u];omega
      have Hd : degree M ((face M^u) b)=2 := by rw [←period,hE];exact D
      have He : degree M ((face M^(u+1)) b)=2 := by
        rw [←period,←Nat.add_assoc,hE];simpa [Nat.add_assoc] using E
      have C := calibrated hn hp hb fwd W u (by omega) Hd He
      split_ifs at C ⊢ <;> omega
  rintro i ⟨hi,di,ei⟩ j ⟨hj,dj,ej⟩
  have I := pos i hi di ei;have J := pos j hj dj ej
  split_ifs at I J <;> omega

/-- In a short open arc between cubic vertices the excess of degree-two
vertices is either one or two, for either calibrated direction. -/
theorem short_arc {n k : ℕ} (hn : 0<n) (hp : IsPatch (boundary n) M) {a}
    (ha : a∈outside M) (hk : 0<k) (short : k<2*n+1)
    (cub0 : degree M a=3) (cubk : degree M ((face M^k) a)=3) :
    let P:=((Finset.Ioo 0 k).filter (fun i=>degree M ((face M^i) a)=2)).card
    let Q:=((Finset.Ioo 0 k).filter (fun i=>degree M ((face M^i) a)=3)).card
    Q+1≤P ∧ P≤Q+2 := by
  classical
  let z (i : ℕ) := degree M ((face M^i) a)
  let P := (Ioo 0 k).filter (fun i=> z i=2)
  let Q := (Ioo 0 k).filter (fun i=> z i=3)
  let B := P.filter (fun i=> z (i+1)=2)
  change Q.card+1≤P.card ∧ P.card≤Q.card+2
  have d0 : z 0=3 := by simpa [z] using cub0
  have dk : z k=3 := cubk
  have val (i) : z i=3 ∨ z i=2 := (hp.2.2.2.2.2.2.2.2.1 _).imp_right And.left
  have next2 (i) (h:z i=3) : z (i+1)=2 := by
    have o : ((face M^i) a)∈outside M := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.pow_right⟩
    simpa [z,pow_succ',Perm.mul_apply] using next_is_two hp o h
  have d1 : z 1=2 := next2 0 d0
  have k1 : 1<k := by
    by_contra! H
    have eqn : k=1 := by omega
    rw [eqn] at dk
    omega
  have oneP : 1∈P := mem_filter.mpr ⟨mem_Ioo.mpr ⟨by decide,k1⟩,d1⟩
  have lower : Q.card ≤ (P.erase 1).card := by
    apply card_le_card_of_injOn (fun i:ℕ=>i+1)
    · intro i hi
      change i+1∈P.erase 1
      obtain ⟨⟨lo,top⟩,dv⟩ := (mem_filter.mp hi).imp_left mem_Ioo.mp
      have nex := next2 i dv
      have ne : i+1≠k := by rintro rfl;omega
      exact mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,nex⟩⟩
    · intro i _ j _ h; exact Nat.add_right_cancel h
  have badcard : B.card≤1 := by
    apply card_le_one.mpr; intro i hi j hj
    apply one_break hn hp ha short
    · obtain ⟨p,e⟩ := mem_filter.mp hi;obtain ⟨r,v⟩ := mem_filter.mp p
      exact ⟨(mem_Ioo.mp r).2,v,e⟩
    · obtain ⟨p,e⟩ := mem_filter.mp hj;obtain ⟨r,v⟩ := mem_filter.mp p
      exact ⟨(mem_Ioo.mp r).2,v,e⟩
  have upper : (P \ B).card ≤ (insert k Q).card := by
    apply card_le_card_of_injOn (fun i:ℕ=>i+1)
    · intro i hi
      change i+1 ∈ insert k Q
      obtain ⟨p,bad⟩ := mem_sdiff.mp hi
      have r := mem_Ioo.mp (mem_filter.mp p).1
      have ne : z (i+1) ≠ 2 := fun e=> bad (mem_filter.mpr ⟨p,e⟩)
      have three := (val (i+1)).resolve_right ne
      apply mem_insert.mpr
      by_cases e:i+1=k
      · exact Or.inl e
      · exact Or.inr (mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,three⟩)
    · intro i _ j _ h; exact Nat.add_right_cancel h
  have sub : B⊆P := filter_subset _ _
  have sum := card_sdiff_add_card_eq_card sub
  have small := card_insert_le k Q
  have rem := card_erase_add_one oneP
  exact ⟨by omega,by omega⟩
#print axioms short_arc
end NanoconeShortArc
