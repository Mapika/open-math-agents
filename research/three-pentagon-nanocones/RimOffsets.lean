import RimStarts
/-! STATUS: PARTIAL. The position of a rotating triple of pentagons within
a single side of the physical boundary, for either reading of the template. -/
namespace NanoconeRimOffsets
open OMA.S_oeis_a197988 NanoconeRotation NanoconeRimPhases NanoconeRimStarts Equiv
variable {M : MapData} {n : ℕ} {h : Perm (Fin M.size)}

private theorem cy (M : MapData) : (face M).IsCycleOn (outside M) := by
  let f := face M
  have mem u : u∈outside M ↔ f.SameCycle M.root u := by simp [outside,orbit,f]
  refine ⟨⟨fun _ hu => (mem _).2 ((mem _).1 hu).apply_right,f.injective.injOn,?_⟩,
    fun _ ha _ hb => ((mem _).1 ha).symm.trans ((mem _).1 hb)⟩
  intro y hy
  exact ⟨f.symm y,(mem _).2 ((mem _).1 hy).symm_apply_right,f.apply_symm_apply y⟩

private def atPos (M : MapData) (a : Fin M.size) (i : ℕ) := (face M^i) a

private theorem on (ha : a∈outside M) (i : ℕ) : atPos M a i∈outside M :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.pow_right⟩

private theorem first_side_injective (hn : 0<n) (hp : IsPatch (boundary n) M)
    (cf : Commute h M.flip) (ct : Commute h M.turn) (ord : h^3=1) (ne : h≠1)
    {a} (ha : a∈outside M) : Function.Injective
      (fun i : Fin (2*n+1) => project h (atPos M a i.val)) := by
  let L := 2*n+1
  obtain ⟨t,_,shift⟩ := shift_on_entire_rim hn hp cf ct ord ne
  have move (j) : h (atPos M a j) = atPos M a (L*t+j) := by
    rw [shift _ (on ha _)]
    exact (DFunLike.congr_fun (pow_add (face M) (L*t) j) a).symm
  intro i j eqn
  have reduce {k} (eqn : atPos M a j.val = atPos M a k) : j.val ≡ k [MOD L] := by
    have cyc := ((cy M).pow_apply_eq_pow_apply ha).1 eqn
    rw [outside_length hp] at cyc
    exact Nat.ModEq.of_dvd (dvd_mul_left _ _) cyc
  apply Fin.ext
  apply (Nat.ModEq.eq_of_lt_of_lt · i.isLt j.isLt)
  rcases (dart_fiber ord _ _).1 eqn with e|e|e
  · exact (reduce e).symm
  · rw [move] at e
    exact (Nat.modEq_modulus_mul_add_iff.mp (reduce e)).symm
  · rw [move,move,←Nat.add_assoc,←Nat.mul_add] at e
    exact (Nat.modEq_modulus_mul_add_iff.mp (reduce e)).symm

open Classical in
private theorem first_side_onto (hn : 0<n) (hp : IsPatch (boundary n) M)
    (cf : Commute h M.flip) (ct : Commute h M.turn) (ord : h^3=1) (ne : h≠1)
    {a} (ha : a∈outside M) :
    (Finset.univ.image fun i : Fin (2*n+1) => project h (atPos M a i.val)) =
      (outside M).image (project h) := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_image_of_mem _ (on ha _)
  · rw [Finset.card_image_of_injective _ (first_side_injective hn hp cf ct ord ne ha),
      exterior_quotient_size hn hp cf ct ord ne]
    simp

def good (M : MapData) (d : Fin M.size) : Prop := ∃ F∈pentagons M, starts M F d

private theorem same_good (cf : Commute h M.flip) (ct : Commute h M.turn)
    (co : (outside M).image h = outside M) (ord : h^3=1) {d e} (H : good M d)
    (eqn : project h d=project h e) : good M e := by
  have step {x} (P : good M x) : good M (h x) := by
    obtain ⟨F,hF,hx⟩ := P
    have G : (orbit M.turn x).image h = orbit M.turn (h x) := by
      ext y
      simp only [orbit,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨_,⟨i,rfl⟩,rfl⟩
        exact ⟨i,(DFunLike.congr_fun (ct.zpow_right i).eq _).symm⟩
      · rintro ⟨i,rfl⟩
        exact ⟨_,⟨i,rfl⟩,DFunLike.congr_fun (ct.zpow_right i).eq x⟩
    refine ⟨F.image h,pentagon_image cf ct co hF,co ▸ Finset.mem_image_of_mem h hx.1,?_,?_⟩
    · unfold degree; rw [←G,Finset.card_image_of_injective _ h.injective]; exact hx.2.1
    · exact (DFunLike.congr_fun cf.eq x) ▸ Finset.mem_image_of_mem h hx.2.2
  rcases (dart_fiber ord d e).1 eqn with rfl|rfl|rfl
  · exact H
  · exact step H
  · exact step (step H)

/-- Exactly one physical pentagon start in the first side-length interval,
even before choosing the direction or the phase of a rim marking. -/
theorem unique_on_first_side (hn : 0<n) (hp : IsPatch (boundary n) M)
    (cf : Commute h M.flip) (ct : Commute h M.turn) (ord : h^3=1) (ne : h≠1)
    {a} (ha : a∈outside M) : ∃! i : Fin (2*n+1), good M (atPos M a i.val) := by
  classical
  have co := preserves_outside hn hp cf ct
  obtain ⟨q,⟨F,hF,d,st,eqn⟩,only⟩ := (quotient_phase hn hp cf ct ord ne).2
  have H : q∈(outside M).image (project h) := eqn ▸ Finset.mem_image_of_mem _ st.1
  rw [←first_side_onto hn hp cf ct ord ne ha] at H
  obtain ⟨i,_,ei⟩ := Finset.mem_image.mp H
  refine ⟨i,same_good cf ct co ord ⟨F,hF,st⟩ (eqn.trans ei.symm),?_⟩
  rintro j ⟨G,hG,hj⟩
  exact first_side_injective hn hp cf ct ord ne ha ((only _ ⟨G,hG,_,hj,rfl⟩).trans ei.symm)


private theorem pairs_at (n i : ℕ) :
    ((List.replicate n ([2,3] : List ℕ)).flatten)[i]? = some 3 ↔
      ∃ r<n, i=2*r+1 := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    obtain _|_|i := i
    · simp [List.replicate_succ]
    · simp [List.replicate_succ]
    · simp only [List.replicate_succ,List.flatten_cons,List.cons_append,List.nil_append,
          List.getElem?_cons_succ,ih]
      constructor
      · rintro ⟨r,hr,h⟩
        exact ⟨r+1,by omega,by omega⟩
      · rintro ⟨r,hr,h⟩
        exact ⟨r-1,by omega,by omega⟩

private theorem side_at (n i : ℕ) : (side n)[i]?=some 3 ↔ ∃ r<n, i=2*r+2 := by
  cases i with
  | zero => simp [side]
  | succ i =>
    simp only [side,List.getElem?_cons_succ,pairs_at]
    exact exists_congr fun r => and_congr_right fun _ => by omega

private theorem length_side (n) : (side n).length=2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [side,List.replicate_succ,Nat.mul_succ] at ih ⊢
    omega

def phaseIndex (forward : Bool) {n} (r : Fin n) : Fin (2*n+1) :=
  ⟨if forward then 2*r.val+2 else 2*r.val, by split <;> omega⟩

private theorem phaseIndex_inj {n} (f : Bool) : Function.Injective (@phaseIndex f n) := by
  intro r s eqn
  have H := congrArg Fin.val eqn
  apply Fin.ext
  cases f <;> simp [phaseIndex] at H <;> omega

private theorem phase_offsets {M : MapData} {n} {a : Fin M.size} (f : Bool)
    (w : boundaryWord M a = if f then boundary n else (boundary n).reverse) (i : Fin (2*n+1)) :
    degree M (atPos M a i.val)=3 ↔ ∃ r : Fin n, phaseIndex f r=i := by
  have li : i.val < (side n).length := by rw [length_side]; exact i.isLt
  have lh : (outside M).card = 3*(2*n+1) := by
    have H := congrArg List.length w
    cases f <;> simp [boundaryWord,boundary,length_side] at H <;> omega
  have read : (boundaryWord M a)[i.val]? = some (degree M (atPos M a i.val)) := by
    simp [boundaryWord,atPos,show i.val<(outside M).card by rw [lh]; omega]
  cases f
  · simp only [Bool.false_eq_true,↓reduceIte] at w
    rw [w] at read
    have L : (side n).reverse.length=(side n).length := List.length_reverse
    have lr : i.val < (side n).reverse.length := by rw [L]; exact li
    rw [boundary,List.reverse_append,List.reverse_append,List.getElem?_append_left lr,
      List.getElem?_reverse (by omega)] at read
    rw [←Option.some_inj,←read,side_at]
    constructor
    · rintro ⟨r,hr,eqn⟩
      rw [length_side] at eqn
      exact ⟨⟨n-r-1,by omega⟩,Fin.ext (by simp [phaseIndex]; omega)⟩
    · rintro ⟨r,eqn⟩
      have H := congrArg Fin.val eqn
      simp [phaseIndex] at H
      exact ⟨n-r.val-1,by omega,by rw [length_side]; omega⟩
  · simp only [↓reduceIte] at w
    rw [w,boundary,List.append_assoc,List.getElem?_append_left li] at read
    rw [←Option.some_inj,←read,side_at]
    constructor
    · rintro ⟨r,hr,eqn⟩
      exact ⟨⟨r,hr⟩,Fin.ext (by simp [phaseIndex]; omega)⟩
    · rintro ⟨r,eqn⟩
      exact ⟨r.val,r.isLt,(congrArg Fin.val eqn).symm⟩

/-- On a calibrated first side, the pentagon run has exactly one of n explicit
offsets. With the forward word use darts 2,4,…,2n; with the backward word
use darts 0,2,…,2n−2. -/
theorem unique_offset (hn : 0<n) (hp : IsPatch (boundary n) M)
    (cf : Commute h M.flip) (ct : Commute h M.turn) (ord : h^3=1) (ne : h≠1)
    {a} (ha : a∈outside M) (f : Bool)
    (w : boundaryWord M a = if f then boundary n else (boundary n).reverse) :
    ∃! r : Fin n, good M ((face M ^ (if f then 2*r.val+2 else 2*r.val)) a) := by
  obtain ⟨i,hi,one⟩ := unique_on_first_side hn hp cf ct ord ne ha
  obtain ⟨F,HF,d⟩ := (show good M (atPos M a i.val) from hi)
  obtain ⟨r,er⟩ := (phase_offsets f w i).1 d.2.1
  refine ⟨r,?_,?_⟩
  · change good M (atPos M a (phaseIndex f r).val)
    rw [er]; exact hi
  · intro r' hr'
    exact phaseIndex_inj f ((one (phaseIndex f r') hr').trans er.symm)

theorem marked_unique_offset {g : Perm (Fin 3)} (hn : 0<n) (rot : g*g≠1)
    (v : ConeCount.Symmetric.fixed n g) {a} (ha : a∈outside v.1.out.val) (f : Bool)
    (w : boundaryWord v.1.out.val a = if f then boundary n else (boundary n).reverse) :
    ∃! r : Fin n, good v.1.out.val ((face v.1.out.val ^ (if f then 2*r.val+2 else 2*r.val)) a) := by
  obtain ⟨k,cf,ct,ord,ne⟩ := NanoconeMarkedRotation.fixed_class_lift hn rot v
  exact unique_offset hn v.1.out.property cf ct ord ne ha f w

end NanoconeRimOffsets
#print axioms NanoconeRimOffsets.marked_unique_offset
