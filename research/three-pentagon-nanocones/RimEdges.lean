import RimOffsets
/-! STATUS: PARTIAL. Extent of the boundary segment occupied by a rim pentagon. -/
namespace NanoconeRimEdges
open OMA.S_oeis_a197988 NanoconeRotation NanoconeRimStarts Equiv
variable {M : MapData} {n : ℕ}

private theorem cyclic {k} (f : Perm (Fin k)) (d) : f.IsCycleOn (orbit f d) := by
  have mem u : u∈orbit f d ↔ f.SameCycle d u := by simp [orbit]
  refine ⟨⟨fun _ H => (mem _).2 ((mem _).1 H).apply_right,f.injective.injOn,?_⟩,
    fun _ A _ B => ((mem _).1 A).symm.trans ((mem _).1 B)⟩
  intro y hy
  exact ⟨f.symm y,(mem _).2 ((mem _).1 hy).symm_apply_right,f.apply_symm_apply y⟩

private theorem inner {F} (hf : F∈orbits (face M)) {d e}
    (same : (face M).SameCycle d e) : d∈F ↔ e∈F := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hf
  simp only [orbit,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun a=>a.trans same,fun a=>a.trans same.symm⟩

private theorem pair {F} (hp : IsPatch (boundary n) M) (hf : F∈orbits (face M)) (d)
    (deg : degree M (face M d)=2) : M.flip d∈F ↔ M.flip (face M d)∈F := by
  let y := face M d
  have mem : y∈orbit M.turn y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Perm.SameCycle.rfl⟩
  have H := (cyclic M.turn y).pow_card_apply mem
  change (M.turn^degree M y) y=y at H
  change degree M y=2 at deg
  rw [deg] at H
  have E := M.turn.injective (show M.turn (M.turn (M.turn (M.flip d)))=M.turn (M.flip d) from H)
  have step : face M (M.flip (face M d)) = M.flip d := by simp [face,Perm.mul_apply,(hp.1 _).1,E]
  apply inner hf
  rw [←step]
  exact Perm.SameCycle.rfl.apply_left

/-- If the next degree-three vertex is m edges past the unique start, the
pentagon meets exactly those m successive exterior edges. -/
theorem exact_run {F} (hp : IsPatch (boundary n) M) (hf : F∈pentagons M) {d} (start : starts M F d)
    (m : ℕ) (pos : 0 < m)
    (between : ∀ i, 0 < i → i < m → degree M ((face M^i) d)=2)
    (stop : degree M ((face M^m) d)=3) :
    ∀ i < (outside M).card, M.flip ((face M^i) d)∈F ↔ i < m := by
  let x (i : ℕ) := (face M^i) d
  have cyc : (face M).IsCycleOn (outside M) := cyclic _ _
  have out (i) : x i∈outside M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp start.1).2.pow_right⟩
  have succ_pos (i) : x (i+1)=face M (x i) := by simp [x,pow_succ',Perm.mul_apply]
  have hf' := (Finset.mem_erase.mp (Finset.mem_filter.mp hf).1).2
  have nonstart {i} (lo : 0 < i) (hi : i < (outside M).card) (hit : M.flip (x i)∈F) : degree M (x i)≠3 := by
    intro bad
    have eqn := at_most_one hp hf (show starts M F (x i) from ⟨out i,bad,hit⟩) start
    exact (Nat.not_dvd_of_pos_of_lt lo hi) ((cyc.pow_apply_eq start.1).1 eqn)
  intro i hi
  change M.flip (x i)∈F ↔ i < m
  induction i with
  | zero => simpa [pos,x] using start.2.2
  | succ i ih =>
    have IH := ih (by omega)
    by_cases before : i+1 < m
    · have deg := between (i+1) (by omega) before
      change degree M (x (i+1))=2 at deg; rw [succ_pos] at deg
      have J := (pair hp hf' (x i) deg).1 (IH.2 (by omega))
      rw [succ_pos]
      exact iff_of_true J before
    · refine iff_of_false (fun hit => ?_) before
      have bad := nonstart (by omega : 0 < i+1) hi hit
      by_cases eqn : i+1=m
      · exact bad (eqn.symm ▸ stop)
      · have deg := ((hp.2.2.2.2.2.2.2.2.1 _).resolve_left bad).1
        rw [succ_pos] at hit deg
        have := IH.1 ((pair hp hf' (x i) deg).2 hit)
        omega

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

private theorem word_at (hp : IsPatch (boundary n) M) (_hn : 0<n) {a : Fin M.size}
    (fwd : Bool) (word : boundaryWord M a = if fwd then boundary n else (boundary n).reverse)
    (j : ℕ) (small : j<2*(2*n+1)) :
    degree M ((face M^j) a)=3 ↔ ∃ u<n, (if j<2*n+1 then j else j-(2*n+1)) =
      if fwd then 2*u+2 else 2*u := by
  let B := if fwd then side n else (side n).reverse
  have sz : B.length=2*n+1 := by cases fwd <;> simp [B,length_side]
  have W : boundaryWord M a=B++(B++B) := by
    rw [word]; cases fwd <;> simp [B,boundary,List.append_assoc]
  have read : (boundaryWord M a)[j]? = some (degree M ((face M^j) a)) := by
    simp [boundaryWord,show j<(outside M).card by rw [outside_length hp]; omega]
  have hj : (if j<2*n+1 then j else j-(2*n+1)) < B.length := by rw [sz]; split <;> omega
  have one : (boundaryWord M a)[j]? =
      B[if j<2*n+1 then j else j-(2*n+1)]? := by
    rw [W]
    split_ifs with hj'
    · exact List.getElem?_append_left (sz.symm ▸ hj')
    · rw [List.getElem?_append_right (by omega),List.getElem?_append_left (by omega),sz]
  rw [←Option.some_inj,←read,one]
  generalize eqn : (if j<2*n+1 then j else j-(2*n+1)) = i at *
  cases fwd
  · simp only [Bool.false_eq_true,↓reduceIte] at *
    change (side n).reverse[i]? = some 3 ↔ _
    rw [List.getElem?_reverse (by simpa [B] using hj),side_at,length_side]
    constructor
    · rintro ⟨u,hu,eqn'⟩
      exact ⟨n-u-1,by omega,by omega⟩
    · rintro ⟨u,hu,eqn'⟩
      exact ⟨n-u-1,by omega,by omega⟩
  · exact side_at n i

/-- The selected pentagon occupies two consecutive outer edges at an
ordinary position and three at the corner position r=n−1. -/
theorem rim_edges_at_offset (hp : IsPatch (boundary n) M) (hn : 0<n)
    {a} (_aOut : a∈outside M) (fwd : Bool)
    (word : boundaryWord M a = if fwd then boundary n else (boundary n).reverse)
    {F} (hf : F∈pentagons M) (r : Fin n)
    (st : starts M F ((face M ^ (if fwd then 2*r.val+2 else 2*r.val)) a)) :
    let d := (face M ^ (if fwd then 2*r.val+2 else 2*r.val)) a
    ∀ i < (outside M).card, M.flip ((face M^i) d)∈F ↔ i < (if r.val+1=n then 3 else 2) := by
  let b := if fwd then 2*r.val+2 else 2*r.val
  let d := (face M^b) a
  have at' (i) : (face M^i) d=(face M^(b+i)) a := by
    dsimp [d]
    rw [Nat.add_comm b i,pow_add]
    rfl
  have rprop := r.isLt
  have noncorner (he : r.val+1≠n) : degree M ((face M^2) d)=3 := by
    rw [at']
    apply (word_at hp hn fwd word (b+2) (by dsimp [b]; split <;> omega)).2
    refine ⟨r.val+1,by omega,?_⟩
    cases fwd <;> simp [b] <;> split <;> omega
  have corner2 (he : r.val+1=n) : degree M ((face M^2) d)=2 := by
    apply ((hp.2.2.2.2.2.2.2.2.1 _).resolve_left ?_).1
    rw [at']
    intro H
    obtain ⟨u,hu,eqn⟩ := (word_at hp hn fwd word (b+2) (by dsimp [b]; split <;> omega)).1 H
    cases fwd <;> simp [b] at eqn <;> split at eqn <;> omega
  have corner3 (he : r.val+1=n) : degree M ((face M^3) d)=3 := by
    rw [at']
    apply (word_at hp hn fwd word (b+3) (by dsimp [b]; split <;> omega)).2
    refine ⟨0,hn,?_⟩
    cases fwd <;> simp [b] <;> split <;> omega
  change starts M F d at st
  have nextTwo : degree M ((face M^1) d)=2 := by simpa using next_is_two hp st.1 st.2.1
  change ∀ i < (outside M).card, M.flip ((face M^i) d)∈F ↔ i < _
  split_ifs with H
  · have second := corner2 H
    exact exact_run hp hf st 3 (by decide) (fun i lo hi => by interval_cases i <;> assumption) (corner3 H)
  · exact exact_run hp hf st 2 (by decide) (fun i lo hi => by interval_cases i; assumption) (noncorner H)


def contacts (M : MapData) (F : Finset (Fin M.size)) :=
  (outside M).filter (fun d => M.flip d∈F)

private theorem count_run {F d m} (start : d∈outside M) (bound : m≤(outside M).card)
    (run : ∀ i < (outside M).card, M.flip ((face M^i) d)∈F ↔ i < m) :
    (contacts M F).card = m := by
  classical
  have cyc : (face M).IsCycleOn (outside M) := cyclic _ _
  have bij : (Finset.range m).card=(contacts M F).card := by
    apply Finset.card_bij (fun i _ => (face M^i) d)
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp start).2.pow_right⟩,
        (run i (by omega)).2 hi'⟩
    · intro i hi j hj e
      exact ((cyc.pow_apply_eq_pow_apply start).1 e).eq_of_lt_of_lt
        ((Finset.mem_range.mp hi).trans_le bound) ((Finset.mem_range.mp hj).trans_le bound)
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hOuter,hFace⟩
      obtain ⟨i,hi,e⟩ := cyc.exists_pow_eq start hOuter
      exact ⟨i,Finset.mem_range.mpr ((run i hi).1 (e.symm ▸ hFace)),e⟩
  simpa using bij.symm

/-- The finite phase distinguishes exactly three outer edges of a corner
pentagon from the two of an ordinary rim pentagon. -/
theorem marked_contact_count {g : Perm (Fin 3)} (hn : 0<n) (rot : g*g≠1)
    (v : ConeCount.Symmetric.fixed n g) {a} (ha : a∈outside v.1.out.val) (fwd : Bool)
    (word : boundaryWord v.1.out.val a = if fwd then boundary n else (boundary n).reverse) :
    ∃ r : Fin n, ∃ F∈pentagons v.1.out.val,
      starts v.1.out.val F ((face v.1.out.val^(if fwd then 2*r.val+2 else 2*r.val)) a) ∧
      (contacts v.1.out.val F).card = if r.val+1=n then 3 else 2 := by
  obtain ⟨r,⟨F,hF,start⟩,_⟩ := NanoconeRimOffsets.marked_unique_offset hn rot v ha fwd word
  refine ⟨r,F,hF,start,count_run start.1 ?_ (rim_edges_at_offset v.1.out.property hn ha fwd word hF r start)⟩
  rw [outside_length v.1.out.property]; split <;> omega
end NanoconeRimEdges
#print axioms NanoconeRimEdges.rim_edges_at_offset
#print axioms NanoconeRimEdges.marked_contact_count
