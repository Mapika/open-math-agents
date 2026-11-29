import OMAStatements.S_oeis_a073942

/-! STATUS: PARTIAL. The original sequence A073942 satisfies a complementary
upper bound for the lower limit of a(j)/j. The exponent δ is the unique
nonnegative solution of 2^(-δ)+3^(-δ)=1. Infinitely many ranks have
a(j)<4.103j. The gap count is taken in the distinct Klarner–Rado orbit.
The proof uses the elementary weighted word bound from the affine orbit
literature and the gap injection m ↦ (6m+3,6m+4). -/

namespace KlarnerOrbit
open OMA.S_oeis_a073942

inductive Reach : ℕ → Prop
  | one : Reach 1
  | left {n} : Reach n → Reach (2*n+1)
  | right {n} : Reach n → Reach (3*n+1)

def term (i : ℕ) := (pending i).min.getD 0

theorem nonempty (n : ℕ) : (pending n).Nonempty := by
  cases n <;> simp [pending]

theorem term_eq (n : ℕ) : term n = (pending n).min' (nonempty n) := by
  unfold term
  rw [← Finset.coe_min' (nonempty n)]
  rfl

theorem term_mem (n : ℕ) : term n ∈ pending n := term_eq n ▸ Finset.min'_mem _ _

theorem term_le {n z : ℕ} (hz : z ∈ pending n) : term n ≤ z := by
  rw [term_eq]; exact Finset.min'_le _ _ hz

theorem pending_succ (n : ℕ) : pending (n+1) =
    insert (2*term n+1) (insert (3*term n+1) ((pending n).erase (term n))) := rfl

theorem term_lt (n : ℕ) : term n < term (n+1) := by
  have h := term_mem (n+1)
  rw [pending_succ] at h
  simp only [Finset.mem_insert,Finset.mem_erase] at h
  rcases h with h|h|⟨h,hz⟩ <;> first | omega | exact lt_of_le_of_ne (term_le hz) (Ne.symm h)

theorem increasing : StrictMono term := strictMono_nat_of_lt_succ term_lt

theorem inside {n z : ℕ} (h : z ∈ pending n) : Reach z := by
  induction n generalizing z with
  | zero =>
    have : z = 1 := by simpa [pending] using h
    exact this ▸ Reach.one
  | succ n ih =>
    rw [pending_succ] at h
    simp only [Finset.mem_insert,Finset.mem_erase] at h
    rcases h with rfl|rfl|⟨_,hz⟩
    · exact .left (ih (term_mem n))
    · exact .right (ih (term_mem n))
    · exact ih hz

theorem eventually_emitted {n z : ℕ} (hz : z ∈ pending n) :
    ∃ j, n ≤ j ∧ term j = z := by
  by_contra! never
  have stay (d : ℕ) : z ∈ pending (n+d) := by
    induction d with
    | zero => simpa using hz
    | succ d ih =>
      rw [← Nat.add_assoc, pending_succ]
      exact Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <| Finset.mem_erase.mpr
        ⟨(never (n+d) (by omega)).symm, ih⟩
  have le := term_le (stay (z+1))
  have ge : n+(z+1) ≤ term (n+(z+1)) := increasing.id_le _
  omega

theorem occurs {z : ℕ} : Reach z ↔ ∃ i, term i = z := by
  constructor
  · intro hz
    induction hz with
    | one => exact ⟨0,rfl⟩
    | @left n _ ih =>
      obtain ⟨i,rfl⟩ := ih
      obtain ⟨j,_,e⟩ := eventually_emitted (n:=i+1)
        (z:=2*term i+1) (by rw [pending_succ]; simp)
      exact ⟨j,e⟩
    | @right n _ ih =>
      obtain ⟨i,rfl⟩ := ih
      obtain ⟨j,_,e⟩ := eventually_emitted (n:=i+1)
        (z:=3*term i+1) (by rw [pending_succ]; simp)
      exact ⟨j,e⟩
  · rintro ⟨i,rfl⟩
    exact inside (term_mem i)

theorem source_term (i : ℕ) : klarnerRado (i+1) = term i := by
  simp [klarnerRado,term]

theorem infinite : (Set.ofPred Reach).Infinite := by
  have he : Set.ofPred Reach = Set.range term := Set.ext (fun _ => occurs)
  rw [he]; exact Set.infinite_range_of_injective increasing.injective

open scoped Classical

noncomputable def K (X : ℕ) := Nat.count Reach (X+1)
noncomputable def U (X : ℕ) := Nat.count (fun z => Reach z ∧ Reach (z-1)) (X+1)

theorem term_nth (i : ℕ) : term i = Nat.nth Reach i := by
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn term
  · intro z hz
    obtain ⟨k,rfl⟩ := occurs.mp hz
    exact ⟨k,fun hf => (infinite hf).elim,rfl⟩
  · exact fun k _ => occurs.mpr ⟨k,rfl⟩
  · exact increasing.strictMonoOn _
  · exact fun hf => (infinite hf).elim

theorem rank_term (i : ℕ) : K (term i) = i+1 := by
  rw [K,term_nth]; exact Nat.count_nth_succ_of_infinite infinite i

theorem nth_rank {z : ℕ} (hz : Reach z) : term (Nat.count Reach z) = z := by
  rw [term_nth,Nat.nth_count hz]

theorem next_index {i z : ℕ} (hz' : Reach (z+1)) (eq : term i=z) :
    term (i+1)=z+1 := by
  obtain ⟨j,hj⟩ := occurs.mp hz'
  have lt : i<j := increasing.lt_iff_lt.mp (by omega)
  have le := increasing.monotone (show i+1≤j by omega)
  have lo := term_lt i
  omega

end KlarnerOrbit

namespace KlarnerOrbit
open OMA.S_oeis_a073942 Filter
open scoped Classical Topology

theorem pos {n : ℕ} (hn : Reach n) : 0<n := by cases hn <;> omega

theorem K_mono : Monotone K := fun _ _ h => Nat.count_monotone Reach (by omega)

theorem gap_at {z : ℕ} (hn : Reach (z+1)) : unitGap (K z+1) ↔ Reach z := by
  have hi : term (K z) = z+1 := nth_rank hn
  generalize hh : K z = i at *
  cases i with
  | zero =>
    have hfirst : term 0 = 1 := rfl
    have hz : z=0 := by omega
    subst z
    constructor
    · rintro ⟨h,_⟩; omega
    · intro h; have := pos h; omega
  | succ i =>
    rw [unitGap, source_term, Nat.add_sub_cancel, source_term]
    constructor
    · rintro ⟨_,h⟩
      exact occurs.mpr ⟨i,by omega⟩
    · intro h
      obtain ⟨j,hj⟩ := occurs.mp h
      have := next_index hn hj
      have eq : j+1=i+1 := increasing.injective (by omega)
      have eji : j=i := by omega
      subst j
      exact ⟨by omega,by omega⟩

theorem count_gaps (X : ℕ) : Nat.count unitGap (K X+1)=U X := by
  induction X with
  | zero =>
    have no : ¬Reach 0 := fun h => (pos h).false
    simp [K,U,Nat.count_succ,no,unitGap]
  | succ X ih =>
    have step : K (X+1) = K X + (if Reach (X+1) then 1 else 0) := Nat.count_succ _ _
    have su : U (X+1) = U X + (if Reach (X+1) ∧ Reach X then 1 else 0) := by
      unfold U
      rw [Nat.count_succ]; simp
    rw [step,su]
    by_cases h : Reach (X+1)
    · rw [if_pos h, Nat.count_succ (p:=unitGap) (K X+1), gap_at h,ih]
      simp [h]
    · simp [h,ih]

theorem infinite_gaps : (Set.ofPred unitGap).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  let z := term b
  have hz : Reach z := inside (term_mem b)
  have h1 : Reach (6*z+3) := by convert Reach.left (Reach.right hz) using 1; omega
  have h2 : Reach (6*z+3+1) := by convert Reach.right (Reach.left hz) using 1; omega
  have hzb : b+1=K z := (rank_term b).symm
  have hle := K_mono (show z≤6*z+3 by omega)
  exact ⟨K (6*z+3)+1,(gap_at h2).mpr h1,by omega⟩

theorem rank_before_next_gap (X : ℕ) : K X+1 ≤ a (U X+1) := by
  change K X+1 ≤ Nat.nth unitGap (U X+1-1)
  rw [Nat.add_sub_cancel,←count_gaps]
  exact Nat.le_nth_count infinite_gaps _

theorem counting_of_limit {c d : ℝ} (h : Tendsto (fun n : ℕ => (a n : ℝ)/n)
    atTop (𝓝 c)) (hd : c<d) (dpos : 0≤d) :
    ∃ C : ℝ, ∀ X : ℕ, (K X : ℝ) ≤ d*(U X : ℝ)+C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually_lt_const hd)
  refine ⟨(a (N+1) : ℝ)+d, fun X => ?_⟩
  have hh : (K X:ℝ) ≤ a (U X+1) := by exact_mod_cast (Nat.le_succ _).trans (rank_before_next_gap X)
  by_cases hbig : N≤U X+1
  · have hpos : (0:ℝ)<(U X+1:ℕ) := by positivity
    have est := (div_lt_iff₀ hpos).mp (hN _ hbig)
    push_cast at est
    have : (0:ℝ)≤a (N+1) := by positivity
    linarith
  · have small : a (U X+1) ≤ a (N+1) := by
      apply Nat.nth_monotone infinite_gaps
      omega
    have small' : (a (U X+1):ℝ) ≤ a (N+1) := by exact_mod_cast small
    have := mul_nonneg dpos (Nat.cast_nonneg (α:=ℝ) (U X))
    linarith

end KlarnerOrbit

namespace KlarnerOrbit
open Finset Filter
open scoped Topology

theorem counting_of_eventual {d : ℝ} (dpos : 0≤d)
    (h : ∀ᶠ n : ℕ in atTop, (OMA.S_oeis_a073942.a n : ℝ) ≤ d * n) :
    ∃ C : ℝ, ∀ X : ℕ, (K X : ℝ) ≤ d*(U X : ℝ)+C := by
  open OMA.S_oeis_a073942 in
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  open OMA.S_oeis_a073942 in
  refine ⟨(a (N+1) : ℝ)+d, fun X => ?_⟩
  open OMA.S_oeis_a073942 in
  have hh : (K X:ℝ) ≤ a (U X+1) := by exact_mod_cast (Nat.le_succ _).trans (rank_before_next_gap X)
  by_cases hbig : N≤U X+1
  · have est := hN _ hbig
    push_cast at est
    have : (0:ℝ)≤OMA.S_oeis_a073942.a (N+1) := by positivity
    linarith
  · have small : OMA.S_oeis_a073942.a (U X+1) ≤ OMA.S_oeis_a073942.a (N+1) := by
      apply Nat.nth_monotone infinite_gaps
      omega
    have small' : (OMA.S_oeis_a073942.a (U X+1):ℝ) ≤ OMA.S_oeis_a073942.a (N+1) := by exact_mod_cast small
    have := mul_nonneg dpos (Nat.cast_nonneg (α:=ℝ) (U X))
    linarith

/-- A finite dilation inequality with a strictly contracting weighted sum implies a
power bound. Distinct labels may use the same denominator. -/
theorem power_bound_of_contraction {ι : Type*} (I : Finset ι) (D : ι → ℕ)
    (F : ℕ → ℝ) (F0 : F 0 ≤ 0) (s d C₀ : ℝ) (hs : 0 ≤ s) (hd : 0≤d)
    (hD : ∀ i∈I, 1<D i)
    (contract : d * (∑ i∈I, ((D i : ℝ)^s)⁻¹) < 1)
    (step : ∀ X : ℕ, F X ≤ C₀+d*(∑ i∈I, F (X/D i))) :
    ∃ C : ℝ, ∀ X : ℕ, F X ≤ C*(X:ℝ)^s := by
  let w := d * (∑ i∈I, ((D i : ℝ)^s)⁻¹)
  have gap : 0<1-w := sub_pos.mpr contract
  let C := max C₀ 0 / (1-w)
  have cpos : 0≤C := div_nonneg (le_max_right _ _) gap.le
  have slack : C₀≤C*(1-w) := by
    dsimp [C]; rw [div_mul_cancel₀ _ gap.ne']; exact le_max_left _ _
  refine ⟨C,?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | h X ih =>
    by_cases hx : X=0
    · subst X; exact F0.trans (mul_nonneg cpos (Real.rpow_nonneg (by positivity) _))
    have x1 : 1≤(X:ℝ)^s := Real.one_le_rpow (by exact_mod_cast (show 1≤X by omega)) hs
    have each (i) (hi : i∈I) : F (X/D i) ≤ C*(X:ℝ)^s * ((D i:ℝ)^s)⁻¹ := by
      have pos : 0<D i := by have := hD i hi; omega
      have nd : ((X / D i : ℕ):ℝ) ≤ (X:ℝ)/(D i:ℝ) := by
        apply (le_div_iff₀ (by exact_mod_cast pos : (0:ℝ)<D i)).mpr
        exact_mod_cast Nat.div_mul_le_self X (D i)
      calc F (X/D i) ≤ C * (↑(X/D i) : ℝ)^s :=
            ih _ (Nat.div_lt_self (by omega) (hD i hi))
        _ ≤ C*((X:ℝ)/(D i:ℝ))^s := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) nd hs) cpos
        _ = _ := by rw [Real.div_rpow (by positivity) (by positivity)]; ring
    have isum := sum_le_sum each
    rw [← Finset.mul_sum] at isum
    calc F X ≤ C₀+d*(∑ i∈I, F (X/D i)) := step X
      _ ≤ C₀+d*((C*(X:ℝ)^s)*(∑ i∈I, ((D i : ℝ)^s)⁻¹)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left isum hd) _
      _ = C₀+(C*(X:ℝ)^s)*w := by dsimp [w]; ring
      _ ≤ C*(1-w)*(X:ℝ)^s+(C*(X:ℝ)^s)*w := by
        apply add_le_add_left
        exact slack.trans (le_mul_of_one_le_right (mul_nonneg cpos gap.le) x1)
      _ = C*(X:ℝ)^s := by ring

theorem power_bound_list (ds : List ℕ) (F : ℕ → ℝ) (F0 : F 0 ≤ 0)
    (s d C₀ : ℝ) (hs : 0 ≤ s) (hd : 0 ≤ d) (hD : ∀ m∈ds, 1 < m)
    (contract : d * (ds.map (fun m : ℕ => ((m : ℝ)^s)⁻¹)).sum < 1)
    (step : ∀ X : ℕ, F X ≤ C₀+d*(ds.map (fun m => F (X/m))).sum) :
    ∃ C : ℝ, ∀ X : ℕ, F X ≤ C*(X:ℝ)^s := by
  have cast (f : ℕ → ℝ) : (∑ i : Fin ds.length, f (ds.get i)) = (ds.map f).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (f ∘ ds.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
  apply power_bound_of_contraction Finset.univ ds.get F F0 s d C₀ hs hd
  · exact fun i _ => hD _ (ds.get_mem i)
  · simpa only [cast (fun m => ((m : ℝ)^s)⁻¹)] using contract
  · intro X
    simpa only [cast (fun m => F (X/m))] using step X

end KlarnerOrbit

namespace KlarnerOrbit
open Filter Finset OMA.S_oeis_a073942
open scoped Classical Topology

private theorem parents {z : ℕ} (h : Reach z) :
    z=1 ∨ (∃ p, Reach p ∧ z=2*p+1) ∨ ∃ p, Reach p ∧ z=3*p+1 := by
  cases h with
  | one => exact Or.inl rfl
  | left h => exact Or.inr (Or.inl ⟨_,h,rfl⟩)
  | right h => exact Or.inr (Or.inr ⟨_,h,rfl⟩)

theorem orbit_cover (X : ℕ) : K X ≤ 1+K (X/2)+K (X/3) := by
  let B (x : ℕ) := (range (x+1)).filter Reach
  have sub : B X ⊆ insert 1 (((B (X/2)).image (fun m=>2*m+1)) ∪
      ((B (X/3)).image (fun m=>3*m+1))) := by
    intro z hz
    obtain ⟨lt,h⟩ := mem_filter.mp hz
    have zl := mem_range.mp lt
    rcases parents h with rfl|⟨m,hm,rfl⟩|⟨m,hm,rfl⟩
    · simp
    · apply mem_insert_of_mem <| mem_union_left _ ?_
      exact mem_image.mpr ⟨m,mem_filter.mpr ⟨mem_range.mpr (by omega),hm⟩,rfl⟩
    · apply mem_insert_of_mem <| mem_union_right _ ?_
      exact mem_image.mpr ⟨m,mem_filter.mpr ⟨mem_range.mpr (by omega),hm⟩,rfl⟩
  have a := card_le_card sub
  have b := card_insert_le 1 (((B (X/2)).image (fun m=>2*m+1)) ∪ ((B (X/3)).image (fun m=>3*m+1)))
  have c := card_union_le ((B (X/2)).image (fun m=>2*m+1)) ((B (X/3)).image (fun m=>3*m+1))
  have e := card_image_le (s:=B (X/2)) (f:=fun m=>2*m+1)
  have f := card_image_le (s:=B (X/3)) (f:=fun m=>3*m+1)
  simp only [K,Nat.count_eq_card_filter_range]
  change (B X).card ≤ 1+(B (X/2)).card+(B (X/3)).card
  omega

theorem orbit_power {s : ℝ} (hs : 0 ≤ s) (h : ((2:ℝ)^s)⁻¹+((3:ℝ)^s)⁻¹<1) :
    ∃ C : ℝ, ∀ X : ℕ, (K X:ℝ)≤C*(X:ℝ)^s := by
  apply power_bound_list [2,3] (fun X=>(K X:ℝ)) _ s 1 1 hs (by norm_num)
  · intro m hm; simp at hm; omega
  · simpa using h
  · intro X
    have z : (K X:ℝ)≤1+(K (X/2):ℝ)+(K (X/3):ℝ) := by exact_mod_cast orbit_cover X
    simpa [add_assoc] using z
  · have h : ¬Reach 0 := fun h => (pos h).false
    simp [K,Nat.count_succ,h]

theorem many_pairs (X : ℕ) : K X ≤ U (6*X+4) := by
  rw [K,U,Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
  apply card_le_card_of_injOn (fun m=>6*m+4)
  · intro m hm
    obtain ⟨hx,h⟩ := mem_filter.mp hm
    have b:=mem_range.mp hx
    change 6*m+4 ∈ _
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by convert Reach.right (Reach.left h) using 1;omega,
      by convert Reach.left (Reach.right h) using 1;omega⟩
  · intro i _ j _ he; dsimp at he; omega

theorem rank_after_last_gap {X : ℕ} (h : 0<U X) : a (U X)≤K X := by
  have hi : U X-1 < Nat.count unitGap (K X+1) := by rw [count_gaps]; omega
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count hi)

private def iterateCutoff (Y : ℕ) : ℕ → ℕ
  | 0 => Y
  | n+1 => 6*(iterateCutoff Y n)+4

private theorem iterate_upper (Y n : ℕ) : iterateCutoff Y n+1≤6^n*(Y+1) := by
  induction n with
  | zero => simp [iterateCutoff]
  | succ n ih => rw [iterateCutoff,pow_succ]; nlinarith

private theorem iterate_lower (Y n : ℕ) : Y ≤ iterateCutoff Y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterateCutoff]; omega

theorem often_small_of_exponent {s d : ℝ} (hs : 0 ≤ s)
    (summableWeights : ((2:ℝ)^s)⁻¹+((3:ℝ)^s)⁻¹<1) (hd : (6:ℝ)^s<d) :
    ∃ᶠ j : ℕ in atTop, (a j:ℝ)<d*j := by
  obtain ⟨C,hC⟩ := orbit_power hs summableWeights
  have z : (0:ℝ)<(6:ℝ)^s := Real.rpow_pos_of_pos (by norm_num) _
  have dp := z.trans hd
  by_contra! H
  obtain ⟨J,H⟩ := eventually_atTop.mp H
  let Y := term (J+1)
  have gy : K Y=J+2 := rank_term _
  have cpos : 0≤C := by
    have test := hC 1
    simpa using (Nat.cast_nonneg (α:=ℝ) (K 1)).trans test
  have step (X : ℕ) (hX : Y≤X) : d*(K X:ℝ) ≤ K (6*X+4) := by
    have ge := K_mono hX
    have hp := many_pairs X
    have hJ := H (U (6*X+4)) (by omega)
    have last := rank_after_last_gap (X:=6*X+4) (by omega)
    have hp' : (K X:ℝ)≤U (6*X+4) := by exact_mod_cast hp
    exact (mul_le_mul_of_nonneg_left hp' dp.le).trans (hJ.trans (by exact_mod_cast last))
  have iterate (n : ℕ) : d^n ≤ K (iterateCutoff Y n) := by
    induction n with
    | zero => simp [iterateCutoff,gy]; have := Nat.cast_nonneg (α:=ℝ) J; linarith
    | succ n ih =>
      rw [pow_succ',iterateCutoff]
      exact (mul_le_mul_of_nonneg_left ih dp.le).trans (step _ (iterate_lower _ _))
  have bound (n : ℕ) : (d/6^s)^n ≤ C*(Y+1:ℕ)^s := by
    have grow : (iterateCutoff Y n:ℝ)≤(6:ℝ)^n*(Y+1:ℕ) := by
      exact_mod_cast (Nat.le_succ _).trans (iterate_upper Y n)
    have est := (iterate n).trans (hC _)
    have est' := est.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) grow hs) cpos)
    rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤6),
      mul_comm (n:ℝ) s,Real.rpow_mul (by norm_num : (0:ℝ)≤6),Real.rpow_natCast] at est'
    rw [div_pow,div_le_iff₀ (pow_pos z n)]
    nlinarith [est']
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C*(Y+1:ℕ)^s) ((one_lt_div z).mpr hd)
  exact (not_lt_of_ge (bound n)) hn

/-- Every number strictly above the affine word growth threshold is exceeded
downwards by the source rank ratio infinitely often. -/
theorem often_small {δ d : ℝ} (hδ : 0 ≤ δ)
    (degree : ((2:ℝ)^δ)⁻¹+((3:ℝ)^δ)⁻¹=1) (hd : (6:ℝ)^δ<d) :
    ∃ᶠ j : ℕ in atTop, (a j:ℝ)<d*j := by
  have posd := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<6) δ).trans hd
  have logpos : 0<Real.log 6 := Real.log_pos (by norm_num)
  have upper : δ < Real.log d/Real.log 6 := (lt_div_iff₀ logpos).mpr
    ((Real.rpow_lt_iff_lt_log (by norm_num) posd).mp hd)
  obtain ⟨s,above,below⟩ := exists_between upper
  apply often_small_of_exponent (s:=s) (hδ.trans above.le)
  · rw [←degree]
    apply add_lt_add <;> apply (inv_lt_inv₀ (by positivity) (by positivity)).mpr <;>
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) above
  · apply (Real.rpow_lt_iff_lt_log (by norm_num) posd).mpr
    exact (lt_div_iff₀ logpos).mp below

/-- Any limiting rank slope is at most 6^δ, with δ the classical word exponent. -/
theorem upper_of_limit {c δ : ℝ} (hδ : 0 ≤ δ) (degree : ((2:ℝ)^δ)⁻¹+((3:ℝ)^δ)⁻¹=1)
    (h : Tendsto (fun n : ℕ => (a n:ℝ)/n) atTop (𝓝 c)) : c≤(6:ℝ)^δ := by
  by_contra! hc
  obtain ⟨d,hd,dc⟩ := exists_between hc
  have f := often_small hδ degree hd
  have event := h.eventually_const_lt dc
  have clash := f.and_eventually (event.and (eventually_gt_atTop 0))
  obtain ⟨n,lt,gt,hn⟩ := clash.exists
  exact (not_lt_of_ge lt.le) ((lt_div_iff₀ (by exact_mod_cast hn)).mp gt)

theorem exponent_exists_unique :
    ∃! δ : ℝ, δ∈Set.Icc 0 1 ∧ ((2:ℝ)^δ)⁻¹+((3:ℝ)^δ)⁻¹=1 := by
  let weight (s : ℝ) := ((2:ℝ)^s)⁻¹+((3:ℝ)^s)⁻¹
  have cont : Continuous weight := by dsimp [weight]; apply Continuous.add <;> apply Continuous.inv₀ <;> first | fun_prop (disch := norm_num) | intro x; positivity
  have decreases : StrictAnti weight := by
    intro a b h
    apply add_lt_add <;> apply (inv_lt_inv₀ (by positivity) (by positivity)).mpr <;>
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h
  obtain ⟨δ,hd,hδ⟩ := intermediate_value_Icc' (zero_le_one' ℝ) cont.continuousOn
    (show 1∈Set.Icc (weight 1) (weight 0) by norm_num [weight])
  exact ⟨δ,⟨hd,hδ⟩,fun y hy => decreases.injective (hy.2.trans hδ.symm)⟩

theorem rank_liminf {δ : ℝ} (hδ : 0 ≤ δ) (degree : ((2:ℝ)^δ)⁻¹+((3:ℝ)^δ)⁻¹=1) :
    liminf (fun j : ℕ=>(a j:ℝ)/j) atTop ≤ (6:ℝ)^δ := by
  apply le_of_forall_gt
  intro d' hd'
  obtain ⟨d,hd,hd'⟩ := exists_between hd'
  apply lt_of_le_of_lt _ hd'
  have often := (often_small hδ degree hd).and_eventually (eventually_gt_atTop 0)
  have result : ∃ᶠ j : ℕ in atTop, (a j:ℝ)/j ≤ d := often.mono (fun j ⟨lt,hj⟩=>
    ((div_lt_iff₀ (by exact_mod_cast hj)).mpr lt).le)
  refine liminf_le_of_frequently_le result ?_
  refine ⟨0,?_⟩
  change ∀ᶠ j : ℕ in atTop, 0 ≤ (a j:ℝ)/j
  filter_upwards with j; positivity

theorem liminf_at_word_exponent : ∃ δ : ℝ, δ ∈ Set.Icc 0 1 ∧
    ((2:ℝ)^δ)⁻¹+((3:ℝ)^δ)⁻¹=1 ∧ liminf (fun j : ℕ => (a j:ℝ)/j) atTop ≤ (6:ℝ)^δ := by
  obtain ⟨δ,⟨h,e⟩,_⟩ := exponent_exists_unique
  exact ⟨δ,h,e,rank_liminf h.1 e⟩
end KlarnerOrbit

namespace KlarnerOrbit
open Filter OMA.S_oeis_a073942
open scoped Topology

private noncomputable abbrev testExponent : ℝ := 1601/2032

private theorem pow_test {x : ℝ} (hx : 0≤x) : (x^testExponent)^2032=x^(1601:ℕ) := by
  rw [←Real.rpow_natCast,←Real.rpow_mul hx]
  norm_num [testExponent]

private theorem cert_inv (d n : ℕ) (hd : 0<d)
    (h : (10^8:ℕ)^2032 ≤ n^2032*d^1601) :
    ((d:ℝ)^testExponent)⁻¹ ≤ (n:ℝ)/10^8 := by
  have pd : (0:ℝ)<d := by exact_mod_cast hd
  rw [inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos pd _)]
  apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 2032≠0)).mp
  rw [one_pow,mul_pow,div_pow,pow_test pd.le,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast h

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 8192 in
theorem often_below_4103 : ∃ᶠ j : ℕ in atTop, (a j:ℝ)<(4103/1000:ℝ)*j := by
  apply often_small_of_exponent (s:=testExponent) (by norm_num [testExponent])
  · have a := cert_inv 2 57918908 (by decide) (by decide)
    have b := cert_inv 3 42080334 (by decide) (by decide)
    push_cast at a b
    linarith
  · apply (pow_lt_pow_iff_left₀ (n:=2032) (by positivity) (by norm_num) (by decide)).mp
    rw [pow_test (by norm_num),div_pow,lt_div_iff₀ (by positivity)]
    exact_mod_cast (show (6:ℕ)^1601*1000^2032<4103^2032 by decide)
end KlarnerOrbit
