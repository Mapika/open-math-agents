import OMAStatements.S_mo_179372

/-!
# An optimal periodic set meeting each prescribed arithmetic progression

Charles Y. Zheng asks for the least density of a hitting set for a given
finite collection of steps. We minimize over finitely many periods and residue
sets. A closed walk of binary windows gives a periodic hitting set, and deleting
short loops bounds the density of any hitting set from below. The periodic
density calculation uses positive integer prefixes as in the source.

Source: https://mathoverflow.net/questions/179372
The state graph adapts Bollobás, Janson and Riordan, Theorem 5.1
(https://arxiv.org/abs/0910.3815).
Credit: @Mapika
-/

namespace OMA.S_mo_179372

def memory (k : ℕ) (D : Finset ℕ) : ℕ := (k - 1) * D.sup id

abbrev WordState (k : ℕ) (D : Finset ℕ) := Fin (memory k D) → Bool

/-- An edge emits the first bit of a legal window. The adjacent states
record the overlapping prefix and suffix of the window. -/
def WordStep (k : ℕ) (D : Finset ℕ) (s : WordState k D) (b : Bool)
    (t : WordState k D) : Prop :=
  ∃ w : ℕ → Bool,
    (∀ i : Fin (memory k D), w i = s i) ∧
    (∀ i : Fin (memory k D), w (i.val + 1) = t i) ∧
    w 0 = b ∧ ∀ d ∈ D, ∃ j < k, w (j*d) = true

noncomputable def hitBit (H : Set ℕ) (i : ℕ) : Bool := by
  classical
  exact decide (i+1 ∈ H)

@[simp] theorem hitBit_eq_true {H : Set ℕ} {i : ℕ} : hitBit H i = true ↔ i+1 ∈ H := by
  classical
  simp [hitBit]

theorem steps_of_hits {k : ℕ} {D : Finset ℕ} (H : Set ℕ) (hh : Hits k D H) :
    ∃ v : ℕ → WordState k D, ∀ i, WordStep k D (v i) (hitBit H i) (v (i+1)) := by
  refine ⟨fun n i => hitBit H (n+i.val), fun n => ?_⟩
  refine ⟨fun i => hitBit H (n+i), fun _ => rfl, ?_, by simp, ?_⟩
  · intro i
    change hitBit H (n + (i.val + 1)) = hitBit H (n + 1 + i.val)
    congr 1
    omega
  · intro d hd
    obtain ⟨j, hj, hit⟩ := hh (n+1) (by omega) d hd
    exact ⟨j, hj, hitBit_eq_true.mpr (by simpa only [Nat.add_right_comm] using hit)⟩

private theorem hits_of_infinite_steps {k : ℕ} {D : Finset ℕ}
    (v : ℕ → WordState k D) (b : ℕ → Bool)
    (hedge : ∀ i, WordStep k D (v i) (b i) (v (i+1))) :
    ∀ n d, d ∈ D → ∃ j < k, b (n+j*d) = true := by
  choose w pre suf val good using hedge
  have payload : ∀ m, m ≤ memory k D → ∀ n, w n m = b (n + m) := by
    intro m
    induction m with
    | zero => intro _ n; simpa using val n
    | succ m ih =>
      intro hm n
      let i : Fin (memory k D) := ⟨m, by omega⟩
      calc
        w n (m+1) = v (n+1) i := suf n i
        _ = w (n+1) m := (pre (n+1) i).symm
        _ = b (n+(m+1)) := by rw [ih (by omega)]; congr 1; omega
  intro n d hd
  obtain ⟨j, hj, hbit⟩ := good n d hd
  have hjd : j*d ≤ memory k D :=
    Nat.mul_le_mul (by omega : j ≤ k-1) (Finset.le_sup (f := id) hd)
  exact ⟨j, hj, (payload (j*d) hjd n).symm.trans hbit⟩

theorem hits_of_closed_steps {k : ℕ} {D : Finset ℕ} {p : ℕ} (hp : 0 < p)
    (v : ℕ → WordState k D) (b : ℕ → Bool) (hclosed : v p = v 0)
    (hedge : ∀ i < p, WordStep k D (v i) (b i) (v (i+1))) :
    Hits k D (periodicSet p ((Finset.range p).filter (fun i => b i = true))) := by
  have hnext (n : ℕ) : v (n % p + 1) = v ((n+1) % p) := by
    rw [← Nat.mod_add_mod n p 1]
    have hlt := Nat.mod_lt n hp
    rcases Nat.lt_or_eq_of_le (show n % p + 1 ≤ p by omega) with h|h
    · rw [Nat.mod_eq_of_lt h]
    · rw [h, Nat.mod_self, hclosed]
  have hedges (n : ℕ) : WordStep k D (v (n % p)) (b (n % p)) (v ((n+1) % p)) :=
    hnext n ▸ hedge (n % p) (Nat.mod_lt n hp)
  intro a _ d hd
  obtain ⟨j, hj, hit⟩ := hits_of_infinite_steps (fun n => v (n % p))
    (fun n => b (n % p)) hedges a d hd
  exact ⟨j, hj, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp), hit⟩⟩

end OMA.S_mo_179372

namespace OMA.S_mo_179372

private theorem splice_sum (f : ℕ → ℝ) (a p r : ℕ) :
    (∑ i ∈ Finset.range (a + r), if i < a then f i else f (i + p)) +
      (∑ i ∈ Finset.range p, f (a + i)) =
    ∑ i ∈ Finset.range (a + p + r), f i := by
  rw [Finset.sum_range_add _ a r, Finset.sum_range_add f (a + p) r,
    Finset.sum_range_add f a p]
  have hinit : (∑ i ∈ Finset.range a, if i < a then f i else f (i + p)) =
      ∑ i ∈ Finset.range a, f i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [Finset.mem_range.mp hi]
  rw [hinit]
  have htail (i : ℕ) : (if a + i < a then f (a + i) else f (a + i + p)) =
      f (a + p + i) := by
    rw [if_neg (by omega), Nat.add_right_comm]
  simp only [htail]
  abel

private theorem repeated_state {V : Type*} [Fintype V] (v : ℕ → V) :
    ∃ a p : ℕ, 0 < p ∧ a + p ≤ Fintype.card V ∧ v (a + p) = v a := by
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (Fintype.card V + 1) => v t.val) (by simp)
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hi := i.isLt
  have hj := j.isLt
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨i, j.val - i.val, by omega, by omega, ?_⟩
    simpa only [show i.val + (j.val - i.val) = j.val by omega] using heq.symm
  · refine ⟨j, i.val - j.val, by omega, by omega, ?_⟩
    simpa only [show j.val + (i.val - j.val) = i.val by omega] using heq

/-- Removing a short closed subwalk preserves its two joining states. Any
lower bound on all short cycle means therefore bounds every walk up to the
weight allowance for at most one simple path. -/
theorem walk_lower_bound {V : Type*} [Fintype V] (E : V → Bool → V → Prop)
    (μ : ℝ) (hμ : 0 ≤ μ)
    (hc : ∀ (p : ℕ) (v : ℕ → V) (b : ℕ → Bool), 0 < p →
      p ≤ Fintype.card V → v p = v 0 →
      (∀ i < p, E (v i) (b i) (v (i + 1))) →
      μ * p ≤ ∑ i ∈ Finset.range p, (if b i then (1 : ℝ) else 0))
    (n : ℕ) (v : ℕ → V) (b : ℕ → Bool)
    (he : ∀ i < n, E (v i) (b i) (v (i + 1))) :
    μ * n ≤ (∑ i ∈ Finset.range n, (if b i then (1 : ℝ) else 0)) +
      μ * Fintype.card V := by
  induction n using Nat.strong_induction_on generalizing v b with
  | h n ih =>
    by_cases hshort : n ≤ Fintype.card V
    · have h1 : μ * (n : ℝ) ≤ μ * (Fintype.card V : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hshort) hμ
      have h2 : 0 ≤ ∑ i ∈ Finset.range n, (if b i then (1 : ℝ) else 0) :=
        Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
      linarith
    obtain ⟨a, p, hp, hap, hclosed⟩ := repeated_state v
    let r := n - (a + p)
    have hn : n = a + p + r := by dsimp [r]; omega
    have hcyc := hc p (fun i => v (a+i)) (fun i => b (a+i)) hp (by omega)
      (by simpa using hclosed) (by
        intro i hi
        simpa only [Nat.add_assoc] using he (a+i) (by omega))
    let q : ℕ → ℕ := fun i => if i < a then i else i + p
    have hnew : ∀ i < a+r, E (v (q i)) (b (q i)) (v (q (i+1))) := by
      intro i hi
      by_cases hia : i < a
      · by_cases hsucc : i + 1 < a
        · simpa [q, hia, hsucc] using he i (by omega)
        · have heq : i + 1 = a := by omega
          simpa [q, hia, hsucc, heq, hclosed] using he i (by omega)
      · have hsucc : ¬ i + 1 < a := by omega
        simpa [q, hia, hsucc, Nat.add_right_comm] using he (i+p) (by omega)
    have hrec := ih (a+r) (by omega) (fun i => v (q i)) (fun i => b (q i)) hnew
    have hs := splice_sum (fun i => if b i then (1 : ℝ) else 0) a p r
    have hsplice (i : ℕ) : (if b (q i) then (1 : ℝ) else 0) =
        (if i < a then (if b i then (1 : ℝ) else 0) else
          (if b (i+p) then (1 : ℝ) else 0)) := by
      by_cases hia : i < a <;> simp [q, hia]
    simp only [hsplice] at hrec
    rw [hn]
    push_cast at hrec ⊢
    linarith

end OMA.S_mo_179372

namespace OMA.S_mo_179372
open scoped Classical
open Filter Topology

theorem proportion_eq_sum (H : Set ℕ) (n : ℕ) :
    proportion H n =
      (∑ i ∈ Finset.range n, if i+1 ∈ H then (1:ℝ) else 0) / n := by
  unfold proportion
  congr 1
  rw [← Finset.sum_boole, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

theorem bound_density (H : Set ℕ) (x μ C : ℝ) (hx : HasDensity H x)
    (bound : ∀ n : ℕ, μ * n ≤ (∑ i ∈ Finset.range n,
       if hitBit H i = true then (1 : ℝ) else 0) + C) : μ ≤ x := by
  have conv : Tendsto (fun n : ℕ => proportion H n + C / n) atTop (𝓝 x) := by
    simpa using hx.add (tendsto_const_div_atTop_nhds_zero_nat C)
  apply le_of_tendsto_of_tendsto (f := fun _ : ℕ => μ) tendsto_const_nhds conv
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [proportion_eq_sum, ← add_div, le_div_iff₀ hpos]
  simpa using bound n

end OMA.S_mo_179372

namespace OMA.S_mo_179372
open Filter Finset
open scoped Topology

private theorem periodic_mean {p : ℕ} (hp : 0 < p) {R : Finset ℕ} (hR : R ⊆ range p) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, if (i+1) % p ∈ R then (1:ℝ) else 0) / n)
      atTop (𝓝 ((R.card : ℝ)/p)) := by
  classical
  let f : ℕ → ℝ := fun n => if n % p ∈ R then 1 else 0
  let S : ℕ → ℝ := fun n => ∑ i ∈ range n, f (i+1)
  have period : S p = R.card := by
    have hshift := (sum_range_succ' f p).symm.trans (sum_range_succ f p)
    have hf : f p = f 0 := by by_cases h : 0 ∈ R <;> simp [f,h]
    have unshift : (∑ i ∈ range p, f i) = R.card := by
      calc
        _ = ∑ i ∈ range p, if i ∈ R then (1 : ℝ) else 0 := by
          apply sum_congr rfl
          intro i hi
          simp only [f, Nat.mod_eq_of_lt (mem_range.mp hi)]
        _ = _ := by rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hR]
    change (∑ i ∈ range p, f (i + 1)) = _
    rw [hf, unshift] at hshift
    exact add_right_cancel hshift
  have add_blocks (q r : ℕ) : S (p*q+r) = S (p*q) + S r := by
    simp only [S, sum_range_add]
    congr 1
    apply sum_congr rfl
    intro i _
    simp only [f, Nat.add_assoc, Nat.mul_add_mod]
  have blocks (q : ℕ) : S (p*q) = q * (R.card : ℝ) := by
    induction q with
    | zero => simp [S]
    | succ q ih => rw [Nat.mul_succ, add_blocks, ih, period]; push_cast; ring
  have decomposition (n : ℕ) : S n = (n / p : ℕ) * (R.card : ℝ) + S (n % p) := by
    calc
      S n = S (p*(n/p) + n%p) := congrArg S (by rw [Nat.add_comm, Nat.mod_add_div])
      _ = _ := by rw [add_blocks, blocks]
  have Snonneg (n : ℕ) : 0 ≤ S n := by
    apply sum_nonneg
    intro _ _
    unfold f
    split <;> norm_num
  have Sbound (n : ℕ) : S n ≤ n := by
    calc
      _ ≤ ∑ _ ∈ range n, (1 : ℝ) := by
        apply sum_le_sum
        intro _ _
        unfold f
        split <;> norm_num
      _ = _ := by simp
  have remLimit : Tendsto (fun n : ℕ => S (n%p) / n) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (.of_forall fun n => Snonneg (n%p))
      (.of_forall fun n => (Sbound (n%p)).trans (Nat.cast_le.mpr (Nat.mod_lt n hp).le))
      tendsto_natCast_atTop_atTop
  have lim := ((tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_mod_div_atTop_nhds_zero_nat hp)).const_mul
    ((R.card : ℝ)/p)
  have finalLim := lim.add remLimit
  simp only [sub_zero, mul_one, add_zero] at finalLim
  change Tendsto (fun n : ℕ => S n / n) _ _
  apply finalLim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [decomposition n]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have eqn : (n%p : ℕ) + (p:ℝ)*(n/p : ℕ) = (n:ℝ) := by exact_mod_cast Nat.mod_add_div n p
  field_simp
  linear_combination (R.card : ℝ)*eqn.symm

theorem periodic_hasDensity {p : ℕ} (hp : 0 < p) {R : Finset ℕ} (hR : R ⊆ range p) :
    HasDensity (periodicSet p R) ((R.card : ℝ)/p) := by
  classical
  apply (periodic_mean hp hR).congr
  intro n
  rw [proportion_eq_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hi : (i+1) % p ∈ R <;> simp [periodicSet, hi]

end OMA.S_mo_179372

namespace OMA.S_mo_179372
open scoped Classical

/-- The least ratio among all feasible masks of period between one and M. -/
theorem leastMask {k M : ℕ} (D : Finset ℕ) (hk : 0 < k) (hM : 0 < M) :
    ∃ p : ℕ, 0 < p ∧ p ≤ M ∧ ∃ R : Finset ℕ, R ⊆ Finset.range p ∧
      Hits k D (periodicSet p R) ∧
      ∀ q : ℕ, 0 < q → q ≤ M → ∀ S : Finset ℕ, S ⊆ Finset.range q →
        Hits k D (periodicSet q S) → (R.card : ℝ) / p ≤ (S.card : ℝ) / q := by
  classical
  let candidates := (Finset.Icc 1 M ×ˢ (Finset.range M).powerset).filter
    (fun a => a.2 ⊆ Finset.range a.1 ∧ Hits k D (periodicSet a.1 a.2))
  have mem (q : ℕ) (S : Finset ℕ) : (q,S) ∈ candidates ↔
      0 < q ∧ q ≤ M ∧ S ⊆ Finset.range q ∧ Hits k D (periodicSet q S) := by
    simp only [candidates, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_powerset]
    constructor
    · rintro ⟨⟨⟨hq,hM'⟩,_⟩,hS,hH⟩
      exact ⟨hq,hM',hS,hH⟩
    · rintro ⟨hq,hM',hS,hH⟩
      exact ⟨⟨⟨hq,hM'⟩, hS.trans (Finset.range_mono hM')⟩,hS,hH⟩
  have Hone : Hits k D (periodicSet 1 {0}) := by
    intro a _ d _
    exact ⟨0,hk,by simp [periodicSet, Nat.mod_one]⟩
  have nonempty : candidates.Nonempty :=
    ⟨(1,{0}), (mem 1 {0}).mpr ⟨by decide,hM,by decide,Hone⟩⟩
  let ratio (s : ℕ × Finset ℕ) : ℝ := (s.2.card : ℝ)/s.1
  obtain ⟨⟨p,R⟩, hpR, hmin⟩ := candidates.exists_min_image ratio nonempty
  obtain ⟨hp,hpM,hr,hH⟩ := (mem p R).mp hpR
  exact ⟨p,hp,hpM,R,hr,hH,fun q hq hqM S hs hsH =>
    hmin (q,S) ((mem q S).mpr ⟨hq,hqM,hs,hsH⟩)⟩

/-- The finite-walk extremum is a lower bound for every genuine natural density. -/
theorem globally_minimal {k : ℕ} {D : Finset ℕ} (μ : ℝ) (hμ : 0 ≤ μ)
    (hmin : ∀ q : ℕ, 0 < q → q ≤ 2 ^ memory k D →
      ∀ S : Finset ℕ, S ⊆ Finset.range q → Hits k D (periodicSet q S) →
        μ ≤ (S.card : ℝ) / q) (H : Set ℕ) (x : ℝ) (hH : Hits k D H)
    (hx : HasDensity H x) : μ ≤ x := by
  classical
  let V := WordState k D
  have hcard : Fintype.card V = 2 ^ memory k D := by simp [V, WordState]
  have cycles (p : ℕ) (v : ℕ → V) (b : ℕ → Bool) (hp : 0 < p) (hB : p ≤ Fintype.card V)
      (hloop : v p = v 0) (he : ∀ i < p, WordStep k D (v i) (b i) (v (i+1))) :
      μ * (p : ℝ) ≤ ∑ i ∈ Finset.range p, if b i then (1 : ℝ) else 0 := by
    have h := hmin p hp (hcard ▸ hB) _ (Finset.filter_subset _ _)
      (hits_of_closed_steps hp v b hloop he)
    rw [Finset.sum_boole]
    exact (le_div_iff₀ (by exact_mod_cast hp : 0 < (p : ℝ))).mp h
  obtain ⟨v,hv⟩ := steps_of_hits H hH
  apply bound_density H x μ (μ * Fintype.card V) hx
  intro n
  exact walk_lower_bound (WordStep k D) μ hμ cycles n v (hitBit H) (fun i _ => hv i)

end OMA.S_mo_179372

open OMA.S_mo_179372

theorem OMA.solution : type_of% @OMA.S_mo_179372.main := by
  intro k D hk _ _
  obtain ⟨p,hp,hpB,R,hR,hH,hmin⟩ :=
    leastMask (M := 2 ^ memory k D) D hk (by positivity)
  refine ⟨p,hp,hpB,R,hR,hH,periodic_hasDensity hp hR,?_⟩
  intro H x hh hx
  exact globally_minimal _ (by positivity) hmin H x hh hx
