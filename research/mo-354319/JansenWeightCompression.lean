import Mathlib

/-!
# Minimizing weights while preserving maximum independent sets

Source: https://mathoverflow.net/questions/354319 (Bart Jansen, March 2020).
The proof below gives a graph on 4k+2 vertices forcing an equivalent weight of at least 2^k.
See the companion note jansen_weight_compression.md for the stronger quantitative bound and prior art.

We use positive integer input weights. This agrees with the author's range
starting at 1 and the stated positive result for forests. If zero input weights
were allowed, a single isolated vertex of weight zero would already refute the
claim, since both the empty and the singleton set would be optimal.

For a positive bound B, the condition that B(n)^k ≤ 2^n eventually for every
positive integer k is equivalent to log₂ B(n) = o(n).
-/

namespace OMA.S_mo_354319

/-- The collection of all maximum-weight independent sets of a finite graph. -/
def optima {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → ℕ) :
    Set (Finset (Fin n)) :=
  {S | G.IsIndepSet (S : Set (Fin n)) ∧
    ∀ T : Finset (Fin n), G.IsIndepSet (T : Set (Fin n)) →
      (∑ v ∈ T, w v) ≤ ∑ v ∈ S, w v}

end OMA.S_mo_354319

namespace Refute354319
open OMA.S_mo_354319

/-- Two data vertices on each of k+1 levels and two selectors for each transition. -/
abbrev V (k : ℕ) := (Fin (k+1) × Bool) ⊕ (Fin k × Bool)
abbrev data {k : ℕ} (i : Fin (k+1)) (b : Bool) : V k := .inl (i,b)
abbrev pick {k : ℕ} (i : Fin k) (b : Bool) : V k := .inr (i,b)

def low {k : ℕ} (i : Fin k) (b : Bool) : V k := data i.castSucc b
def hi {k : ℕ} (i : Fin k) (b : Bool) : V k := data i.succ b

/-- Each selector can be accompanied by either its single high vertex or both low vertices. -/
def adjacent {k : ℕ} : V k → V k → Prop
  | .inl (i,_), .inl (j,_) => i ≠ j
  | .inr a, .inr b => a ≠ b
  | .inr (i,b), .inl (j,c) | .inl (j,c), .inr (i,b) =>
      j ≠ i.castSucc ∧ (j ≠ i.succ ∨ c ≠ b)

def graph (k : ℕ) : SimpleGraph (V k) where
  Adj := adjacent
  symm := ⟨by
    rintro (⟨i,b⟩|⟨i,b⟩) (⟨j,c⟩|⟨j,c⟩) <;> simp [adjacent, ne_comm]
    grind⟩
  loopless := ⟨by rintro (⟨i,b⟩|⟨i,b⟩) <;> simp [adjacent]⟩

abbrev opts {α : Type} (G : SimpleGraph α) (w : α → ℕ) (s : Finset α) : Prop :=
  G.IsIndepSet (s : Set α) ∧ ∀ t : Finset α, G.IsIndepSet (t : Set α) →
    (∑ v ∈ t, w v) ≤ ∑ v ∈ s, w v

private lemma independent_map {α β : Type} (e : α ≃ β) (G : SimpleGraph α)
    (s : Finset α) :
    (G.comap e.symm).IsIndepSet ((s.map e.toEmbedding : Finset β) : Set β) ↔
      G.IsIndepSet (s : Set α) := by
  simp only [SimpleGraph.isIndepSet_iff, Set.Pairwise, Finset.mem_coe,
    Finset.mem_map, SimpleGraph.comap_adj, Equiv.toEmbedding_apply]
  constructor
  · intro h x hx y hy hxy
    simpa using h (x := e x) ⟨x,hx,rfl⟩ (y := e y) ⟨y,hy,rfl⟩ (e.injective.ne hxy)
  · intro h x hx y hy hxy
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨y,hy,rfl⟩ := hy
    simpa using h hx hy (fun he => hxy (congrArg e he))

lemma opts_map {α β : Type} (e : α ≃ β) (G : SimpleGraph α) (w : β → ℕ)
    (s : Finset α) :
    opts (G.comap e.symm) w (s.map e.toEmbedding) ↔ opts G (w ∘ e) s := by
  classical
  unfold opts
  rw [independent_map]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Function.comp_apply]
  apply and_congr_right
  intro _
  constructor
  · intro h t ht
    simpa using h (t.map e.toEmbedding) ((independent_map e G t).mpr ht)
  · intro h t ht
    let t' := t.map e.symm.toEmbedding
    have heq : t'.map e.toEmbedding = t := by ext x; simp [t']
    have ht' := (independent_map e G t').mp (heq ▸ ht)
    have hh := h t' ht'
    simpa [t'] using hh

def weight (k M : ℕ) : V k → ℕ
  | .inl (i,_) => 2 ^ i.val
  | .inr (i,_) => M - 2 ^ (i.val + 1)

def center {k : ℕ} (i : Fin k) (b : Bool) : Finset (V k) := {pick i b, hi i b}
def leaves {k : ℕ} (i : Fin k) (b : Bool) : Finset (V k) :=
  {pick i b, low i false, low i true}

private lemma center_ind {k : ℕ} (i : Fin k) (b : Bool) :
    (graph k).IsIndepSet ((center i b : Finset _) : Set _) := by
  simp [SimpleGraph.isIndepSet_iff, Set.Pairwise, center, hi, graph, adjacent]

private lemma leaves_ind {k : ℕ} (i : Fin k) (b : Bool) :
    (graph k).IsIndepSet ((leaves i b : Finset _) : Set _) := by
  simp [SimpleGraph.isIndepSet_iff, Set.Pairwise, leaves, low, graph, adjacent]

private lemma center_sum {k : ℕ} (w : V k → ℕ) (i : Fin k) (b : Bool) :
    ∑ v ∈ center i b, w v = w (pick i b) + w (hi i b) := by simp [center, hi]

private lemma leaves_sum {k : ℕ} (w : V k → ℕ) (i : Fin k) (b : Bool) :
    ∑ v ∈ leaves i b, w v = w (pick i b) + (w (low i false) + w (low i true)) := by
  simp [leaves, low]

private lemma within {k : ℕ} (s : Finset (V k)) (hs : (graph k).IsIndepSet (s : Set _))
    (i : Fin k) (b : Bool) (hm : pick i b ∈ s) :
    s ⊆ center i b ∨ s ⊆ leaves i b := by
  have avoid {v u : V k} (hv : v ∈ s) (hu : u ∈ s) : ¬adjacent v u := by
    intro ha
    exact ((graph k).isIndepSet_iff.mp hs) hv hu ((graph k).ne_of_adj ha) ha
  by_cases hc : hi i b ∈ s
  · left
    rintro (⟨j,c⟩|⟨j,c⟩) hj
    · have h₁ := avoid hc hj
      have h₂ := avoid hm hj
      simp [hi, adjacent] at h₁ h₂
      subst j
      have hne : i.succ ≠ i.castSucc := by simp [Fin.ext_iff]
      have hc' : c = b := by tauto
      subst c
      simp [center,hi]
    · have h := avoid hm hj
      simp [adjacent] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [center]
  · right
    rintro (⟨j,c⟩|⟨j,c⟩) hj
    · have h := avoid hm hj
      by_cases hj' : j = i.castSucc
      · subst j; cases c <;> simp [leaves, low]
      · have hsame : j = i.succ ∧ c = b := by
          simpa [adjacent, hj', not_or] using h
        obtain ⟨rfl,rfl⟩ := hsame
        exact (hc hj).elim
    · have h := avoid hm hj
      simp [adjacent] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [leaves]

def cap (k : ℕ) : ℕ := 1 + ∑ p : Fin (k+1) × Bool, 2 ^ p.1.val

private lemma lt_cap (k : ℕ) (p : Fin (k+1) × Bool) : 2 ^ p.1.val < cap k := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun q : Fin (k+1) × Bool => 2 ^ q.1.val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  unfold cap
  omega

private lemma weight_pos (k : ℕ) (v : V k) : 0 < weight k (cap k) v := by
  rcases v with ⟨i,b⟩|⟨i,b⟩
  · simp [weight]
  · simpa [weight] using lt_cap k (i.succ,b)

private lemma center_weight {k : ℕ} (i : Fin k) (b : Bool) :
    ∑ v ∈ center i b, weight k (cap k) v = cap k := by
  rw [center_sum]
  simpa [weight, hi] using Nat.sub_add_cancel (Nat.le_of_lt (lt_cap k (i.succ,b)))

private lemma leaves_weight {k : ℕ} (i : Fin k) (b : Bool) :
    ∑ v ∈ leaves i b, weight k (cap k) v = cap k := by
  rw [leaves_sum]
  simp only [low, weight, Fin.val_castSucc]
  rw [← Nat.mul_two, ← pow_succ]
  exact Nat.sub_add_cancel (Nat.le_of_lt (lt_cap k (i.succ,b)))

private lemma bound {k : ℕ} (s : Finset (V k)) (hs : (graph k).IsIndepSet (s : Set _)) :
    ∑ v ∈ s, weight k (cap k) v ≤ cap k := by
  classical
  by_cases h : ∃ (i : Fin k) (b : Bool), pick i b ∈ s
  · obtain ⟨i,b,hp⟩ := h
    rcases within s hs i b hp with hh | hh
    · exact (Finset.sum_le_sum_of_subset hh).trans (center_weight i b).le
    · exact (Finset.sum_le_sum_of_subset hh).trans (leaves_weight i b).le
  · let emb : (Fin (k+1) × Bool) ↪ V k := Function.Embedding.inl
    have hh : s ⊆ Finset.univ.map emb := by
      rintro (⟨i,b⟩|⟨i,b⟩) hv
      · exact Finset.mem_map.mpr ⟨(i,b),Finset.mem_univ _,rfl⟩
      · exact (h ⟨i,b,hv⟩).elim
    calc
      _ ≤ ∑ v ∈ Finset.univ.map emb, weight k (cap k) v := Finset.sum_le_sum_of_subset hh
      _ = ∑ p : Fin (k+1) × Bool, 2 ^ p.1.val := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        rintro ⟨j,c⟩ _
        rfl
      _ ≤ cap k := Nat.le_add_left _ _

/-- Optimum ties force the high weight to equal the sum of the two low weights. -/
private lemma growth {k : ℕ} (f : V k → ℕ) (hf : ∀ v, 0 < f v)
    (hp : ∀ s : Finset (V k), opts (graph k) (weight k (cap k)) s →
      opts (graph k) f s) :
    ∀ (i : Fin (k+1)) (b : Bool), 2^i.val ≤ f (data i b) := by
  have step (i : Fin k) (b : Bool) : f (hi i b) = f (low i false) + f (low i true) := by
    have hc : opts (graph k) (weight k (cap k)) (center i b) :=
      ⟨center_ind i b, fun s hs => (bound s hs).trans (center_weight i b).ge⟩
    have hl : opts (graph k) (weight k (cap k)) (leaves i b) :=
      ⟨leaves_ind i b, fun s hs => (bound s hs).trans (leaves_weight i b).ge⟩
    have hc' := hp _ hc
    have hl' := hp _ hl
    have he := Nat.le_antisymm (hl'.2 _ hc'.1) (hc'.2 _ hl'.1)
    rw [center_sum,leaves_sum] at he
    omega
  intro i
  induction i using Fin.induction with
  | zero =>
    intro b
    simpa using Nat.succ_le_of_lt (hf (data 0 b))
  | succ i ih =>
    intro b
    change 2^(i.val+1) ≤ f (hi i b)
    rw [step, pow_succ]
    have h₁ := ih false
    have h₂ := ih true
    simp [low] at *
    omega
lemma compress_finite (B : ℕ → ℕ)
    (hcompress : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Fin n → ℕ),
      (∀ v, 0 < w v) →
      ∃ w' : Fin n → ℕ, (∀ v, 0 < w' v ∧ w' v ≤ B n) ∧
        optima G w' = optima G w)
    {α : Type} [Fintype α] (G : SimpleGraph α) (w : α → ℕ) (hw : ∀ v, 0 < w v) :
    ∃ w' : α → ℕ, (∀ v, 0 < w' v ∧ w' v ≤ B (Fintype.card α)) ∧
      ∀ s, opts G w' s ↔ opts G w s := by
  let e := Fintype.equivFin α
  obtain ⟨z, hz, hsame⟩ := hcompress _ (G.comap e.symm) (w ∘ e.symm) (fun v => hw _)
  refine ⟨z ∘ e, fun v => hz (e v), fun s => ?_⟩
  have hiff := Set.ext_iff.mp hsame (s.map e.toEmbedding)
  change opts _ z _ ↔ opts _ (w ∘ e.symm) _ at hiff
  rw [opts_map, opts_map] at hiff
  simpa [Function.comp_def] using hiff

lemma card_vertices (k : ℕ) : Fintype.card (V k) = 4 * k + 2 := by
  simp [V, Fintype.card_sum, Fintype.card_prod]
  omega

theorem exponential_lower_contradiction (B : ℕ → ℕ) (a b : ℕ) (ha : 0 < a)
    (hsub : ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n ≥ N, B n ^ k ≤ 2 ^ n)
    (hlower : ∀ m : ℕ, 0 < m → 2 ^ m ≤ B (a * m + b)) : False := by
  obtain ⟨N, hN⟩ := hsub (a + 1) (by omega)
  let m := N + b + 1
  have hNm : N ≤ m := by dsimp [m]; omega
  have hm : b < m := by dsimp [m]; omega
  have hma : m ≤ a * m := by
    simpa using Nat.mul_le_mul_right m (show 1 ≤ a by omega)
  have hp : 2 ^ (m * (a + 1)) ≤ (2 : ℕ) ^ (a * m + b) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (hlower m (by omega)) _).trans (hN _ (by omega))
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm m a] at he
  omega


theorem refutation :
    ¬ ∃ B : ℕ → ℕ, (∀ n, 0 < B n) ∧
      (∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n ≥ N, B n ^ k ≤ 2 ^ n) ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Fin n → ℕ),
        (∀ v, 0 < w v) →
        ∃ w' : Fin n → ℕ, (∀ v, 0 < w' v ∧ w' v ≤ B n) ∧
          optima G w' = optima G w := by
  rintro ⟨B, _, hsub, hcompress⟩
  apply exponential_lower_contradiction B 4 2 (by decide) hsub
  intro k _
  obtain ⟨f, hf, hopt⟩ := compress_finite B hcompress
    (graph k) (weight k (cap k)) (weight_pos k)
  have hg := growth f (fun v => (hf v).1) (fun s => (hopt s).mpr) (Fin.last k) false
  simpa only [Fin.val_last, card_vertices] using (hg.trans (hf _).2)

#print axioms refutation

end Refute354319
