import Peeling
import AffineShadowFamily

/-! STATUS: DEFECT. The first hypothesis of the proposed 643(ii) reduction in
PR 42932 is false. Füredi's 1984 Example 1.3 gives a classical obstruction.
This verification uses KoaOkano's formal affine family from November 2026 and
adapts vsolano9's private-pair injection from PR 42932 to the actual shadow. -/

namespace CoreObstruction
open Filter KoaOkano.ShadowPacking
open scoped Classical
noncomputable section
def shadow {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (H : Finset (Finset V)) :=
  ((Finset.univ : Finset V).powersetCard k).filter (fun p => ∃ e ∈ H, p ⊆ e)
theorem card_peelable_le {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (H : Finset (Finset V)) :
    (H.filter fun e => ∃ p ∈ e.powersetCard k,
      (H.filter fun e' => p ⊆ e').card = 1).card ≤ (shadow k H).card := by
  classical
  set U := H.filter fun e => ∃ p ∈ e.powersetCard k,
    (H.filter fun e' => p ⊆ e').card = 1 with hU
  let f : Finset V → Finset V := fun e =>
    if h : ∃ p ∈ e.powersetCard k, (H.filter fun e' => p ⊆ e').card = 1 then h.choose else ∅
  have hf : ∀ e ∈ U, f e ∈ e.powersetCard k ∧ (H.filter fun e' => f e ⊆ e').card = 1 := by
    intro e he
    have h := (Finset.mem_filter.1 he).2
    simp only [f, dif_pos h]
    exact h.choose_spec
  have hmaps : ∀ e ∈ U, f e ∈ shadow k H := by
    intro e he
    have h1 := Finset.mem_powersetCard.1 (hf e he).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h1.2⟩, e, (Finset.mem_filter.mp he).1, h1.1⟩
  have hinj : Set.InjOn f U := by
    intro e₁ he₁ e₂ he₂ heq
    have he₁' : e₁ ∈ U := he₁
    have he₂' : e₂ ∈ U := he₂
    obtain ⟨hp₁, hc₁⟩ := hf e₁ he₁'
    obtain ⟨hp₂, -⟩ := hf e₂ he₂'
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc₁
    have m₁ : e₁ ∈ H.filter fun e' => f e₁ ⊆ e' :=
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 he₁').1, (Finset.mem_powersetCard.1 hp₁).1⟩
    have m₂ : e₂ ∈ H.filter fun e' => f e₁ ⊆ e' := by
      refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 he₂').1, ?_⟩
      rw [heq]
      exact (Finset.mem_powersetCard.1 hp₂).1
    rw [ha, Finset.mem_singleton] at m₁ m₂
    rw [m₁, m₂]
  exact Finset.card_le_card_of_injOn f hmaps hinj

/-- Theorem B: every family has at most `C(n, k)` edges outside its 2-core. -/
theorem card_le_shadow_add_core {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (H : Finset (Finset V)) :
    H.card ≤ (shadow k H).card + (H.filter fun e => ∀ p ∈ e.powersetCard k,
      2 ≤ (H.filter fun e' => p ⊆ e').card).card := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := H) (fun e => ∃ p ∈ e.powersetCard k, (H.filter fun e' => p ⊆ e').card = 1)
  have hneg : (H.filter fun e => ¬ ∃ p ∈ e.powersetCard k,
      (H.filter fun e' => p ⊆ e').card = 1) ⊆
      H.filter fun e => ∀ p ∈ e.powersetCard k, 2 ≤ (H.filter fun e' => p ⊆ e').card := by
    intro e he
    rw [Finset.mem_filter] at he ⊢
    refine ⟨he.1, fun p hp => ?_⟩
    have hne : (H.filter fun e' => p ⊆ e').card ≠ 1 := fun h1 => he.2 ⟨p, hp, h1⟩
    have hpos : 0 < (H.filter fun e' => p ⊆ e').card :=
      Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he.1, (Finset.mem_powersetCard.1 hp).1⟩⟩
    omega
  have h1 := card_peelable_le k H
  have h2 := Finset.card_le_card hneg
  omega

private theorem mapped_free {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) {H : Finset (Finset V)} (h : ¬H.HasRepeatedDisjointUnion) :
    ¬(H.map (Finset.mapEmbedding f).toEmbedding).HasRepeatedDisjointUnion := by
  classical
  rintro ⟨a, ha, b, hb, c, hc, d, hd, hs⟩
  rcases Finset.mem_map.mp ha with ⟨a, ha0, rfl⟩
  rcases Finset.mem_map.mp hb with ⟨b, hb0, rfl⟩
  rcases Finset.mem_map.mp hc with ⟨c, hc0, rfl⟩
  rcases Finset.mem_map.mp hd with ⟨d, hd0, rfl⟩
  apply h
  refine ⟨a, ha0, b, hb0, c, hc0, d, hd0, ?_⟩
  simpa only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.disjoint_map,
    ← Finset.map_union, ne_eq, Finset.map_inj] using hs

theorem not_H1 : ¬ OMA.R_Erdos643_erdos_643_parts_ii_R4.H1 := by
  classical
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h (1/200) (by norm_num))
  obtain ⟨q, hqN, hq⟩ := Nat.exists_infinite_primes (max 12 N)
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨hcard, H, hu, hf, hE, hS⟩ := prime_field_family q (by omega)
  let f := (Fintype.equivFinOfCardEq hcard).toEmbedding
  have hb := hN (12*q) (by omega) (H.map (Finset.mapEmbedding f).toEmbedding)
    (by simpa [Finset.forall_mem_map, f] using hu) (mapped_free f hf)
  simp only [Finset.filter_map, Finset.card_map, Function.comp_def, RelEmbedding.coe_toEmbedding,
     Finset.mapEmbedding_apply, Finset.powersetCard_map, Finset.forall_mem_map, Finset.map_subset_map] at hb
  have hLo := card_le_shadow_add_core 2 H
  change (shadow 2 H).card = 30*q^2 at hS
  rw [hE, hS] at hLo
  have hLow : q^2 ≤ (H.filter fun e => ∀ p ∈ e.powersetCard 2,
      2 ≤ (H.filter fun e' => p ⊆ e').card).card := by omega
  have hupper : (12*q).choose 2 ≤ (12*q)^2 := Nat.choose_le_pow _ _
  have hr : ((12*q).choose 2 : ℝ) ≤ ((12*q)^2 : ℕ) := by exact_mod_cast hupper
  have hrl := (Nat.cast_le (α := ℝ)).mpr hLow
  push_cast at hr hrl
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq.pos
  nlinarith [sq_pos_of_pos hq0]
#print axioms not_H1
end
end CoreObstruction
