import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3
import Mathlib

/-!
Step Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H2
Credit: @Mapika

Statement: for a graph `G` on `n` vertices with a proper `q`-colouring (`q ≥ 2`),
`(q - 1) n ≤ C(q,2) (n - τ(G)) + b`, where `τ` is the clique transversal number and `b`
the number of bare edges (edges in no triangle).

Kind of result: a routine counting lemma (the free-set bound summed over colour pairs, as
described in the reduction). Proof: for colour classes `i, j`, the set of vertices outside
`C_i ∪ C_j`, together with one endpoint of each bare edge between them, meets every maximal
clique with at least two vertices (such a clique inside `C_i ∪ C_j` is a single edge, and
maximality makes it bare). Hence `|C_i| + |C_j| + τ ≤ n + b_ij`; summing over ordered pairs of
distinct colours gives the claim.
-/

open Finset SimpleGraph
open scoped Classical

namespace Hunt4E151

theorem tau_le {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n))
    (hT : G.IsCliqueTransversal T) : G.cliqueTransversalNumber ≤ T.card :=
  Nat.sInf_le ⟨T, hT, rfl⟩

theorem tau_le_n {n : ℕ} (G : SimpleGraph (Fin n)) : G.cliqueTransversalNumber ≤ n := by
  have h := tau_le G univ (by
    intro s hs
    obtain ⟨v, hv⟩ : s.Nonempty := by
      rw [← Finset.card_pos]; have := hs.2; omega
    exact ⟨v, hv, mem_univ v⟩)
  simpa using h

/-- The pair bound. -/
theorem pair_bound {n q : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin q)
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (B : Finset (Fin n × Fin n))
    (hB : ∀ e, e ∈ B ↔ (e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ ¬ ∃ z, G.Adj e.1 z ∧ G.Adj e.2 z))
    (i j : Fin q) :
    (univ.filter (fun v => c v = i ∨ c v = j)).card + G.cliqueTransversalNumber ≤
      n + (B.filter (fun e => (c e.1 = i ∧ c e.2 = j) ∨ (c e.1 = j ∧ c e.2 = i))).card := by
  set S := univ.filter (fun v => c v = i ∨ c v = j) with hS
  set Bij := B.filter (fun e => (c e.1 = i ∧ c e.2 = j) ∨ (c e.1 = j ∧ c e.2 = i)) with hBij
  set T := Sᶜ ∪ Bij.image Prod.fst with hT
  have hTcard : T.card ≤ (n - S.card) + Bij.card := by
    calc T.card ≤ Sᶜ.card + (Bij.image Prod.fst).card := card_union_le _ _
      _ ≤ Sᶜ.card + Bij.card := Nat.add_le_add_left card_image_le _
      _ = (n - S.card) + Bij.card := by rw [card_compl, Fintype.card_fin]
  have hSn : S.card ≤ n := by
    have := card_le_univ S; simpa using this
  have htrans : G.IsCliqueTransversal T := by
    intro s hs
    by_cases hout : ∃ v ∈ s, v ∉ S
    · obtain ⟨v, hv, hvS⟩ := hout
      exact ⟨v, hv, mem_union_left _ (mem_compl.mpr hvS)⟩
    push Not at hout
    have hcl : G.IsClique (s : Set (Fin n)) := hs.1.prop
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (show 1 < s.card by have := hs.2; omega)
    have hadj : G.Adj u v := hcl hu hv huv
    have hcuv : c u ≠ c v := hc u v hadj
    have hcol : ∀ w ∈ s, c w = i ∨ c w = j := by
      intro w hw
      have := hout w hw
      rw [hS, mem_filter] at this
      exact this.2
    have hsub : ∀ w ∈ s, w = u ∨ w = v := by
      intro w hw
      by_contra hne
      push Not at hne
      have h1 : c w ≠ c u := hc w u (hcl hw hu hne.1)
      have h2 : c w ≠ c v := hc w v (hcl hw hv hne.2)
      rcases hcol w hw with hw' | hw' <;> rcases hcol u hu with hu' | hu' <;>
        rcases hcol v hv with hv' | hv' <;> simp_all
    have hbare : ¬ ∃ z, G.Adj u z ∧ G.Adj v z := by
      rintro ⟨z, hz1, hz2⟩
      have hcl2 : G.IsClique ((insert z s : Finset (Fin n)) : Set (Fin n)) := by
        rw [coe_insert, isClique_insert]
        refine ⟨hcl, ?_⟩
        intro w hw _
        rcases hsub w hw with rfl | rfl
        · exact hz1.symm
        · exact hz2.symm
      have hzs : insert z s ⊆ s := hs.1.2 hcl2 (subset_insert z s)
      have hz : z ∈ s := hzs (mem_insert_self z s)
      rcases hsub z hz with rfl | rfl
      · exact G.irrefl hz1
      · exact G.irrefl hz2
    have hpair : (c u = i ∧ c v = j) ∨ (c u = j ∧ c v = i) := by
      rcases hcol u hu with hu' | hu' <;> rcases hcol v hv with hv' | hv'
      · exact absurd (hu'.trans hv'.symm) hcuv
      · exact Or.inl ⟨hu', hv'⟩
      · exact Or.inr ⟨hu', hv'⟩
      · exact absurd (hu'.trans hv'.symm) hcuv
    rcases lt_or_gt_of_ne huv with hlt | hlt
    · refine ⟨u, hu, mem_union_right _ ?_⟩
      refine mem_image.mpr ⟨(u, v), ?_, rfl⟩
      rw [hBij, mem_filter, hB]
      exact ⟨⟨hlt, hadj, hbare⟩, hpair⟩
    · refine ⟨v, hv, mem_union_right _ ?_⟩
      refine mem_image.mpr ⟨(v, u), ?_, rfl⟩
      rw [hBij, mem_filter, hB]
      refine ⟨⟨hlt, hadj.symm, ?_⟩, ?_⟩
      · rintro ⟨z, hz1, hz2⟩; exact hbare ⟨z, hz2, hz1⟩
      · rcases hpair with h | h
        · exact Or.inr ⟨h.2, h.1⟩
        · exact Or.inl ⟨h.2, h.1⟩
  have := tau_le G T htrans
  omega

/-- Sum of `g p` over ordered pairs of distinct elements, via the diagonal. -/
theorem sum_offDiag_aux {q : ℕ} (g : Fin q × Fin q → ℕ) :
    ∑ p ∈ (univ : Finset (Fin q × Fin q)), g p =
      ∑ i, g (i, i) + ∑ p ∈ (univ : Finset (Fin q)).offDiag, g p := by
  have h3 := sum_union (disjoint_diag_offDiag (s := (univ : Finset (Fin q)))) (f := g)
  rw [diag_union_offDiag, univ_product_univ] at h3
  rw [h3]
  congr 1
  rw [Finset.diag, sum_map]
  rfl

theorem sum_offDiag_fst {q : ℕ} (f : Fin q → ℕ) :
    ∑ p ∈ (univ : Finset (Fin q)).offDiag, f p.1 = (q - 1) * ∑ i, f i := by
  have h3 := sum_offDiag_aux (fun p : Fin q × Fin q => f p.1)
  have h1 : ∑ p ∈ (univ : Finset (Fin q × Fin q)), f p.1 = q * ∑ i, f i := by
    rw [← univ_product_univ, sum_product]; simp [Finset.mul_sum]
  rw [h1] at h3
  simp only at h3
  set X := ∑ i, f i with hX
  rcases Nat.eq_zero_or_pos q with h0 | hq
  · subst h0; simp
  · have hq1 : q = (q - 1) + 1 := by omega
    have : q * X = X + (q - 1) * X := by
      calc q * X = ((q - 1) + 1) * X := by rw [← hq1]
        _ = X + (q - 1) * X := by ring
    omega

theorem sum_offDiag_snd {q : ℕ} (f : Fin q → ℕ) :
    ∑ p ∈ (univ : Finset (Fin q)).offDiag, f p.2 = (q - 1) * ∑ i, f i := by
  have h3 := sum_offDiag_aux (fun p : Fin q × Fin q => f p.2)
  have h1 : ∑ p ∈ (univ : Finset (Fin q × Fin q)), f p.2 = q * ∑ i, f i := by
    rw [← univ_product_univ, sum_product]; simp
  rw [h1] at h3
  simp only at h3
  set X := ∑ i, f i with hX
  rcases Nat.eq_zero_or_pos q with h0 | hq
  · subst h0; simp
  · have hq1 : q = (q - 1) + 1 := by omega
    have : q * X = X + (q - 1) * X := by
      calc q * X = ((q - 1) + 1) * X := by rw [← hq1]
        _ = X + (q - 1) * X := by ring
    omega

theorem main_count {n q : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin q)
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (B : Finset (Fin n × Fin n))
    (hB : ∀ e, e ∈ B ↔ (e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ ¬ ∃ z, G.Adj e.1 z ∧ G.Adj e.2 z)) :
    2 * ((q - 1) * n) + (q * q - q) * G.cliqueTransversalNumber ≤
      (q * q - q) * n + 2 * B.card := by
  set τ := G.cliqueTransversalNumber
  let C : Fin q → ℕ := fun i => (univ.filter (fun v => c v = i)).card
  let Bp : Fin q × Fin q → ℕ := fun p =>
    (B.filter (fun e => (c e.1 = p.1 ∧ c e.2 = p.2) ∨ (c e.1 = p.2 ∧ c e.2 = p.1))).card
  have hCsum : ∑ i, C i = n := by
    have := (card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ) (by simp)).symm
    simpa [C] using this
  have hpair : ∀ p ∈ (univ : Finset (Fin q)).offDiag, C p.1 + C p.2 + τ ≤ n + Bp p := by
    intro p hp
    have hne : p.1 ≠ p.2 := (mem_offDiag.mp hp).2.2
    have h := pair_bound G c hc B hB p.1 p.2
    have hsplit : (univ.filter (fun v => c v = p.1 ∨ c v = p.2)).card = C p.1 + C p.2 := by
      rw [filter_or, card_union_of_disjoint]
      rw [disjoint_filter]
      intro x _ h1 h2; exact hne (h1.symm.trans h2)
    rw [hsplit] at h
    exact h
  have hsum := sum_le_sum hpair
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_offDiag_fst C, sum_offDiag_snd C,
    hCsum, sum_const, sum_const, offDiag_card, card_univ, Fintype.card_fin, smul_eq_mul,
    smul_eq_mul] at hsum
  have hBp : ∑ p ∈ (univ : Finset (Fin q)).offDiag, Bp p ≤ 2 * B.card := by
    calc ∑ p ∈ (univ : Finset (Fin q)).offDiag, Bp p
        ≤ ∑ p ∈ (univ : Finset (Fin q × Fin q)), Bp p :=
          sum_le_sum_of_subset (subset_univ _)
      _ = ∑ e ∈ B, (univ.filter (fun p : Fin q × Fin q =>
            (c e.1 = p.1 ∧ c e.2 = p.2) ∨ (c e.1 = p.2 ∧ c e.2 = p.1))).card := by
          simp only [Bp, card_filter]
          rw [sum_comm]
      _ ≤ ∑ e ∈ B, 2 := by
          refine sum_le_sum (fun e _ => ?_)
          calc (univ.filter (fun p : Fin q × Fin q =>
                (c e.1 = p.1 ∧ c e.2 = p.2) ∨ (c e.1 = p.2 ∧ c e.2 = p.1))).card
              ≤ ({(c e.1, c e.2), (c e.2, c e.1)} : Finset (Fin q × Fin q)).card := by
                refine card_le_card (fun p hp => ?_)
                rw [mem_filter] at hp
                rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · simp [Prod.ext_iff, h1, h2]
                · simp [Prod.ext_iff, h1, h2]
            _ ≤ 2 := card_le_two
      _ = 2 * B.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have e1 : (q - 1) * n + (q - 1) * n = 2 * ((q - 1) * n) := by ring
  omega

theorem solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3.H2 := by
  intro n G b q hq hcol
  obtain ⟨Col⟩ := hcol
  set τ := G.cliqueTransversalNumber with hτ
  have hmain := main_count G (fun v => Col v) (fun u v h => Col.valid h)
    (univ.filter (fun e : Fin n × Fin n =>
      e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ ¬ ∃ z, G.Adj e.1 z ∧ G.Adj e.2 z))
    (fun e => by simp)
  change 2 * ((q - 1) * n) + (q * q - q) * τ ≤ (q * q - q) * n + 2 * b at hmain
  have htn : τ ≤ n := tau_le_n G
  have hD : q * q - q = 2 * q.choose 2 := by
    rw [Nat.choose_two_right]
    have he : 2 ∣ q * (q - 1) := (Nat.even_mul_pred_self q).two_dvd
    rw [Nat.mul_div_cancel' he, Nat.mul_sub_one]
  rw [hD] at hmain
  have h2 : (q - 1) * n + q.choose 2 * τ ≤ q.choose 2 * n + b := by
    have : 2 * ((q - 1) * n + q.choose 2 * τ) ≤ 2 * (q.choose 2 * n + b) := by
      calc 2 * ((q - 1) * n + q.choose 2 * τ)
          = 2 * ((q - 1) * n) + 2 * q.choose 2 * τ := by ring
        _ ≤ 2 * q.choose 2 * n + 2 * b := hmain
        _ = 2 * (q.choose 2 * n + b) := by ring
    omega
  have h3 : q.choose 2 * τ ≤ q.choose 2 * n := Nat.mul_le_mul_left _ htn
  rw [Nat.mul_sub]
  omega

end Hunt4E151

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3.H2 :=
  Hunt4E151.solution
