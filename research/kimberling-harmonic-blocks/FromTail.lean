import ModeFilter
import Backward
/-! STATUS: PARTIAL. Propagate the constrained two-sided model back to the first three terms. -/
namespace HarmonicSpectral
open Filter Topology HarmonicBlocks

private lemma late_int {P : ℤ → Prop} (h : ∀ᶠ n : ℕ in atTop, P ((n:ℤ)+1)) :
    ∀ᶠ k : ℤ in atTop, P k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  apply eventually_atTop.mpr
  refine ⟨(N:ℤ)+1,fun k hk => ?_⟩
  have he : ((k-1).toNat:ℤ)+1=k := by omega
  rw [← he]
  exact hN _ (by omega)

private lemma decay (R L : ℝ) (hL : 1 < L) :
    Tendsto (fun k : ℤ => R*(L⁻¹)^k) atTop (𝓝 0) := by
  have hp : 0 < L := by linarith
  have h0 : 0 < L⁻¹ := inv_pos.mpr hp
  have h1 : L⁻¹ < 1 := (inv_lt_one₀ hp).mpr hL
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp (tendsto_add_atTop_nat 1)
  have hn : Tendsto (fun n : ℕ => R*(L⁻¹)^((n:ℤ)+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,←Nat.cast_add_one,zpow_natCast,mul_zero] using ht.const_mul R
  intro U hU
  exact late_int (hn hU)

theorem continuation_of_expansion {a : ℕ → ℕ} {c : ℕ} {L : ℝ} (hL : 27/10 ≤ L)
    (s : ℕ → ℝ) (hs : ∀ n, s n = center (a (n+1)+c))
    (hD : ∀ n, -(1/4) ≤ delta L s n ∧ delta L s n ≤ 5/4)
    (hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, -ε ≤ delta L s n ∧ delta L s n ≤ 1+ε)
    {N : ℕ} (t : ℤ → ℤ) (b d : ℂ) (T : Finset ℂ) (f : ℂ → ℂ)
    (hu : ∀ z ∈ T, ‖z‖=1) (hagree : ∀ n ≥ N, t (n:ℤ) = (a n:ℤ))
    (hex : ∀ k : ℤ, (t k:ℂ) = b*(L:ℂ)^k + d*((L:ℂ)⁻¹)^k + unitSum T f k) :
    Continuation a c L := by
  let t' (k : ℤ) : ℝ := (t k:ℝ)+((c:ℝ)+1/2)
  let tn (n : ℕ) := t' ((n:ℤ)+1)
  have hpos : 0 < L := by linarith
  obtain ⟨R,B,g,hfilter⟩ := modes_filtered (by linarith : 1<L) ((c:ℝ)+1/2) b d T f hu hex
  let e (k : ℤ) := R*(L⁻¹)^k
  let v (k : ℤ) := B+(unitSum T g k).re
  have hr (k : ℤ) : e k = L*e (k+1) := by
    dsimp [e]
    rw [zpow_add₀ (inv_ne_zero hpos.ne'),zpow_one]; field_simp
  have hde (k : ℤ) : dz L t' k = e k + v k := by
    dsimp [t',e,v]; rw [hfilter k]; ring
  have heq (n : ℕ) (hn : N ≤ n) : tn n = s n := by
    dsimp [tn,t']
    rw [←Nat.cast_add_one,hagree (n+1) (by omega),hs]
    simp [center]; ring
  have hdz (n : ℕ) : delta L tn n = dz L t' ((n:ℤ)+1) := by
    unfold delta dz tn
    simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    have e2 : (n:ℤ)+2+1 = n+1+2 := by omega
    rw [e2]
  have hvt : ∀ k, 0 ≤ v k ∧ v k ≤ 1 := by
    apply unit_sum_bounds T g hu B e (decay R L (by linarith))
    intro ε hε
    apply late_int
    filter_upwards [hE ε hε,eventually_ge_atTop N] with n hn hN
    have hds : delta L tn n = delta L s n := by
      unfold delta; rw [heq n hN,heq (n+1) (by omega),heq (n+2) (by omega)]
    rw [←hds,hdz,hde] at hn
    change -ε ≤ v _+e _ ∧ v _+e _ ≤ 1+ε
    simpa [add_comm] using hn
  have hgap (n : ℕ) : ∃ z : ℤ, tn n - s n = z := by
    refine ⟨t ((n:ℤ)+1) - (a (n+1):ℤ),?_⟩
    rw [hs]; dsimp [tn,t',center]; push_cast; ring
  have hfull := extend_backwards L hL s tn (fun n => e ((n:ℤ)+1)) (fun n => v ((n:ℤ)+1))
    hD (fun n => (hdz n).trans (hde _)) (fun n => by simpa using hr ((n:ℤ)+1))
    (fun n => hvt _) hgap N heq
  refine ⟨t',?_,?_,?_⟩
  · intro k
    refine ⟨t k + (c:ℤ),?_⟩
    dsimp [t']; push_cast; ring
  · intro i hi _
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
    simpa [tn] using (hfull n).trans (hs n)
  · intro k
    have h0 := hvt k
    have h1 := hvt (k+1)
    have hnew (k : ℤ) : 0 ≤ dz L t' k - e k ∧ dz L t' k - e k ≤ 1 := by
      rw [hde]; simpa using hvt k
    have hj := hnew (k+1)
    simp only [dz,show k+1+2 = k+3 by omega,show k+1+1 = k+2 by omega] at hj
    exact stencil_necessary hpos.le (hr k) (hnew k) hj

end HarmonicSpectral
#print axioms HarmonicSpectral.continuation_of_expansion
