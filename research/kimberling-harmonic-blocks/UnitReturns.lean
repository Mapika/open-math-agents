import Mathlib
/-! STATUS: PARTIAL. Compact torus recurrence for the unit modes in Boyd's backward test. -/
namespace HarmonicSpectral
open Filter Topology

/-- The same unbounded times return all coordinates of a finite torus near one. -/
theorem torus_return {ι : Type*} [Fintype ι] (p : ι → Circle) :
    ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧
      ∀ i, Tendsto (fun k => (p i)^d k) atTop (𝓝 1) := by
  obtain ⟨y,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq (fun n : ℕ => fun i => (p i)^n)
  let d (k : ℕ) := φ (k+k)-φ k
  have hd (k : ℕ) : k ≤ d k := by have := hφ.add_le_nat k k; dsimp [d]; omega
  refine ⟨d,tendsto_atTop_mono hd tendsto_id,?_⟩
  intro i
  have hi := tendsto_pi_nhds.mp ht i
  have h2 : Tendsto (fun k : ℕ => k+k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right k k) tendsto_id
  have hz := (hi.comp h2).mul hi.inv
  simpa [d,pow_sub _ (hφ.monotone (Nat.le_add_right _ _)),Function.comp_def] using hz

noncomputable def unitSum (T : Finset ℂ) (f : ℂ → ℂ) (j : ℤ) : ℂ := ∑ z ∈ T, f z*z^j

/-- Every two-sided mode value is a subsequential limit at arbitrarily late times. -/
theorem unit_sum_return (T : Finset ℂ) (f : ℂ → ℂ) (hu : ∀ z ∈ T, ‖z‖ = 1) (j : ℤ) :
    ∃ m : ℕ → ℤ, Tendsto m atTop atTop ∧
      Tendsto (fun k => unitSum T f (m k)) atTop (𝓝 (unitSum T f j)) := by
  classical
  let p (i : T) : Circle := ⟨i.1,by change dist i.1 0 = 1; simpa using hu i.1 i.2⟩
  obtain ⟨d,hd,hp⟩ := torus_return p
  let m (k : ℕ) := j+(d k:ℤ)
  refine ⟨m,tendsto_atTop_add_const_left _ j (tendsto_natCast_atTop_atTop.comp hd),?_⟩
  apply tendsto_finsetSum
  intro z hz
  have hc := (continuous_subtype_val.tendsto (1:Circle)).comp (hp ⟨z,hz⟩)
  change Tendsto (fun k => ((p ⟨z,hz⟩ ^ d k : Circle) : ℂ)) atTop (𝓝 (1:ℂ)) at hc
  have hh : Tendsto (fun k => z^(d k)) atTop (𝓝 (1:ℂ)) := by
    exact hc.congr' (Filter.Eventually.of_forall fun k => Circle.coe_pow (p ⟨z,hz⟩) (d k))
  have hn : z ≠ 0 := by intro h; simpa [h] using hu z hz
  have hm := hh.const_mul (f z*z^j)
  simpa [m,zpow_add₀ hn,mul_assoc] using hm

/-- If an error decays at +infinity, asymptotic real bounds constrain every unit-mode value,
including negative integer times. -/
theorem unit_sum_bounds (T : Finset ℂ) (f : ℂ → ℂ) (hu : ∀ z ∈ T, ‖z‖ = 1)
    (bias : ℝ) (e : ℤ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      -ε ≤ bias+(unitSum T f k).re+e k ∧ bias+(unitSum T f k).re+e k ≤ 1+ε)
    (j : ℤ) : 0 ≤ bias+(unitSum T f j).re ∧ bias+(unitSum T f j).re ≤ 1 := by
  obtain ⟨m,hm,hr⟩ := unit_sum_return T f hu j
  have hh : Tendsto (fun n => bias+(unitSum T f (m n)).re+e (m n)) atTop
      (𝓝 (bias+(unitSum T f j).re)) := by
    simpa [Function.comp_def] using ((Complex.continuous_re.continuousAt.tendsto.comp hr).const_add bias).add (he.comp hm)
  have hb (ε : ℝ) (hε : 0 < ε) : -ε ≤ bias+(unitSum T f j).re ∧ bias+(unitSum T f j).re ≤ 1+ε := by
    have ht := hm.eventually (h ε hε)
    exact ⟨ge_of_tendsto hh (ht.mono fun _ hv => hv.1),le_of_tendsto hh (ht.mono fun _ hv => hv.2)⟩
  constructor
  · by_contra! hn
    have h' := (hb (-(bias+(unitSum T f j).re)/2) (by linarith)).1
    linarith
  · by_contra! hn
    have h' := (hb ((bias+(unitSum T f j).re-1)/2) (by linarith)).2
    linarith

end HarmonicSpectral
#print axioms HarmonicSpectral.unit_sum_bounds
