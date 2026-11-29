import BiExtension

namespace HarmonicSpectral
open Polynomial

/-- Under the reciprocal conjugacy alternative an integral recurrent tail has a
two-sided integer extension with simple geometric modes. The index of the
extension is the original sequence index. -/
theorem two_sided {a : ℕ → ℤ} {m M : ℕ} (c : Fin m → ℚ)
    (hr : ∀ n ≥ M, (a (n+m):ℚ) = ∑ j : Fin m, c j * a (n+j))
    {A L : ℂ} {K : ℝ} (hA : A ≠ 0) (hL : 1 < ‖L‖)
    (err : ∀ n : ℕ, ‖(a n:ℂ) - A*L^n‖ ≤ K)
    (hrc : IsConjRoot ℚ L L⁻¹)
    (pair : ∀ z : ℂ, IsConjRoot ℚ L z → z ≠ L → z ≠ L⁻¹ → ‖z‖ = 1) :
    ∃ N ≥ M, ∃ t : ℤ → ℤ, ∃ b d : ℂ, ∃ U : Finset ℂ, ∃ f : ℂ → ℂ,
      (∀ z ∈ U, ‖z‖ = 1) ∧ (∀ n ≥ N, t (n:ℤ) = a n) ∧
      ∀ k : ℤ, (t k:ℂ)= b*L^k + d*(L⁻¹)^k + ∑ z ∈ U, f z * z^k := by
  classical
  obtain ⟨p,hm,hp⟩ := integral_tail c a hr
  obtain ⟨N,hN,q,hq⟩ := choose_tail hm hp
  have ann := fun n (hn : N ≤ n) => hp n (hN.trans hn)
  have h0 : L ≠ 0 := by intro he; norm_num [he] at hL
  have hneq : L ≠ L⁻¹ := by
    intro he
    have h' := congrArg norm he
    rw [norm_inv] at h'
    have ho : ‖L‖⁻¹ < 1 := (inv_lt_one₀ (norm_pos_iff.mpr h0)).mpr hL
    linarith
  have hA' : A*L^N ≠ 0 := mul_ne_zero hA (pow_ne_zero _ h0)
  have err' (n : ℕ) : ‖suffix a N n - A*L^N*L^n‖ ≤ K := by
    simpa [suffix,pow_add,mul_assoc] using err (N+n)
  let Q := q.map (algebraMap ℚ ℂ)
  have hnod : Q.roots.Nodup := hq.nodup hm ann hA' hL err' hrc pair
  have hroot : Q.eval L = 0 := leading_root hA' hL err' hq.kills
  have hroot' : Q.eval L⁻¹ = 0 := by
    have he : aeval L q = 0 := by simpa [Q,eval_map,aeval_def] using hroot
    obtain ⟨g,hg⟩ := minpoly.dvd ℚ L he
    have he' : aeval L⁻¹ q = 0 := by rw [hg,map_mul,hrc.aeval_eq_zero,zero_mul]
    simpa [Q,eval_map,aeval_def] using he'
  have units (z : ℂ) (hz : Q.eval z = 0) := hq.only_reciprocal_inside hm ann hA' hL err' pair hz
  obtain ⟨l,hl,hlq⟩ := hq.integer_model hm ann
  have hQ : Q = l.map (Int.castRingHom ℂ) := by
    dsimp [Q]
    rw [← hlq, Polynomial.map_map, show (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ from Subsingleton.elim _ _]
  have hc := constant_pm_one l hl (hQ ▸ hnod) hL (hQ ▸ hroot) (hQ ▸ hroot') (hQ ▸ units)
  let T := Q.roots.toFinset
  have hmem (z : ℂ) : z ∈ T ↔ Q.eval z = 0 := by
    simp [T,mem_roots (hq.monic.map (algebraMap ℚ ℂ)).ne_zero,IsRoot,Q]
  have hz0 (z : ℂ) (hz : z ∈ T) : z ≠ 0 := by
    rintro rfl
    exact hq.zero_not_root ((hmem _).mp hz)
  obtain ⟨g,hg⟩ := expand_roots Q (hq.monic.map _) hnod (suffix a N) hq.kills
  let S (k : ℤ) := ∑ z ∈ T, g z*z^k
  have hs (n : ℕ) : S (n:ℤ) = (a (N+n):ℂ) := by
    simpa [S,T,suffix] using (hg n).symm
  have hi := integer_past l hc S
    (geometric_recurrence l T g (fun z hz => ⟨hz0 z hz,hQ ▸ (hmem z).mp hz⟩))
    (fun n => ⟨a (N+n),hs n⟩)
  choose b hb using hi
  let f (z : ℂ) := g z*z^(-(N:ℤ))
  have hexp (k : ℤ) : S (k-(N:ℤ)) = ∑ z ∈ T, f z*z^k := by
    apply Finset.sum_congr rfl
    intro z hz
    dsimp [f]
    rw [show k-(N:ℤ) = -(N:ℤ)+k by omega,zpow_add₀ (hz0 z hz),mul_assoc]
  have hlmem := (hmem L).mpr hroot
  have himem : L⁻¹ ∈ T.erase L := Finset.mem_erase.mpr ⟨Ne.symm hneq, (hmem _).mpr hroot'⟩
  refine ⟨N,hN,fun k => b (k-(N:ℤ)),f L,f L⁻¹,(T.erase L).erase L⁻¹,f,?_,?_,?_⟩
  · intro z hz
    obtain ⟨hzi,hzl,hzt⟩ := by simpa [Finset.mem_erase,and_assoc] using hz
    exact units z ((hmem z).mp hzt) hzl hzi
  · intro n hn
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
    have h := (hb (d:ℤ)).symm.trans (hs d)
    apply Int.cast_injective (α:=ℂ)
    simpa using h
  · intro k
    rw [← hb, hexp, ← Finset.add_sum_erase _ _ hlmem, ← Finset.add_sum_erase _ _ himem,add_assoc]

end HarmonicSpectral
