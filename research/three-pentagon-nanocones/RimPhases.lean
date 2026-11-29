import MarkedRotation
/-! STATUS: PARTIAL. Actual rim-dart positions for marked rotation-fixed
three-pentagon nanocones. Counts the unsigned side period before shell removal.
-/
namespace NanoconeRimPhases
open OMA.S_oeis_a197988 ConeCount.Symmetric NanoconeRotation NanoconeMarkedRotation Equiv

private theorem outside_cycle (M : MapData) : (face M).IsCycleOn (outside M) := by
  let f := face M
  have mem (u) : u∈outside M ↔ f.SameCycle M.root u := by simp [outside,orbit,f]
  refine ⟨⟨fun _ H => (mem _).2 ((mem _).1 H).apply_right,f.injective.injOn,?_⟩,
    fun _ Hu _ Hv => ((mem _).1 Hu).symm.trans ((mem _).1 Hv)⟩
  intro y hy
  exact ⟨f.symm y,(mem _).2 ((mem _).1 hy).symm_apply_right,f.apply_symm_apply y⟩

/-- An arbitrary positive symmetry of order three translates *every* exterior
dart by the same one or two sides of the boundary degree word. -/
theorem shift_on_entire_rim {n} (hn : 0<n) {M : MapData} (hp : IsPatch (boundary n) M)
    {h : Perm (Fin M.size)} (cf : Commute h M.flip) (ct : Commute h M.turn)
    (ord : h^3=1) (ne : h≠1) :
    ∃ t : ℕ, (t=1 ∨ t=2) ∧ ∀ d∈outside M, h d = ((face M)^((2*n+1)*t)) d := by
  let f := face M
  let x := M.root
  have mem : x∈outside M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Perm.SameCycle.rfl⟩
  have cy := outside_cycle M
  have co := preserves_outside hn hp cf ct
  have comm : Commute h f := ct.mul_right cf
  obtain ⟨k,hk,eqn⟩ := cy.exists_pow_eq mem (co ▸ Finset.mem_image_of_mem h mem)
  change (f^k) x = h x at eqn
  have shift (d) (hd : d ∈ outside M) : (f^k) d = h d := by
    obtain ⟨j,-,hj⟩ := cy.exists_pow_eq mem hd
    rw [←hj]
    exact (DFunLike.congr_fun ((Commute.refl f).pow_pow k j).eq x).trans
      ((congrArg (f^j) eqn).trans (DFunLike.congr_fun (comm.pow_right j).eq x).symm)
  have step (i : ℕ) : (h^i) x = (f^(k*i)) x := by
    induction i with
    | zero => simp
    | succ i ih =>
      have lift : h ((f^(k*i)) x) = (f^(k*i)) (h x) := DFunLike.congr_fun (comm.pow_right (k*i)).eq x
      rw [pow_succ',Perm.mul_apply,ih,lift,←eqn,
        Nat.mul_succ,pow_add]
      rfl
  have divs := (cy.pow_apply_eq mem).mp (show (f^(k*3)) x = x from (step 3).symm.trans (by rw [ord]; rfl))
  rw [outside_length hp] at hk divs
  have pos : k≠0 := by
    intro H
    exact ne (dart_faithful hp cf ct (by simpa [H] using eqn.symm))
  have div : 2*n+1∣k := by
    rw [mul_comm k] at divs
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) divs
  obtain ⟨t,ht⟩ := div
  refine ⟨t,?_,fun d hd => ht ▸ (shift d hd).symm⟩
  have lt : t<3 := by
    by_contra! H
    have := Nat.mul_le_mul_left (2*n+1) H
    rw [ht] at hk
    omega
  have nonzero : t≠0 := fun e => pos (by simpa [e] using ht)
  omega

/-- The physical class has a single angular sense and period simultaneously
on all three sides. -/
theorem fixed_shift {n} (hn : 0<n) {g : Perm (Fin 3)} (rot : g*g≠1) (v : fixed n g) :
    ∃ h : Perm (Fin v.1.out.val.size), Commute h v.1.out.val.flip ∧
      Commute h v.1.out.val.turn ∧ h^3=1 ∧ h≠1 ∧
      ∃ t : ℕ, (t=1 ∨ t=2) ∧ ∀ d∈outside v.1.out.val,
        h d = ((face v.1.out.val)^((2*n+1)*t)) d := by
  obtain ⟨h,cf,ct,ord,ne⟩ := fixed_class_lift hn rot v
  exact ⟨h,cf,ct,ord,ne,shift_on_entire_rim hn v.1.out.property cf ct ord ne⟩

end NanoconeRimPhases
#print axioms NanoconeRimPhases.fixed_shift
