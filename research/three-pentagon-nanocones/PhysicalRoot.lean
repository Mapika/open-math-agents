import NearMirror
namespace MirrorIsomorphism
open OMA.S_oeis_a198014 Equiv
open scoped Pointwise
theorem reversing_root {n : ℕ} {M : MapData} (hp : IsPatch (boundary n) M)
    (h : Perm (Fin M.size)) (cf : Commute h M.flip)
    (rev : h*M.turn*h⁻¹=M.turn⁻¹) :
    (∀ d, h (M.flip d) = M.flip (h d)) ∧
    (∀ d, h (M.turn d) = M.turn.symm (h d)) ∧
    (face M).SameCycle (M.flip (h M.root)) M.root := by
  classical
  have iff : M.flip⁻¹ = M.flip := Equiv.ext fun d => M.flip.injective (by simpa using (hp.1 d).1.symm)
  have flip : h*M.flip*h⁻¹=M.flip := by rw [cf.eq]; group
  refine ⟨fun d => DFunLike.congr_fun cf.eq d, fun d => DFunLike.congr_fun (mul_inv_eq_iff_eq_mul.mp rev) d, ?_⟩
  let g := M.flip*h
  have conj : g*face M*g⁻¹=(face M)⁻¹ := calc
    g*face M*g⁻¹ = M.flip*(h*M.turn*h⁻¹)*(h*M.flip*h⁻¹)*M.flip⁻¹ := by dsimp [g,face]; group
    _ = (face M)⁻¹ := by rw [rev,flip]; simp [face,iff,mul_assoc]; exact Equiv.ext fun d => (hp.1 d).1
  have transfer {x y : Fin M.size} (hc : (face M).SameCycle x y) :
      (face M).SameCycle (g x) (g y) := by
    have e := hc.conj (g:=g)
    rwa [conj,Perm.sameCycle_inv] at e
  let target := OMA.S_oeis_a198014.orbit (face M) (g M.root)
  have sub : (outside M).image g ⊆ target := by
    rintro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,transfer (Finset.mem_filter.mp hx).2⟩
  have big := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ g.injective,NearMirror.outside_length hp] at big
  have same : target = outside M := by
    by_contra nh
    have ht : target ∈ inside M := Finset.mem_erase.mpr ⟨nh,Finset.mem_image.mpr ⟨g M.root,Finset.mem_univ _,rfl⟩⟩
    have := hp.2.2.2.2.2.2.2.2.2.1 target ht
    omega
  have mem : g M.root ∈ target := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Perm.SameCycle.rfl⟩
  exact (Finset.mem_filter.mp (same ▸ mem : g M.root ∈ outside M)).2.symm

#print axioms reversing_root
end MirrorIsomorphism
