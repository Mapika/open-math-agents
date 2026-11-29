import OMAStatements.S_oeis_a263789

/-! Howroyd's rotation identity for the registered cyclic-valley count A263789.
Cut the circular word at its least label and remove that label. The position
of the cut is retained, so words with labelled positions have m+1 choices of
cut for every permutation on the remaining m letters. -/
namespace CyclicValleys
open Finset Equiv
noncomputable section

def atValley {n : ℕ} (p : Perm (Fin (n+1))) (i : Fin (n+1)) : Prop :=
  p i < p (i-1) ∧ p i < p (i+1)
def inside {m : ℕ} (p : Perm (Fin m)) (j : Fin m) : Prop :=
  ∃ _ : 0 < j.val, ∃ h : j.val+1 < m,
    p j < p ⟨j.val-1,by omega⟩ ∧ p j < p ⟨j.val+1,h⟩
open scoped Classical
def number {n : ℕ} (p : Perm (Fin (n+1))) := (univ.filter (atValley p)).card
def interior {n : ℕ} (p : Perm (Fin n)) := (univ.filter (inside p)).card
def linearValleys (m j : ℕ) := (univ.filter (fun p : Perm (Fin m) => interior p = j)).card
def rooted {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m+1)) := Perm.decomposeFin.symm (0,p)
@[simp] lemma rooted_zero {m : ℕ} (p : Perm (Fin m)) : rooted p 0 = 0 := by simp [rooted]
@[simp] lemma rooted_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    rooted p i.succ = (p i).succ := by simp [rooted]

def rotate {m : ℕ} (r : Fin (m+1)) (p : Perm (Fin (m+1))) := (Equiv.subRight r).trans p
@[simp] lemma rotate_apply {m : ℕ} (r i : Fin (m+1)) (p : Perm (Fin (m+1))) :
    rotate r p i = p (i-r) := rfl
def fromCut {m : ℕ} (v : Fin (m+1) × Perm (Fin m)) := rotate v.1 (rooted v.2)
lemma cut_inj {m : ℕ} : Function.Injective (@fromCut m) := by
  rintro ⟨r,p⟩ ⟨s,q⟩ h
  have h0 := DFunLike.congr_fun h r
  change rooted p (r-r) = rooted q (r-s) at h0
  simp only [sub_self,rooted_zero] at h0
  have hsame : r-s = 0 := (rooted q).injective (h0.symm.trans (rooted_zero q).symm)
  obtain rfl : r=s := sub_eq_zero.mp hsame
  have he : rooted p = rooted q := by
    apply Equiv.ext
    intro j
    have hh := DFunLike.congr_fun h (j+r)
    change rooted p (j+r-r) = rooted q (j+r-r) at hh
    simpa using hh
  have hr := Perm.decomposeFin.symm.injective he
  have hpq : p = q := congrArg (fun z : Fin (m+1) × Perm (Fin m) => z.2) hr
  subst q; rfl
def cutEquiv (m : ℕ) : (Fin (m+1) × Perm (Fin m)) ≃ Perm (Fin (m+1)) :=
  Equiv.ofBijective fromCut ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨cut_inj,Fintype.card_congr Perm.decomposeFin.symm⟩)

lemma rotate_number {m : ℕ} (r : Fin (m+1)) (p : Perm (Fin (m+1))) :
    number (rotate r p) = number p := by
  classical
  unfold number
  simp only [card_filter]
  apply Fintype.sum_equiv (Equiv.subRight r)
  intro i
  change (if atValley (rotate r p) i then 1 else 0) = (if atValley p (i-r) then 1 else 0)
  have eqv : atValley (rotate r p) i ↔ atValley p (i-r) := by
    simp only [atValley,rotate_apply,show i-1-r=i-r-1 by abel,show i+1-r=i-r+1 by abel]
  by_cases h : atValley p (i-r)
  · rw [if_pos h,if_pos (eqv.mpr h)]
  · rw [if_neg h,if_neg (fun hh => h (eqv.mp hh))]

lemma rooted_succ_valley {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    atValley (rooted p) i.succ ↔ inside p i := by
  have prev : i.succ-1=i.castSucc := Fin.ext (by
    rw [Fin.val_sub_one_of_ne_zero (Fin.succ_ne_zero i)]; simp)
  unfold atValley inside
  rw [prev,rooted_succ]
  by_cases h0 : 0 < i.val
  · have lower : (⟨i.val-1,by omega⟩ : Fin m).succ = i.castSucc := Fin.ext (by simp;omega)
    rw [←lower,rooted_succ]
    by_cases h1 : i.val+1 < m
    · have hi : i.succ < Fin.last m := by exact h1
      have upper : i.succ+1 = (⟨i.val+1,h1⟩ : Fin m).succ :=
        Fin.ext (by rw [Fin.val_add_one_of_lt hi];rfl)
      rw [upper,rooted_succ]
      simp [h0,h1]
    · have he : i.succ=Fin.last m := Fin.ext (by simp;omega)
      rw [he,Fin.last_add_one,rooted_zero]
      simp [h1]
  · have hz : i.castSucc = 0 := Fin.ext (by simp;omega)
    rw [hz,rooted_zero]
    simp [h0]

lemma rooted_number {m : ℕ} (hm : 0 < m) (p : Perm (Fin m)) :
    number (rooted p) = interior p + 1 := by
  classical
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have zero : atValley (rooted p) 0 := by
    have pos {j : Fin (m+2)} (hj : j≠0) : (0 : Fin (m+2)) < rooted p j := by
      have ne : rooted p j≠0 := by intro h; exact hj ((rooted p).injective (h.trans (rooted_zero p).symm))
      exact Fin.pos_iff_ne_zero.mpr ne
    simpa only [atValley,rooted_zero] using And.intro (pos (j:=0-1) (by simp)) (pos (j:=0+1) (by simp))
  simp only [number,interior,card_filter]
  rw [Fin.sum_univ_succ,if_pos zero,add_comm]
  apply congrArg (·+1)
  apply sum_congr rfl
  intro i _
  simp only [rooted_succ_valley]

/-- Howroyd's rotation identity, directly on the registered permutation count. -/
theorem rotation_formula {m : ℕ} (hm : 0 < m) (j : ℕ) :
    OMA.S_oeis_a263789.T (m+1) (j+1) = (m+1)*linearValleys m j := by
  classical
  unfold OMA.S_oeis_a263789.T
  rw [if_neg (by omega),show m+1-1=m by omega]
  unfold OMA.S_oeis_a263789.cnt
  trans (univ.filter fun p : Perm (Fin (m+1)) => number p = j+1).card
  · refine congrArg Finset.card (Finset.ext fun p => ?_)
    rw [Finset.mem_filter,Finset.mem_filter]
    apply and_congr_right
    intro _
    apply Iff.of_eq
    apply congrArg (fun x : ℕ => x = j+1)
    unfold number
    refine congrArg Finset.card (Finset.ext fun i => ?_)
    rw [Finset.mem_filter,Finset.mem_filter]
    rfl
  rw [card_filter, ←(cutEquiv m).sum_comp (fun p => if number p=j+1 then (1:ℕ) else 0)]
  rw [Fintype.sum_prod_type]
  have eqv (r : Fin (m+1)) (p : Perm (Fin m)) :
      number (cutEquiv m (r,p)) = interior p+1 :=
    (rotate_number r (rooted p)).trans (rooted_number hm p)
  simp only [eqv,Nat.add_left_inj,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [linearValleys,card_filter]
  norm_cast
end
end CyclicValleys
