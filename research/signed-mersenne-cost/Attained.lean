import OMAStatements.S_oeis_a192101

namespace RuskeyAttainment
open OMA.S_oeis_a192101

private theorem rep_succ {x : ℕ} {j : ℕ} (h : Rep (x:ℤ) j) :
    Rep ((x+1:ℕ):ℤ) (j+1) := by
  obtain ⟨e,u,hsg,hsum⟩ := h
  refine ⟨Fin.cons 0 e,Fin.cons 1 u,Fin.cases (Or.inl rfl) hsg,?_⟩
  rw [Fin.sum_univ_succ]
  simp [hsum,add_comm]

private theorem rep_self (n : ℕ) : Rep (n:ℤ) n := by
  induction n with
  | zero => exact ⟨Fin.elim0, Fin.elim0, (fun i => Fin.elim0 i),by simp⟩
  | succ n ih => exact rep_succ ih

private theorem rep_min (x : ℕ) : Rep (x:ℤ) (minTerms x) :=
  Nat.sInf_mem (show {j : ℕ | Rep (x:ℤ) j}.Nonempty from ⟨x,rep_self x⟩)

private abbrev Alphabet (L : ℕ) := Option (Bool × Fin (L+1))
private abbrev RingAt (L : ℕ) := ZMod (2^L)
private def decode (L : ℕ) : Alphabet L → RingAt L
  | none => 0
  | some (b,i) => if b then 2^i.val-1 else -(2^i.val-1)

private theorem collapse (L e : ℕ) : (2:RingAt L)^min e L = 2^e := by
  rcases le_total e L with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  have hzero : (2:RingAt L)^L=0 := by exact_mod_cast (ZMod.natCast_self (2^L))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,hzero,zero_mul]

private theorem encode (L K x : ℕ) (hm : minTerms x ≤ K) :
    ∃ w : Fin K → Alphabet L, ∑ i, decode L (w i) = (x:RingAt L) := by
  let j := minTerms x
  have H : Rep (x:ℤ) j := rep_min x
  obtain ⟨e,u,hu,hsum⟩ := H
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hm
  change K=j+d at hd
  subst K
  let atom (i : Fin j) : Alphabet L := some (decide (u i=1),⟨min (e i+1) L, by omega⟩)
  refine ⟨Fin.append atom (fun _ : Fin d => none),?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,decode,Finset.sum_const_zero,add_zero]
  calc
    _ = ∑ i, (u i : RingAt L)*(2^(e i+1)-1) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hu i with h|h <;> simp [atom,h,collapse]
    _ = x := by
      have hcast := congrArg (fun z : ℤ => (z:RingAt L)) hsum
      push_cast at hcast
      exact hcast

private theorem scale (K : ℕ) : (2*K+6)*K<4^(K+2) := by
  induction K with
  | zero => decide
  | succ k ih =>
    rw [show k+1+2=(k+2)+1 by omega, pow_succ]
    by_cases h : k=0
    · subst k; decide
    · have hk : 1 ≤ k := by omega
      nlinarith [Nat.mul_self_le_mul_self hk]

theorem beyond (K : ℕ) : ∃ x : ℕ, K < minTerms x := by
  classical
  let L := 4^(K+2)
  have hL : 2 ≤ L := by dsimp [L]; have := Nat.pow_le_pow_right (by decide : 1≤4) (show 1≤K+2 by omega); omega
  have hp : (4*L)^K = 2^((2*K+6)*K) := by
    dsimp [L]
    rw [show 4*4^(K+2)=4^(K+3) by ring,show 4=(2:ℕ)^2 by decide,← pow_mul,← pow_mul]
    ring_nf
  have hcard : Fintype.card (Fin K → Alphabet L) < Fintype.card (RingAt L) := by
    simp only [Fintype.card_fun,Fintype.card_option,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,ZMod.card]
    calc
      _ ≤ (4*L)^K := Nat.pow_le_pow_left (by omega) _
      _ < _ := hp ▸ Nat.pow_lt_pow_right (by decide) (scale K)
  let F (w : Fin K → Alphabet L) := ∑ i, decode L (w i)
  by_contra! h
  apply Nat.not_le_of_gt hcard
  apply Fintype.card_le_of_surjective F
  intro z
  obtain ⟨w,hw⟩ := encode L K z.val (h _)
  exact ⟨w,hw.trans (ZMod.natCast_zmod_val z)⟩

theorem level_attained (k : ℕ) (hk : 0<k) : 0<a k ∧ minTerms (a k)=k := by
  obtain ⟨x,hx⟩ := beyond k
  let P (y : ℕ) := k ≤ minTerms y
  have ne : ∃ y, P y := ⟨x,hx.le⟩
  let y := Nat.find ne
  have hy : P y := Nat.find_spec ne
  have hz : minTerms 0=0 := Nat.eq_zero_of_le_zero (Nat.sInf_le (rep_self 0))
  have hypos : 0<y := by
    by_contra! h0
    have he : y=0 := by omega
    change k ≤ minTerms y at hy
    rw [he,hz] at hy
    omega
  have hp : ¬ P (y-1) := Nat.find_min ne (show y-1<y by omega)
  change ¬ k ≤ minTerms (y-1) at hp
  have hstep : minTerms ((y-1)+1) ≤ minTerms (y-1)+1 := Nat.sInf_le (rep_succ (rep_min (y-1)))
  rw [show y-1+1=y by omega] at hstep
  exact Nat.sInf_mem (show {z : ℕ | 0<z ∧ minTerms z=k}.Nonempty from ⟨y,hypos,by change k ≤ minTerms y at hy; omega⟩)

#print axioms level_attained
end RuskeyAttainment
