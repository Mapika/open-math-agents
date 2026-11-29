import OMAStatements.S_oeis_a077214

/-!
# An explicit jump of 223 in Murthy's prime-signature sequence

STATUS: PARTIAL. Independently of the analytic proof of unboundedness, certify a
specific orbit term followed by a gap of exactly 223. This uses the actual greedy
orbit in the registered statement for https://oeis.org/A077214. Adams-Watters's
2006 observation that all primes at least 11 occur is proved here.

Let P be the product of the primes through 211 and Q be the product of the next
47 primes. The witness is P times the least residue of -1/P modulo Q, plus
241923 P Q. PARI/GP produced ECPP certificate rows for the primalities of n-1,
n/P and (n+1)/Q. All three primalities and every gap exclusion are verified in
the Lean kernel. An interval product certifies the factor-count bound at n+223.

The ECPP replay and elliptic-curve soundness components are adapted from Kim
Morrison's Apache-2.0 licensed leanprover/hex-ecpp (c3127662195cab3c24c729c4bd5f0e8324835c79)
and leanprover/hex-ecpp-theory (2911ff9bb39ce993181c03d4c035279744d700bf),
via the earlier A072849 proof. Copyright and license are reproduced below.
-/


namespace Murthy
open OMA.S_oeis_a077214

theorem squarefree_sig {n : ℕ} (hn : Squarefree n) :
    primeSignature n = Multiset.replicate n.primeFactors.card 1 := by
  unfold primeSignature
  change _ = Multiset.replicate n.primeFactors.val.card 1
  rw [←Multiset.map_const]
  apply Multiset.map_congr rfl
  intro p hp
  exact Nat.factorization_eq_one_of_squarefree hn (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)

theorem sig_ne {x y : ℕ} (h : x.primeFactors.card≠y.primeFactors.card) :
    primeSignature x ≠ primeSignature y := by
  intro he
  exact h (by simpa [primeSignature] using congrArg Multiset.card he)

theorem next_spec {x : ℕ} (hx : 0<x) : x<nextTerm x ∧ x.Coprime (nextTerm x) ∧
    primeSignature (nextTerm x)≠primeSignature x := by
  apply Nat.sInf_mem (s:={y : ℕ | x<y ∧ x.Coprime y ∧ primeSignature y≠primeSignature x})
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (x+1)
  have hcp : x.Coprime p := (hpr.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd hx h; omega)).symm
  by_cases h : primeSignature p=primeSignature x
  · refine ⟨p^2,by nlinarith [hpr.two_le],hcp.pow_right 2,?_⟩
    rw [←h]
    simp [primeSignature, Nat.primeFactors_pow, hpr.primeFactors, Nat.factorization_pow,
      hpr.factorization_self]
  · exact ⟨p, by omega, hcp, h⟩

theorem step (i : ℕ) : a (i+1)=nextTerm (a i) := by
  exact Function.iterate_succ_apply' ..

theorem growth (i : ℕ) : i+1≤a i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have := (next_spec (x:=a i) (by omega)).1
    rw [step]
    omega

theorem primorial_escape {K z : ℕ} (_hK : 3≤K) (hz : 3≤z)
    (hdiv : ∀ p : ℕ, Nat.Prime p → p≤K → p∣z)
    (hq : Squarefree z) (hr : Squarefree (z+1))
    (hs : z.primeFactors.card=(z+1).primeFactors.card) :
    z+K<nextTerm z := by
  obtain ⟨hlo,hc,hne⟩ := next_spec (x:=z) (by omega)
  by_contra! hhi
  by_cases h : nextTerm z=z+1
  · exact hne (by rw [h,squarefree_sig hr,squarefree_sig hq,hs])
  let d := nextTerm z-z
  have hd : 2≤d := by dsimp [d]; omega
  have hp := Nat.minFac_prime (n:=d) (by omega)
  have hv : d.minFac∣z := hdiv _ hp (by
    have := Nat.le_of_dvd (by omega : 0<d) (Nat.minFac_dvd d)
    dsimp [d] at *; omega)
  have he : z+d=nextTerm z := by dsimp [d]; omega
  have hnon := Nat.not_coprime_of_dvd_of_dvd hp.one_lt hv (dvd_add hv (Nat.minFac_dvd d))
  exact hnon (he ▸ hc)

end Murthy

namespace Murthy
open OMA.S_oeis_a077214
theorem prime_sig {p : ℕ} (hp : p.Prime) : primeSignature p={1} := by
  simp [primeSignature,hp.primeFactors,hp.factorization_self]

theorem prime_of_sig {x : ℕ} (hx : 0<x) (hs : primeSignature x={1}) : x.Prime := by
  have hc : x.primeFactors.card=1 := by simpa [primeSignature] using congrArg Multiset.card hs
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hc
  have hm : p∈x.primeFactors := hp ▸ Finset.mem_singleton_self _
  have hprime := Nat.prime_of_mem_primeFactors hm
  have hpow := Nat.prod_primeFactors_pow_factorization (by omega : x≠0)
  simp only [primeSignature,hp,Finset.singleton_val,Multiset.map_singleton,
    Multiset.singleton_inj] at hs
  simp [hp,hs] at hpow
  simpa [hpow] using hprime

theorem next_after_odd_prime {p : ℕ} (hp : p.Prime) (hne : p≠2) : nextTerm p=p+1 := by
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨by omega, Nat.coprime_self_add_right.mpr (Nat.coprime_one_right p), ?_⟩
    intro he
    have hz := prime_of_sig (by omega : 0<p+1) (he.trans (prime_sig hp))
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two hne
    have hdiv : 2 ∣ p+1 := ⟨k+1,by omega⟩
    have hv := (Nat.dvd_prime hz).1 hdiv
    have hh := hp.two_le
    omega
  · exact (next_spec hp.pos).1

theorem prime_occurs {p : ℕ} (hp : p.Prime) (hl : 11≤p) : ∃ i, a i=p := by
  have he : ∃ i, p≤a i := ⟨p,by have := growth p; omega⟩
  have hs := Nat.find_spec he
  generalize heq : Nat.find he=i at hs
  cases i with
  | zero => have : a 0=1 := rfl; omega
  | succ i =>
    have hl' := Nat.find_min he (m:=i) (by omega)
    have hpos : 0<a i := by have := growth i; omega
    refine ⟨i+1,le_antisymm ?_ hs⟩
    rw [step]
    by_cases h2 : a i=2
    · rw [h2]
      have h9 : nextTerm 2 ≤ 9 := by
        apply Nat.sInf_le
        exact ⟨by decide,by decide,by decide +kernel⟩
      omega
    by_cases hpr : (a i).Prime
    · rw [next_after_odd_prime hpr h2]
      omega
    · apply Nat.sInf_le
      refine ⟨by omega,(hp.coprime_iff_not_dvd.mpr (fun h => by
        have := Nat.le_of_dvd hpos h; omega)).symm,?_⟩
      exact fun he => hpr (prime_of_sig hpos (he.symm.trans (prime_sig hp)))
end Murthy
namespace Murthy
theorem support_pow {b s : ℕ} (hs : 0<s) (h : ∀ p ∈ s.primeFactors, b≤p) :
 b^s.primeFactors.card ≤ s := by
 calc
  b^s.primeFactors.card = ∏ _p ∈ s.primeFactors, b := by simp
  _ ≤ ∏ p ∈ s.primeFactors, p := Finset.prod_le_prod' h
  _ ≤ s := Nat.le_of_dvd hs (Nat.prod_primeFactors_dvd s)
end Murthy
namespace Murthy
theorem sf_atom {p : ℕ} (hp : p.Prime) : Squarefree p ∧ p.primeFactors.card=1 := by
  simp [hp.primeFactors,hp.squarefree]
theorem sf_cons {p x k : ℕ} (hp : p.Prime) (h : ¬p∣x) (hv : Squarefree x ∧ x.primeFactors.card=k) :
    Squarefree (p*x) ∧ (p*x).primeFactors.card=k+1 := by
  have hc := hp.coprime_iff_not_dvd.mpr h
  have hnot : p∉x.primeFactors := fun hm => h (Nat.dvd_of_mem_primeFactors hm)
  refine ⟨(Nat.squarefree_mul hc).2 ⟨hp.squarefree,hv.1⟩,?_⟩
  rw [hc.primeFactors_mul,hp.primeFactors,Finset.singleton_union,Finset.card_insert_of_notMem hnot,hv.2]
end Murthy
namespace Murthy
open OMA.S_oeis_a077214
theorem gap_upper {n r : ℕ} (hn : n.primeFactors.card=48) (hr : 0<r)
    (hh : n+223=571*r) (hb : ∀ p∈r.primeFactors, 25000≤p)
    (hrp : r<25000^47) (hc : n.Coprime (n+223)) : nextTerm n≤n+223 := by
  have hpow := support_pow hr hb
  have hcard : r.primeFactors.card≤46 := by
    by_contra! h
    have hle := Nat.pow_le_pow_right (n:=25000) (by decide) (show 47≤r.primeFactors.card by omega)
    exact hrp.not_ge (hle.trans hpow)
  have hv : (n+223).primeFactors.card≤47 := by
    rw [hh,Nat.primeFactors_mul (by decide) (by omega)]
    have H := Finset.card_union_le (Nat.primeFactors 571) r.primeFactors
    rw [show (Nat.primeFactors 571).card=1 by decide +kernel] at H
    omega
  apply Nat.sInf_le
  exact ⟨by omega,hc,sig_ne (by omega)⟩
end Murthy

/- Adapted parts of leanprover/hex-ecpp and hex-ecpp-theory previously used in the A072849 proof. License at end. -/

/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Authors of Hex ECPP computational replay and its soundness theorem: Kim Morrison.
Adapted from the Apache-2.0 licensed leanprover/hex-ecpp and leanprover/hex-ecpp-theory.
This adaptation computes missing inverse witnesses and uses the elementary point count.
-/

namespace Hex.ECPP

def bitLength (n : ℕ) := n.log2 + 1
theorem lt_two_pow_bitLength (n : ℕ) : n < 2 ^ bitLength n := by
  simpa [bitLength, Nat.log2_eq_log_two] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)


/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving Repr, BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/
def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/
def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/
def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/
def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => Hex.ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/
def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u := (inverses.head?).getD ((Nat.gcdA d n % (n : ℤ)).toNat)
  let rest := inverses.tail
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- Partial affine addition with explicit inverse witnesses. -/
def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/
def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, True ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  unfold addWithInverse at h
  dsimp only at h
  generalize _val : ws.head?.getD ((Nat.gcdA d n % (n : ℤ)).toNat) = u at h
  split at h
  · contradiction
  · rename_i hguard
    simp only [Bool.not_eq_true'] at hguard
    have hvalid : (u < n && d * u % n == 1) = true := by
      cases hb : (u < n && d * u % n == 1) <;> simp_all
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨u, trivial, hvalid.1, hvalid.2, h.1.symm⟩

/-- Replay the remaining `bits` of `q`, from high index to low index. -/
def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/
def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q (bitLength q) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/
def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q (bitLength q) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]


open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  let : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  let : Fact p.Prime := ⟨prime⟩
  let : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'


/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  let : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)


/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ (bitLength q)
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ bitLength q) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ bitLength q) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (lt_two_pow_bitLength q)] using hrep


end Hex.ECPP

namespace Hex.ECPP.Hints
-- Fractions modulo n provide addition and multiplication without modular inverses.
structure Frac where
  num : Nat
  den : Nat

def Frac.lit (k : Nat) : Frac := ⟨k,1⟩
def Frac.plus (n : Nat) (a b : Frac) : Frac :=
  ⟨(a.num*b.den+b.num*a.den)%n, a.den*b.den%n⟩
def Frac.minus (n : Nat) (a b : Frac) : Frac :=
  ⟨modSub n (a.num*b.den) (b.num*a.den), a.den*b.den%n⟩
def Frac.times (n : Nat) (a b : Frac) : Frac :=
  ⟨a.num*b.num%n, a.den*b.den%n⟩
def Frac.recip (a : Frac) : Frac := ⟨a.den,a.num⟩

abbrev FPoint := Option (Frac × Frac)

-- Each division records its denominator and preceding product for one batch inversion.
structure Trail where
  prod : Nat
  steps : List (Nat × Nat)

def Trail.record (n : Nat) (t : Trail) (d : Frac) : Trail :=
  ⟨t.prod*d.num%n,(t.prod*d.den%n,d.num)::t.steps⟩

def add (n a : Nat) (left right : FPoint) (t : Trail) : FPoint × Trail :=
  match left,right with
  | none,Q => (Q,t)
  | P,none => (P,t)
  | some (x,y), some (u,v) =>
    let dx := u.minus n x
    if dx.num == 0 && (y.plus n v).num == 0 then (none,t)
    else
      let d := if dx.num == 0 then (Frac.lit 2).times n y else dx
      let top := if dx.num == 0 then
        (((Frac.lit 3).times n x).times n x).plus n (Frac.lit a)
        else v.minus n y
      let s := top.times n d.recip
      let X := ((s.times n s).minus n x).minus n u
      let Y := (s.times n (x.minus n X)).minus n y
      (some (X,Y), t.record n d)

def loop (n a q : Nat) (Q : FPoint) : Nat → FPoint → Trail → Trail
  | 0,_,t => t
  | k+1,R,t =>
    let (D,t) := add n a R R t
    let (S,t) := if q.testBit k then add n a D Q t else (D,t)
    loop n a q Q k S t

def denominators (n a q x y : Nat) : Trail :=
  loop n a q (some (.lit x,.lit y)) (bitLength q) none ⟨1,[]⟩

def recover (n inv : Nat) (steps : List (Nat × Nat)) : List Nat :=
  (steps.foldl (fun (acc : Nat × List Nat) (pair : Nat × Nat) =>
    ((acc.1 * pair.2)%n, ((acc.1 * pair.1)%n)::acc.2)) (inv,[])).2

def batch (n a q x y inv : Nat) : List Nat :=
  recover n inv (denominators n a q x y).steps

end Hex.ECPP.Hints
namespace Hex.ECPP

private def pointCode (p a b : ℕ) [Fact p.Prime] :
    (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ (-y).val))

private theorem pointCode_inj (p a b : ℕ) [Fact p.Prime] :
    Function.Injective (pointCode p a b) := by
  rintro ( _ | ⟨x,y,hy⟩) ( _ | ⟨X,Y,hY⟩) h
  · rfl
  · contradiction
  · contradiction
  · have hh : x = X ∧ (y.val ≤ (-y).val ↔ Y.val ≤ (-Y).val) := by
      simpa [pointCode] using h
    obtain ⟨rfl, hh⟩ := hh
    have ey := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
    have eY := (WeierstrassCurve.Affine.equation_iff ..).mp hY.1
    simp [shortCurve] at ey eY
    have e : y^2 = Y^2 := by rw [ey,eY]
    obtain h | h := sq_eq_sq_iff_eq_or_eq_neg.mp e
    · subst Y; rfl
    · have vv : y.val = Y.val := by
        have hh' := hh
        rw [h,neg_neg] at hh'
        rw [h]
        omega
      have he := ZMod.val_injective p vv
      subst Y; rfl

theorem elementary_prime_step {n a b x y dinv q : ℕ} (hint : ℕ)
    (hq : q.Prime) (h3 : 3 < n) (hmod : n % 6 = 1 ∨ n % 6 = 5)
    (hc : onCurve n a b x y = true)
    (hd : ((4*a*a*a + 27*b*b) * dinv) % n = 1)
    (hs : 2 * n.sqrt + 1 < q)
    (hr : replayDone n a b q (.affine x y) (Hints.batch n a q x y hint) = true) : n.Prime := by
  by_contra hnp
  let p := n.minFac
  have prime : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have dvd : p ∣ n := Nat.minFac_dvd n
  have small : p ≤ n.sqrt := (Nat.le_sqrt).mpr (by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp)
  let : Fact p.Prime := ⟨prime⟩
  have hp3 : 3 < p := prime_divisor_gt_three prime dvd hmod
  let : (shortCurve p a b).toAffine.IsElliptic := shortCurve_elliptic prime hp3 dvd hd
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep prime hp3 dvd hd hc
  have hz : q • P = 0 := replay_zero dvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  classical
  let := Fintype.ofInjective (pointCode p a b) (pointCode_inj p a b)
  have ho := prime_order_le_card hq hP0 hz
  have hb := Fintype.card_le_of_injective (pointCode p a b) (pointCode_inj p a b)
  simp only [Fintype.card_option, Fintype.card_prod, ZMod.card, Fintype.card_bool] at hb
  omega

end Hex.ECPP
namespace Hex.ECPP
private def leafPow {n : ℕ} (a : ZMod n) : ℕ → ℕ → ZMod n
  | 0, _ => 1
  | f+1, e =>
    let b := leafPow a f (e/2)
    if e%2=0 then b*b else b*b*a

private theorem leafPow_eq {n : ℕ} (a : ZMod n) (f e : ℕ) (h : e < 2^f) :
    leafPow a f e = a^e := by
  induction f generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this, leafPow]
  | succ f ih =>
    rw [leafPow, ih _ (by rw [pow_succ] at h; omega), ←pow_add]
    split <;> rename_i he
    · congr 1
      omega
    · rw [←pow_succ]
      congr 1
      omega

private theorem leaf2 : Nat.Prime 2 := by norm_num1

private theorem leaf3 : Nat.Prime 3 := by norm_num1

private theorem leaf5 : Nat.Prime 5 := by norm_num1

private theorem leaf7 : Nat.Prime 7 := by norm_num1

private theorem leaf11 : Nat.Prime 11 := by norm_num1

private theorem leaf13 : Nat.Prime 13 := by norm_num1

private theorem leaf19 : Nat.Prime 19 := by norm_num1

private theorem leaf23 : Nat.Prime 23 := by norm_num1

private theorem leaf59 : Nat.Prime 59 := by norm_num1

private theorem leaf131 : Nat.Prime 131 := by norm_num1

private theorem leaf419 : Nat.Prime 419 := by norm_num1

private theorem leaf601 : Nat.Prime 601 := by norm_num1

private theorem leaf787 : Nat.Prime 787 := by norm_num1

private theorem leaf991 : Nat.Prime 991 := by norm_num1

private theorem leaf1931 : Nat.Prime 1931 := by norm_num1

private theorem leaf7883 : Nat.Prime 7883 := by norm_num1

set_option maxRecDepth 100000 in
theorem leaf11329 : Nat.Prime 11329 := by
  apply lucas_primality 11329 (7 : ZMod 11329)
  · rw [←leafPow_eq _ 14 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 11329 - 1 = (2 * 2 * 2 * 2 * 2 * 2 * 3 * 59 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf59, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 14 _ (by decide)] <;> decide +kernel

set_option maxRecDepth 100000 in
theorem leaf15767 : Nat.Prime 15767 := by
  apply lucas_primality 15767 (5 : ZMod 15767)
  · rw [←leafPow_eq _ 14 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 15767 - 1 = (2 * 7883 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf7883, hq.ne_one, false_or] at hd
    rcases hd with rfl | rfl <;> rw [←leafPow_eq _ 14 _ (by decide)] <;> decide +kernel

set_option maxRecDepth 100000 in
theorem leaf23173 : Nat.Prime 23173 := by
  apply lucas_primality 23173 (5 : ZMod 23173)
  · rw [←leafPow_eq _ 15 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 23173 - 1 = (2 * 2 * 3 * 1931 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf1931, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 15 _ (by decide)] <;> decide +kernel

set_option maxRecDepth 100000 in
theorem leaf45677 : Nat.Prime 45677 := by
  apply lucas_primality 45677 (2 : ZMod 45677)
  · rw [←leafPow_eq _ 16 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 45677 - 1 = (2 * 2 * 19 * 601 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf19, Nat.dvd_prime leaf601, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 16 _ (by decide)] <;> decide +kernel

set_option maxRecDepth 100000 in
theorem leaf283807 : Nat.Prime 283807 := by
  apply lucas_primality 283807 (6 : ZMod 283807)
  · rw [←leafPow_eq _ 19 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 283807 - 1 = (2 * 3 * 3 * 15767 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf15767, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 19 _ (by decide)] <;> decide +kernel

set_option maxRecDepth 100000 in
theorem leaf470627 : Nat.Prime 470627 := by
  apply lucas_primality 470627 (2 : ZMod 470627)
  · rw [←leafPow_eq _ 19 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 470627 - 1 = (2 * 13 * 23 * 787 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf13, Nat.dvd_prime leaf23, Nat.dvd_prime leaf787, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 19 _ (by decide)] <;> decide +kernel

set_option maxRecDepth 100000 in
theorem leaf184146469109 : Nat.Prime 184146469109 := by
  apply lucas_primality 184146469109 (2 : ZMod 184146469109)
  · rw [←leafPow_eq _ 38 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 184146469109 - 1 = (2 * 2 * 7 * 23173 * 283807 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf7, Nat.dvd_prime leaf23173, Nat.dvd_prime leaf283807, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 38 _ (by decide)] <;> decide +kernel

set_option maxRecDepth 100000 in
theorem leaf368292938219 : Nat.Prime 368292938219 := by
  apply lucas_primality 368292938219 (2 : ZMod 368292938219)
  · rw [←leafPow_eq _ 39 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 368292938219 - 1 = (2 * 184146469109 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf184146469109, hq.ne_one, false_or] at hd
    rcases hd with rfl | rfl <;> rw [←leafPow_eq _ 39 _ (by decide)] <;> decide +kernel

set_option maxRecDepth 100000 in
theorem leaf521653140097 : Nat.Prime 521653140097 := by
  apply lucas_primality 521653140097 (5 : ZMod 521653140097)
  · rw [←leafPow_eq _ 39 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 521653140097 - 1 = (2 * 2 * 2 * 2 * 2 * 2 * 2 * 3 * 11 * 11 * 991 * 11329 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf11, Nat.dvd_prime leaf991, Nat.dvd_prime leaf11329, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 39 _ (by decide)] <;> decide +kernel

set_option maxRecDepth 100000 in
theorem leaf1943098416606811 : Nat.Prime 1943098416606811 := by
  apply lucas_primality 1943098416606811 (3 : ZMod 1943098416606811)
  · rw [←leafPow_eq _ 51 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 1943098416606811 - 1 = (2 * 3 * 5 * 23 * 131 * 45677 * 470627 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf5, Nat.dvd_prime leaf23, Nat.dvd_prime leaf131, Nat.dvd_prime leaf45677, Nat.dvd_prime leaf470627, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 51 _ (by decide)] <;> decide +kernel

set_option maxRecDepth 100000 in
theorem leaf106477171368495091 : Nat.Prime 106477171368495091 := by
  apply lucas_primality 106477171368495091 (10 : ZMod 106477171368495091)
  · rw [←leafPow_eq _ 57 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 106477171368495091 - 1 = (2 * 3 * 5 * 23 * 419 * 368292938219 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf5, Nat.dvd_prime leaf23, Nat.dvd_prime leaf419, Nat.dvd_prime leaf368292938219, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 57 _ (by decide)] <;> decide +kernel

set_option maxRecDepth 100000 in
theorem leaf303123352990662517 : Nat.Prime 303123352990662517 := by
  apply lucas_primality 303123352990662517 (5 : ZMod 303123352990662517)
  · rw [←leafPow_eq _ 59 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 303123352990662517 - 1 = (2 * 2 * 3 * 13 * 1943098416606811 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf13, Nat.dvd_prime leaf1943098416606811, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 59 _ (by decide)] <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_33 : Nat.Prime 21806534756412926371 := by
  apply elementary_prime_step 10655310714647421575 (a := 0) (b := 21806534756412926370)
    (x := 15984401071877554250) (y := 9484366564204489004) (dinv := 13730040402185916604) leaf521653140097
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_32 : Nat.Prime 34194238375092993846953119 := by
  apply elementary_prime_step 11963896435668789829481213 (a := 0) (b := 25701997761301363894343307)
    (x := 1510504969905541697122578) (y := 6970033295210933230526896) (dinv := 23590291329625622239323110) row0_33
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_31 : Nat.Prime 276431933462060383716969709181671 := by
  apply elementary_prime_step 259608927514513509402952721616681 (a := 0) (b := 51772069216161544709028782698020)
    (x := 217017712821675834809219771590684) (y := 98913661212176044524158431453217) (dinv := 45724371133666118996310790555642) row0_32
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_30 : Nat.Prime 1190628450212449622775551821344529093653523 := by
  apply elementary_prime_step 476175938134025915119352844370890802824244 (a := 0) (b := 431818218256682918915561020967428834032962)
    (x := 425251693727996549748706539556184421808122) (y := 283052115554525203640753276512067289298880) (dinv := 555877809864275001249893079660696445159312) row0_31
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_29 : Nat.Prime 900268699430689320819653815163950392198587182933 := by
  apply elementary_prime_step 549336175951337469299650890560959967076226015825 (a := 0) (b := 268852329329438955231657768923623159452891106579)
    (x := 767408470907570694035880317002655472421613795031) (y := 462410910707610910175164223512656603022942043910) (dinv := 746412336208295865751020787831452277583352429057) row0_30
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_28 : Nat.Prime 606672251027567738155977046268205344425815744402212507677 := by
  apply elementary_prime_step 127552684351713545377094625634032188619292542690479526390 (a := 0) (b := 241641671511793848150441075402104972588941613295901406736)
    (x := 575817092320627626933953989252432675955082794355897623960) (y := 529555891210444800155766833461388603073910853501057735944) (dinv := 511873071288137746403780853152225155250052927487047455447) row0_29
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_27 : Nat.Prime 8393917265217427225126098412161225458791587440007573266147047 := by
  apply elementary_prime_step 3096928554736946497014907153655985099845086517381209981852920 (a := 0) (b := 1)
    (x := 254519808104472782539708254112057834865149119531430895977065) (y := 2246441400904954263380735301011300602524731113912453948972202) (dinv := 621771649275364979638970252752683367317895365926486908603485) row0_28
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_26 : Nat.Prime 44789434518933383449359769270690296920880122367494190973640997192677419 := by
  apply elementary_prime_step 29806644784736742343986935711100354427342537847902268140461487698647218 (a := 0) (b := 35350065258192615087244842178756127586812703837741675949515643411233326)
    (x := 43080933513577013008954878496805807724788795195278105363346838109164964) (y := 18714488892016867988599792593808161867846957632069697315610224942436482) (dinv := 44731416124881664036770472095147152246874842335222749160263556473120730) row0_27
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_25 : Nat.Prime 44167936325548663820616453112290198360577676574713261881333853888769633114139 := by
  apply elementary_prime_step 38415371929056336446479454399324670243902337729693718666018414051193941499554 (a := 0) (b := 1)
    (x := 18822999847754554407670471018664665255660392688504902679711815022834132656313) (y := 30772252999216697513578402656090981523302479671749901968472139668110506239014) (dinv := 13086795948310715206108578699937836551282274540655781298172993744820632033819) row0_26
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_24 : Nat.Prime 1974581654987715487665174970923542760912416872136051973463400664875650025723547892409 := by
  apply elementary_prime_step 1927010064497139783882150170462190912244823034099134622964110543761715439912504461383 (a := 591980601099014591897380293243329574549412516978587831154818739917094371405796146675) (b := 1146799316994846170064340135168201923143633003593703160259749562062160811085838475963)
    (x := 833528876152767905094160123987753501895575448339748527402850963008625743531973324521) (y := 814566899925466548299826254308238832882381828629983215383805121681759721100717170310) (dinv := 1200262814420823269700502888277037093009680242501612922430973787671071820420911969186) row0_25
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_23 : Nat.Prime 35542469789778878777973149476623769696423492819710526889948587339954108878412799413763 := by
  apply elementary_prime_step 9740400555975864079982483405454459467395191809546054207128196967684386688359714788480 (a := 35542469789778878777973149476623769696423492819710526889948587339954108878412648885763) (b := 35542469789778878777973149476623769696423492819710526889948587339954108877783391669763)
    (x := 22590782478378635848136730947520124800392336915664530697232869746950233572907971123844) (y := 3658907506367391152007765637430753431292390467137573977458356622611916373288547837341) (dinv := 16248108677000888366042498808549273690625948571434905806371132054604251795958504942801) row0_24
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_22 : Nat.Prime 13818697396801784104683869700027178864908876085914755562574901768427603244748182121581308836953073 := by
  apply elementary_prime_step 3952921279865086613243326244724682688283518614127348154809821393290192902354070157243625783503946 (a := 13818697396801784104683869700027178864908876085914755562574901768427603244683180409599251741785073) (b := 13818697396801784104683869700027178864908876085914755562574901762048857249697766481052404579417073)
    (x := 6167924692095971327921004683313858019118806006405432662099209104267254118428218264673530312844368) (y := 1553801485695366653833437973824640375639802654882563820519674265211167725970744942247130896140287) (dinv := 8948835464269947712669728818462842604766369035547125399766608071686658384616001915318886108863876) row0_23
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_21 : Nat.Prime 317830040126441034407729003100625113892904149976069643890750766158426470291033671794678322290135243 := by
  apply elementary_prime_step 224664554859664893607612564435326028012099183953679993811990886092373994126076123489301506263759462 (a := 317830040126441034407729003100625113892904149976069643890750766158426470290968670082696265194967243) (b := 317830040126441034407729003100625113892904149976069643890750766152047724295983256154149418032599243)
    (x := 89843027777661194752543865807370930342646421184751853622515645543243801251131405228717980441324909) (y := 27807191736028496211453907005827934150488578931361361067991948442740920680559527695331140103041614) (dinv := 272254834510197973116634484755924306246330925172231998173021342173579420191942402277137904186292349) row0_22
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_20 : Nat.Prime 3813960481517292412892748037207501366714849799712713668157519648396807091342612337211288910771862249 := by
  apply elementary_prime_step 802857317128205965768839040789608636392518857540823216303934631865450147023712787642626790280545710 (a := 3755083779073855991233424760204492073416793414246462670652605820291588132408897251471322516413693766) (b := 666574470856908380081676381157639826118207184864599592361101251649683334402713242748558369014826175)
    (x := 364611811472923666810850495428621564836895363064628238787270285140033792090473885919424014634954453) (y := 259880396694635752887396451140805861591379258027161501050298952407585016329341168499000366777562946) (dinv := 799133566407220909908311421852219761548443447076316065600821412160203584680300616035366035382582225) row0_21
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_19 : Nat.Prime 793303780155596821881691591739160284276688758340244219077896989049275874272386373874309505621556782721 := by
  apply elementary_prime_step 193760564334337618273033944242477122413322783862294709118868681771391208514280335801148887403910500420 (a := 1) (b := 0)
    (x := 648389044080059372945353831886762242439870534697012092521039804329639761911094732449173339000630388049) (y := 520790250437884524147271321717154617608443075877186166931931865835989657768593601436648485063039182921) (dinv := 594977835116697616411268693804370213207516568755183164308422741786956905704289780405732129216167587041) row0_20
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_18 : Nat.Prime 169985960796620664605521347511500309073671760382114170163691162821811053459279203595807115745674652667893729 := by
  apply elementary_prime_step 164150173058806827610777594568614604581726969560846442657876981332056347716637362359531844583367408107601891 (a := 121029504387229069911546410034390779829622462321485121763734169589634200021064865202494110124454038363097315) (b := 100155829070014101068145760671767069635909103179241698208233408220191125167699679973762850033924445082795694)
    (x := 66118324420751977774462384000095639006425454925518724463514930125236111413217093629782879554816463647500436) (y := 59825843951322952780798974955527779615897564174897664566411968809121088984662370337349870130258589631450477) (dinv := 115781968838651851714866310913498730469609258468772525450000861167264958938209372119143133569537122727643380) row0_19
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_17 : Nat.Prime 2033606608317995880831303740443692285173718977396450861573218957942396245325241256694593625899194424399538321070431657 := by
  apply elementary_prime_step 1076993520067817243455777461057823767537317056498626342653881205008615000221781551830487977006969380509091605827245218 (a := 0) (b := 1)
    (x := 11834630247835164475951978232076884735767382927997668350499984220107089778887622923025483568376245394452888551263735) (y := 842756210070462242521629879602844136717442877767354668414119627392386188375154576021226973733535757073769836049714947) (dinv := 1506375265420737689504669437365697989017569612886259897461643672549923144685363893847847130295699573629287645237356783) row0_18
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_16 : Nat.Prime 1812314996374893003402798415896172872425799175291876034950754997830278697058443723577129459869329246816639107257864926619763729570079 := by
  apply elementary_prime_step 424998798226071810601607731520149131956413534710707555010600325032206559991726814820335821528457859607802459055204494059087470906658 (a := 1812314996374893003402798415896172872425799175291876034950754997830278697058443723577129459869329246816639107257864926619760338475295) (b := 77986137112576)
    (x := 605264024409759763445204611611099498930523157453421056747195176502098472110204939269100096417519160519779537735903556330083190716134) (y := 429885890705840487323923150396755781247259541954212933848585533530822529035674961829668953267976278261349715861224828615154453972380) (dinv := 139598951154015522860182987867233043002325975984975492376027420800323563183784709893072394895728055304722046284329391877768373481395) row0_17
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_15 : Nat.Prime 26931609783969691994614727800484869998332510813360175949715962721437220071167658999994341583868886595560012458404609784902702796274956108637 := by
  apply elementary_prime_step 6648298812911338978377068652043001745359004144543604534485959087517320715506565307231650435595673016212921704894959283007767295678232071851 (a := 0) (b := 23109424008735809028146821640739785024857194391291648460049901755346512379597426344248233581701434591675929027130200881899958639906013295206)
    (x := 8615671702340074041859198579870974652373551715610115256239102154523821134916480618477084774297702305807938115057183251971455610525675299089) (y := 2953860598699905808656032285398185135499211553920632192367577276099715784527747043043075538187285613674744668325364034148907247101109608546) (dinv := 997467029035914518319063992610550740678981881976302812952443063756934076709913296296086725328477281317037498459429992033433436899072448468) row0_16
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_14 : Nat.Prime 31268798410462411598610124076861182772286189629458648164468013254839651687027553001188894286114735817056122619663266549937801270949709142004393064035563 := by
  apply elementary_prime_step 2036383481463383685388292366324166081012556123514646319643714205483533609017252163215943588802939715211808419439030171964932002521744828790135742983489 (a := 0) (b := 1)
    (x := 19803272881461099039858207007213557005791126161024595939243830198898711744862097018096771920256644154371980326002069152834861438793251713345904341306665) (y := 1870217124182844690416103302636532838421161311515659841103810513516202194204457603674388550709245651682272231917197805244842673739292872308423378934493) (dinv := 19687761962142999895421189233579263226995008285214704399850230567862002914054385222970785291257426255183484612380575235146023022449816867187951188466836) row0_15
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_13 : Nat.Prime 31612755192977498126194835441706655782781337715382693294277161400642887855584980771798458699861138695477034618915216035202048267533702837634990451778836377 := by
  apply elementary_prime_step 12191117544575096273848698481810639045391404383920620545517527599649127704982279488496745782773421107731515909959680575053410991260320746159436378680105338 (a := 0) (b := 21631873212825279234402739362494568492268943255424853938691730350820609217242746328146250164897784232315421729883420620286996089686256699594449868185636584)
    (x := 14864719532491237836139020062019818311364825024717252754568674674611458398758755194346533932692245081125019767381710790234520815088710467437467368288602067) (y := 6278853193832995567910174043436807040397826554030823983227573017264593604764737290347824838939714252237067724225498826404186430956368605276945527098711709) (dinv := 28066803327090777165134237955258060888265581075940027793358956008991837458238764559376808252229407369695094550626677641484425072052347297348811331177376865) row0_14
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_12 : Nat.Prime 328772654006965980512426288593749220140925912239980010260482478566686033698083816242612726340405672363917185517887913277139770625250176719380239732835350189129 := by
  apply elementary_prime_step 15300955847435706886227156238332552928985504969531606728454731850589906122156027301046118505780423097942381077737469274433741837670700837324705082241980378568 (a := 1) (b := 0)
    (x := 127154025380666818309149446496819251083676285879113565165503342459169381909922438847926202615124178601042547211132105874509293398528543764796734237138165194522) (y := 17620132004254096454069610063145176863435054584348718240370942595186085721281558075428798830021715728628599177446015062248541252531399969888495661083237583846) (dinv := 246579490505224485384319716445311915105694434179985007695361858925014525273562862181959544755304254272937889138415934957854827968937632539535179799626512641847) row0_13
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_11 : Nat.Prime 657545308013931961024852577187498440281851824479960020520964957133372067396167616264504925440094698476047699581087167854329231624986728127891115427362229706293 := by
  apply elementary_prime_step 301346505444313064441218852558802544653149648596865578447024730564760510630340498200268578864922620901264583709860678086319596470457522903401664515961470084502 (a := 47810872156857315644136939778116560761645398447167579634344823260320470868678431061475863782853574311040849088709006917190345781836976024008636441422490339051) (b := 0)
    (x := 648346257099419329192104814324889369134435706383910768731099651703583228776339627862634449187676311724025775205464885616441289518983475496522080610941558158061) (y := 390016044467151849164315759238104924760171484449578670938449730111582564276983437900584703676375570778140808707991270657105556344231441769194222565235228369206) (dinv := 176339045042697319167247379241403750260874305731781900038827445098423134566211511831495197305737068196772137167449043692879894351705926037974937967196180011336) row0_12
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_10 : Nat.Prime 13264003953257035517793326187026218537365515003409753533948905115294381343515493162009840612303686695758886416536767868926919853642488052377526418325491512533403487 := by
  apply elementary_prime_step 10210750375610061033639383404291231771938409891205396803947349246952462999813789832852610057650405220444990262586949593244537066900299918882858311093434819923423464 (a := 11467305726793769585840200361096068811932171611052018578132437687360734671967754708349702521481567809523442237638371949879731192125422117932875047307998475809834512) (b := 6179944108343428846524497756020454514504166812223098582819447178453889166818625356156772097984866879178813507148589975100197790547804890362506913478057519196908249)
    (x := 1920323251668011701365694826531429119284050609864475408075363301330619441249893002958871980119937136338799653028414514840169662901527282113857655633995257189826716) (y := 13009101362086527455512240342497067591961800442965189255737704577532399332331612343829004573170478419839668841086079225198964539908116094078791772584463814302941339) (dinv := 9579728926111750401634007475687580761845418674555169439062996028035367354259374684726392296574210930770387303222520273899931508547690870328160931248142510182902410) row0_11
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_9 : Nat.Prime 1174461959561361639059963545863176806833049081080241814199950170623522337252553235382353716868341127674469299616006235254931759049961462953021813333193513368242908712649267 := by
  apply elementary_prime_step 439401718972243709915171768811301501510004981520090657365751071240013533884126231717088385838126339174645229709259771237513592087508765419644311893162237243098074363481460 (a := 1174461959561361639059963545863176806833049081080241814199950170623522337252553235382353716868341127674469299616006235254931759049961462953021813333193513368240555852808755) (b := 1390483697106419712)
    (x := 88158538366996051001641170652015217790203088101398249273650100297699235645918352310438478449519399341910880920069920950822756717543724435599281640165272307150624486184153) (y := 432497129216684237851550641191762175296549197215699326989412546910466768498659326570381295933232384190521950411239476224465841764014929959900291517964004660273171882858559) (dinv := 204765096249399370137921781104320577606156630426421482239681203974478677595576010941196695458317658601291867946550685601739224382349109770107872148314014246094497269799008) row0_10
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_8 : Nat.Prime 2819883164906829295382972473617487513206150843673660595894080359667077131743380318153033476069057393794911007473762907828787837773198097170967087967190484042750403521715422587 := by
  apply elementary_prime_step 2198525865948444785904515422891946054132528617081336452419380342632055257242367629390534856342430217873775147917432095050813572854025114300793915815942447799955140268904311875 (a := 995256941531741205725937480647295032284195686800546436886493267093496942441078529718314671702841299559640790627437759467285349484717002165530558701083885318337440046130898731) (b := 2351848274703433506593600676301076772985101262875628320761560036381003648431361018049637519583651438410802467425722504445003688780928423722239718041517618256093691135056123382)
    (x := 1419438916856477467367124361608933744043065479793591602140349698618582733417380092119440983068506169230817606080105731477689208620164891591330836749888676505410634532980542919) (y := 1053690106820649519643114413165092531557228244438329262052513934626175113857774375310866589727928951215208602717794734477246979951410156162181440744294917867678997437174950780) (dinv := 2638566969622955894014573706111598018847923327702772139229702301085752800491927594749573993387744898715930489538748347427375053421382029708357555536036937290867286794923105905) row0_9
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_7 : Nat.Prime 122301152745174093370054899153264050935263968240970333704522159279120802280842147778615214253242080408253694753554279583358245316739779891085086111963747722946182766773360278417323 := by
  apply elementary_prime_step 64862011718714165322090018837068473897512968766171566710067414695291959842589561694817261570625464006991571948810756637653434686985492786914517862981347040515841544259365537681392 (a := 0) (b := 76300163638901050816291638034417186567872970495711936748185975639221637297055516498487050723638631032136263321698191475984733456028645799093512150761794024083838187679171529752158)
    (x := 40426850014942391856615332052336410950385019866341290730077312946183087944616886066824019771551518429575516788247435222497153112067610101993351092537204968765647568159338668898664) (y := 23318804934539224576199112529640498058671201565133199978808856392788430871981505394723509504534870203289120576402017418589370195370094400942155026547659340991909875179717922025487) (dinv := 81767479085191569512670136558598471675132705029422630020972880367738947875589480248235716276243086448520664358686980547610780416738215419488124300606109441321843728350211494183257) row0_8
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_6 : Nat.Prime 941587402398639456799049914463543433346777146689612526416088265128005122700032632586475138396519655748991988003773980688490148894584413224987501852635537137794472170224335945266503731341 := by
  apply elementary_prime_step 262071954725968327979002045449618686451546490098454198298279226948652149150812810303911090531676033463603790647436477023802370608999780122663480137999944654135324481175269736726910563708 (a := 0) (b := 453599664011868713300886057583739966286018703979076829477549886299997837069887016113066332216734066426352190918715114283669580068708007994960602803756400570656502996547041061620447197152)
    (x := 512211899094622183310048851221913382858242202380391276347702635551273339462295388578914664618576211749959738354982161109047287315327489659176842520758015869198586022068825543525836484880) (y := 576685103630569943627276531553397352373879111154144583680018770967205171046805742413700607480308007754175698504270281406956128645288483613065453169417296410060336643026434663550222039053) (dinv := 226450330485497905489363133697379225466730217864481935412001973408838683687603684511368703759692693182565488379381306020739890164788530818986001156685869968094725407172515251445694274765) row0_7
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_5 : Nat.Prime 106399376471046258618292640334380407968185817575926215485017973959464578865103687482271690638824643296085583716113818031443121669134489176834014493299899160761864910301084526715332414335599 := by
  apply elementary_prime_step 73823945372226286674847880737099331909283613401519775484507536226377580446316724540242256987201379262991017115414742122292026887856493413211043056188723805064357010193249048021766759803546 (a := 106399376471046258618292640334380407968185817575926215485017973959464578865103687482271690638824643296085583716113818031443121669134489176834014493299898953984185801973055826521313201023599) (b := 36191251243309190333816863458093815778056469479424000)
    (x := 85417460782854406441432157157636434423988689615475705931797431679860290059485330956833464678192924726642181727137184639598797686361175977721951231504325676489644774084718840850284397080116) (y := 19124859835303558429427703107895615172473123262245383063005689098710335105857946647726378848188336604879553177184841681566079762366928810764311466430279416415809992948501979079061241983660) (dinv := 68445126478944906447316628960307787560563150646195888636164024119954211625295068228801186438049060799076452751645149280511996620610986360283197426957834698055736143250597180324862111262546) row0_6
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_4 : Nat.Prime 13697004531870726964450048175525458678560496668184133571817333823749794166462527896967799279317167410144207882121228265263939899970676014948069971241581580275004773764537146161847928083065825817 := by
  apply elementary_prime_step 10954507171773251998469485072203367728778951448559252992064294331718168428808521670520973499382547370842836971648046990822296981710750404536011037725957662056320302792391219950632036488468780551 (a := 6344012490715648997985262617377872244495244334713773889284997325128999581927993323832624969671338017543082763399346608128586594682573465124596246462023141414696760456261527321183518279148077141) (b := 6810237698665360514083193815015939242422147940147548334648966433375234569063648104288949824290953765424347087436986530946237771275455814606104899998733726748534262281587329823950419305116427479)
    (x := 13534733763417173237607193338917423858731375571465973524224554788668863865329384298687363407584421363806058261220548463782940521502152139757153425052516874310324095139421178039263291130101829609) (y := 6718328105685440408215833010966444504730370317677883657680018794424545692106840251660003337208534222358881517213512737201883698373143005922602714646742036413439406999574558215715787790998783404) (dinv := 7338513407880861253782716494533561555660710024765693708522878657746057741381095315979900160185763202758309132298363334788817280762562313062341062215499903517016226421682298767428382581207110484) row0_5
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_3 : Nat.Prime 3177705051394008655752411176721906413426035227018718988661621447109952246619306472096529432801582731441650707747402652388591970122763533500278475489108189256263675833939848153092266526207155455069 := by
  apply elementary_prime_step 1805501357623740782233297649525362025595403127885146674983640237810132122446522046226881142255202081145824645046076966543409722525452855055912148639797306148240731928844493378109841956798023868707 (a := 3177705051394008655752411176721906413426035227018718988661621447109952246619306472096529432801582731441650707747402652388591970122763533500278475489108189256263675833939848153092266526207155455068) (b := 0)
    (x := 65920378961571960936423576387906209574573443550894343383396242263673483198109744248721369004766503180088996655647558825849936835439138750325562681467622624562076081333329704344218691611310603146) (y := 2655483735934389832961644350231368788974038592330582333257383568169009134457867638354897414619104251192822970736565058035673119445415255597964297748663803749598271000452973114637520365774374178578) (dinv := 794426262848502163938102794180476603356508806754679747165405361777488061654826618024132358200395682860412676936850663097147992530690883375069618872277047314065918958484962038273066631551788863767) row0_4
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_2 : Nat.Prime 168604581239894147662104883661216943627406632696295403331801507713628112272475134380380916563246057513656423565602360807379161445340349713019236553322803170270356282028063131810256353291866606284175904591 := by
  apply elementary_prime_step 10708020411418174708679900535422202550712196635137730894401865769042903653721002942537663309456940929286236731238481696691991261123229104592381549495120094452474523142400816482052351104282921749955740826 (a := 168604581239894147662104883661216943627406632696295403331801507713628112272475134380380916563246057513656423565602360807379161445340349713019236553322803170270356282028063131810256353291866606284124236716) (b := 175774110750)
    (x := 130370670588386843739441790497005473347718899265242944291658837369587835604539064250159533302037498932201171819412434380331194112349954547951941533833198715812049080032836265744794983668036893927775912969) (y := 145274247448010924234212614192366636588577549245217635974955942626141166986950064878357427105333933095720377865369309428137001519624172369376683399396105623442465115562356920890615649085220719999404920242) (dinv := 162131892943859079577077446600791528352559426982048798195060277783415071396268140529362289138149531170076466602535357935940181086311973581148622777382176687349232420576816612155137602874281536346533002985) row0_3
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_1 : Nat.Prime 30263847914236039928757178197653796513344980942454239716445043428565391640460196720740852999436414339471177032014802003337756449488792652249472116573902633629835614211084638934717047524773971730468518755057543 := by
  apply elementary_prime_step 19081727216624246945264511208951193626819605102594206634593141310991830158349316896309392395979799253405835528239349977634763597203199317290399162725481653913581884868133950910048983142206098066977999191161469 (a := 10358495576210730348302789581366100128231436476777794168132134570092822785288712747940600489450110666836014010145134675170134345826712028536479253934073996597896203993394333486268008339856575455561982959479686) (b := 9032238618900282576156366125441103471156365152937424418473872717826908204455241718114328210402862260576241903621383401509228794153211494896529645742051572508630108877159510773500087065008727607794869277689961)
    (x := 3013513223401454670489875613678853270952353483071565373053408229574488680470787001323009235689877121155425848636009602058626710309526157833094510930139494651176511478585858726516619403358364607224375536773216) (y := 1207359116307211929817223372299575508934117323339470902135356646608445772278917305608914480067876016024714897105070633418134684141267995148987438877323113598928776707361332943088350807087807442701336334688219) (dinv := 12573305527894525195152820965647197247645380363048347727957240296063965997646309362430599064467137952644297376658529575553306373813969182376184599486107219645837817852556451692822861505687436196098107780855907) row0_2
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_0 : Nat.Prime 60527695828472079857514356395307593026689961884908479432890086857130783280920393441481705998872828678942792969903603722211647617776356235327846509184577294516930086089030288293837051031757576237767023268050109 := by
  apply elementary_prime_step 24811548004105098147610948148575696329954648617873812434851714220449964180867350420501731316574542632971002509360835685579607154663836864526062586565168213519314615377008566030628841385560287170251219346851926 (a := 47471070837443979913467717697824453461132784143723723951123543185099659454136341534996321778735584211788157463243628633575229263116537773970439506903712707447823257768009167196971110140399046227288104976981039) (b := 12517975107712325992796067394827911708263966957598746259820422141870156066990121264595551997882610011252636200735758648530586419603392811676808603119782226822327003105684653194793113071045230356861505987760837)
    (x := 27773496578552521396587598200903023413535753727159696037869722286188939792296363719018598329611927281517673687813935677493915290894681146357108202546539742243016020189906550298830750987003144885125850652087108) (y := 38418438595938252831743731310467294824467805528546148679193626214566582052542474525291400655764945676018440674431292758239150300717118165664297060877677011896294688387381952192355198506659248609721132425987993) (dinv := 35989263199643748584439342313660316210950536954646619822201903127620441667031414665401063087991170109382225121324898206181875096573935684191620245049374152350303582121464934354142441713523389329421481454114602) row0_1
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_11 : Nat.Prime 47715721282151531213923 := by
  apply elementary_prime_step 47613398906953135125051 (a := 0) (b := 31621548785588439252917)
    (x := 40219171177789958841743) (y := 40265078045280848667885) (dinv := 29202165447731291137896) leaf106477171368495091
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_10 : Nat.Prime 12764550021850514894232201889290313 := by
  apply elementary_prime_step 11860512188286221605526033333118000 (a := 0) (b := 2670940911446805817264228793317100)
    (x := 5689274184563938629469240537265235) (y := 5249849225659179709843136970273635) (dinv := 539738024324104760740298426577573) row1_11
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_9 : Nat.Prime 507468778347830492872672722904439840310625171 := by
  apply elementary_prime_step 240415280003610565135380532693139577105351598 (a := 0) (b := 448815491037402304791516010791357009810640748)
    (x := 251488079350850122952790569915532021581549298) (y := 462961316798976250394200100149802294319097354) (dinv := 276090175496847170261438494323804556974827975) row1_10
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_8 : Nat.Prime 795203575671050382331478683539726386330137777909 := by
  apply elementary_prime_step 403541609159432069953028971388166748373025211347 (a := 0) (b := 550207673431106388900355996953869314373677468294)
    (x := 763745349646728120448256372052917745229728947394) (y := 131420521919331985270830110854921943845344174689) (dinv := 361759252903741133733658618141252380177982013774) row1_9
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_7 : Nat.Prime 1590407151342100764662958599044131554740680017933 := by
  apply elementary_prime_step 1193885898879004489581965208288250889203761845590 (a := 836864670621280863679709686722384138821834907286) (b := 0)
    (x := 183543343265450809679025031763197163428031009258) (y := 1586307980435462849284982522240099037878870706729) (dinv := 1004419743326370598251406721202661812075798735788) row1_8
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_6 : Nat.Prime 4787888412042079080530298911211368543452073539493842378577 := by
  apply elementary_prime_step 3859096339139512280455069495401142453279279536164649416148 (a := 1) (b := 0)
    (x := 4413741481486909464240802548150336377643738027429585847129) (y := 2058131391196009574816841528613216898823067705116573173245) (dinv := 3590916309031559310397724183408526407589055154620381783933) row1_7
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_5 : Nat.Prime 48835873850132207854097959773649648591133798184310137293458820648201 := by
  apply elementary_prime_step 35332818242451124062141446909105503146984407379812792293515091179230 (a := 1) (b := 0)
    (x := 43579763938646704518449779093789135111129909566981123237249478131159) (y := 18511529183742479989691562985050982141155166096164371320506129436797) (dinv := 36626905387599155890573469830237236443350348638232602970094115486151) row1_6
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_4 : Nat.Prime 6783094446273771306671085322467622252484926611266102014654418091964381206701 := by
  apply elementary_prime_step 791988612009824936463820091154717249956086404800680577018290683248050628993 (a := 1) (b := 0)
    (x := 1161084881764442925299011724006807652878740124261178108597388246681021090350) (y := 3247240803266666417672459010587922454962833239521881998815224807841468419293) (dinv := 5087320834705328480003313991850716689363694958449576510990813568973285905026) row1_5
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_3 : Nat.Prime 762012830094395468591429725126012683844202635212503728169300267885031851164388293 := by
  apply elementary_prime_step 569078684359066464940015364362329876696005190311749571964735387151999877964063262 (a := 1) (b := 0)
    (x := 302852996613632987135287310894025336197113425664421444696264651258129270112637915) (y := 27268052350917568640752897458840519564943247826996059162659730347190413714465589) (dinv := 571509622570796601443572293844509512883151976409377796126975200913773888373291220) row1_4
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_2 : Nat.Prime 8896165677682558246978992505386059882107682074724477286772420951180418769470895239321073941 := by
  apply elementary_prime_step 5412971109660092626549047422469305398255637464163192175711746350373351267633537832393747888 (a := 1967552307894556836246931740917599296100847955447922974118040296175102971149010373306256414) (b := 0)
    (x := 6924946983489171688835756235842127782690154924273088825905506239740309026004692593987134063) (y := 4810987246177001993883193314418263891837529890028935401892959768321556237410621024279219473) (dinv := 4939970915814918332551229187922429765079053026224219386915720549633985127522700212987101074) row1_3
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_1 : Nat.Prime 30170927539862554140564358495582859942343082705647384030875191999572552587618145664452304040532835705561 := by
  apply elementary_prime_step 2211874357112001333413696005054539076930548555909776838965994791372954306694977669964440299888346386928 (a := 23773941136437724128116889844639090661509938323904117339525794790303862362880595956462871107461001820918) (b := 17863157045979361161328503063157031941431538408114100585483633537761203654979420824028689826801656967543)
    (x := 23664984994223977710258021443853623566962280377932251846687806600975949064162212126961414664576150756006) (y := 24202930157754347420495840786627081245923242892110683838594683247257212594223296670872964409264668733472) (dinv := 2368437923508325189160506780690621680949481029812996978921555388522245658107959421272750370031045629992) row1_2
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_0 : Nat.Prime 36777433945810360268546116357574967050976738922674152974471005202953646799279990867415729925774964986241301144417182974837121 := by
  apply elementary_prime_step 24489053183765366078040050808436324789252151094905317361737052830782910666967415204678031571165275566391071184490623268375931 (a := 36777433945810360268546116357574967050976738922674152974471005202953646799279990867415729925774964986241301144417182824309121) (b := 629407744000)
    (x := 13935093530950045900185696267458257907304343687800831255128921235129951214564005490997638377195178953866204925077308582592850) (y := 30160960205656902078854590607796893416248923298245079852408262694364950647419356709318088066948043589289825570179129137838003) (dinv := 8936540056744281180911324170824272202270559960708492896791802004297065308793082287084373628632587495653087088132803328655408) row1_1
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_8 : Nat.Prime 1026820644489787712929082519587 := by
  apply elementary_prime_step 858802263440293069727909197079 (a := 0) (b := 1)
    (x := 232387851162145237703752091571) (y := 123223735703410726794033954171) (dinv := 874699067528337681384033257426) leaf303123352990662517
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_7 : Nat.Prime 957033794912656691479102802426372506369 := by
  apply elementary_prime_step 227141564753450188792006671549013041420 (a := 0) (b := 507054379848976005203156207565337814576)
    (x := 523499824422990864382737879755901598345) (y := 23159138159675154694663591637846841187) (dinv := 140877830339375770030028377121731717779) row2_8
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_6 : Nat.Prime 864201516806128992406912099015365427533997 := by
  apply elementary_prime_step 682920252156864668213003094958440580798353 (a := 0) (b := 85837228596424976214971293489346918020291)
    (x := 452473614024661227893777203520302465375419) (y := 717275737655031262721399153078933171792781) (dinv := 196401101518496254307928553268547786994143) row2_7
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_5 : Nat.Prime 72592927411714835362189824828037728677446279 := by
  apply elementary_prime_step 65078688526508323943448956004963339279418615 (a := 0) (b := 1)
    (x := 45270217158824107367767390994138120838980428) (y := 71948134029205066020203805683809364683011074) (dinv := 21509015529396988255463651800900067756280379) row2_6
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_4 : Nat.Prime 227271322948195707777982165716428357061550844229789542659 := by
  apply elementary_prime_step 171178987700826600146121730502569595266055490294882183177 (a := 227271322948195707777982165716428292059838862172694374659) (b := 227271322948195707777975786970433306645910315325532006659)
    (x := 88383882572956697369998653181846781009918421016540756996) (y := 18158610393498890650746487854340191735889442491943922404) (dinv := 99304033890578295714180234868006474078091255815695923309) row2_5
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_3 : Nat.Prime 13647188400393255860652273086936234930483857848199654827960493 := by
  apply elementary_prime_step 10227947675240696405177469900228111725771829741980796843975079 (a := 0) (b := 1)
    (x := 6849697003885463651377412598763317801696667621886709440433290) (y := 11261975810998011450762858627060517410175288274797218836881925) (dinv := 4043611377894298032785858692425551090513735658725823652729035) row2_4
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_2 : Nat.Prime 62214196645014031260388393392046473570514549809509365556499509385175280785313 := by
  apply elementary_prime_step 17304365554953064365975232427868515268168578063011132772577411240856833239379 (a := 1) (b := 0)
    (x := 38782727296906287158348762109219128847411557091930143166038039785428274154809) (y := 11548371555198376419345387646519635406870355426248869132793539406017369074241) (dinv := 46660647483760523445291295044034855177885912357132024167374632038881460588985) row2_3
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_1 : Nat.Prime 17668831847183984877950303723341198494017864884269900372720353555123873601351337 := by
  apply elementary_prime_step 5592918604492286615496424090837478777481288818562499747687373668317233586405959 (a := 12253034615542242223513767948099308284124637902026482880395070509928793480274145) (b := 13096710118917659519795047313295929388852507758414498162050034210715005369402261)
    (x := 4262238406708462014689659182033282627293272299835850837131438841926780994577236) (y := 7278606946719216111888807372086426897059631888592047265369571892238101694917024) (dinv := 5244595611175751134316378074488242558763749029294229662701020789983148064172254) row2_2
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_0 : Nat.Prime 398153873699029074292271934118695327696998101638696014286587301772964347355284277929851791 := by
  apply elementary_prime_step 184740821957875132462400853355182254419070741580888910340203072260144784797551334701931526 (a := 297820717641511366086112844321830744682095412296844682797889683376861927230312627297608355) (b := 246709873348554516480048676253253121858032678024057113484106994263953732868023769102198621)
    (x := 191134910446615507152249360612153004021949374595207138299222861123509054891269745048376573) (y := 315293747461816909289840015687501954829301128976339135139718020776964206833336694377886731) (dinv := 261122078202428320481378029018893544694972597922421121061750414320827641059966667080911853) row2_1
    <;> decide +kernel

end Hex.ECPP

/- License for the Hex ECPP portions adapted above.
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for describing the origin of the Work and
      reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may accept and charge a
      fee for acceptance of support, warranty, indemnity, or other liability
      obligations and/or rights consistent with this License. However, in
      accepting such obligations, You may act only on Your own behalf
      and on Your sole responsibility, not on behalf of any other Contributor,
      and only if You agree to indemnify, defend, and hold each Contributor
      harmless for any liability incurred by, or claims asserted against,
      such Contributor by reason of your accepting any such warranty or
      additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
   implied. See the License for the specific language governing permissions and
   limitations under the License.

-/

namespace Murthy
open OMA.S_oeis_a077214
private theorem prod1_0 : Squarefree 36777433945810360268546116357574967050976738922674152974471005202953646799279990867415729925774964986241301144417182974837121 ∧ (Nat.primeFactors 36777433945810360268546116357574967050976738922674152974471005202953646799279990867415729925774964986241301144417182974837121).card = 1 := sf_atom Hex.ECPP.row1_0
private theorem prod1_1 : Squarefree 73554867891620720537092232715149934101953477845348305948942010405907293598559981734831459851549929972482602288834365949674242 ∧ (Nat.primeFactors 73554867891620720537092232715149934101953477845348305948942010405907293598559981734831459851549929972482602288834365949674242).card=2 := sf_cons (p:=2) (x:=36777433945810360268546116357574967050976738922674152974471005202953646799279990867415729925774964986241301144417182974837121) (by norm_num1) (by decide) prod1_0
private theorem prod1_2 : Squarefree 220664603674862161611276698145449802305860433536044917846826031217721880795679945204494379554649789917447806866503097849022726 ∧ (Nat.primeFactors 220664603674862161611276698145449802305860433536044917846826031217721880795679945204494379554649789917447806866503097849022726).card=3 := sf_cons (p:=3) (x:=73554867891620720537092232715149934101953477845348305948942010405907293598559981734831459851549929972482602288834365949674242) (by norm_num1) (by decide) prod1_1
private theorem prod1_3 : Squarefree 1103323018374310808056383490727249011529302167680224589234130156088609403978399726022471897773248949587239034332515489245113630 ∧ (Nat.primeFactors 1103323018374310808056383490727249011529302167680224589234130156088609403978399726022471897773248949587239034332515489245113630).card=4 := sf_cons (p:=5) (x:=220664603674862161611276698145449802305860433536044917846826031217721880795679945204494379554649789917447806866503097849022726) (by norm_num1) (by decide) prod1_2
private theorem prod1_4 : Squarefree 7723261128620175656394684435090743080705115173761572124638911092620265827848798082157303284412742647110673240327608424715795410 ∧ (Nat.primeFactors 7723261128620175656394684435090743080705115173761572124638911092620265827848798082157303284412742647110673240327608424715795410).card=5 := sf_cons (p:=7) (x:=1103323018374310808056383490727249011529302167680224589234130156088609403978399726022471897773248949587239034332515489245113630) (by norm_num1) (by decide) prod1_3
private theorem prod1_5 : Squarefree 84955872414821932220341528785998173887756266911377293371028022018822924106336778903730336128540169118217405643603692671873749510 ∧ (Nat.primeFactors 84955872414821932220341528785998173887756266911377293371028022018822924106336778903730336128540169118217405643603692671873749510).card=6 := sf_cons (p:=11) (x:=7723261128620175656394684435090743080705115173761572124638911092620265827848798082157303284412742647110673240327608424715795410) (by norm_num1) (by decide) prod1_4
private theorem prod1_6 : Squarefree 1104426341392685118864439874217976260540831469847904813823364286244698013382378125748494369671022198536826273366848004734358743630 ∧ (Nat.primeFactors 1104426341392685118864439874217976260540831469847904813823364286244698013382378125748494369671022198536826273366848004734358743630).card=7 := sf_cons (p:=13) (x:=84955872414821932220341528785998173887756266911377293371028022018822924106336778903730336128540169118217405643603692671873749510) (by norm_num1) (by decide) prod1_5
private theorem prod1_7 : Squarefree 18775247803675647020695477861705596429194134987414381834997192866159866227500428137724404284407377375126046647236416080484098641710 ∧ (Nat.primeFactors 18775247803675647020695477861705596429194134987414381834997192866159866227500428137724404284407377375126046647236416080484098641710).card=8 := sf_cons (p:=17) (x:=1104426341392685118864439874217976260540831469847904813823364286244698013382378125748494369671022198536826273366848004734358743630) (by norm_num1) (by decide) prod1_6
private theorem prod1_8 : Squarefree 356729708269837293393214079372406332154688564760873254864946664457037458322508134616763681403740170127394886297491905529197874192490 ∧ (Nat.primeFactors 356729708269837293393214079372406332154688564760873254864946664457037458322508134616763681403740170127394886297491905529197874192490).card=9 := sf_cons (p:=19) (x:=18775247803675647020695477861705596429194134987414381834997192866159866227500428137724404284407377375126046647236416080484098641710) (by norm_num1) (by decide) prod1_7
private theorem prod1_9 : Squarefree 8204783290206257748043923825565345639557836989500084861893773282511861541417687096185564672286023912930082384842313827171551106427270 ∧ (Nat.primeFactors 8204783290206257748043923825565345639557836989500084861893773282511861541417687096185564672286023912930082384842313827171551106427270).card=10 := sf_cons (p:=23) (x:=356729708269837293393214079372406332154688564760873254864946664457037458322508134616763681403740170127394886297491905529197874192490) (by norm_num1) (by decide) prod1_8
private theorem prod1_10 : Squarefree 237938715415981474693273790941395023547177272695502460994919425192843984701112925789381375496294693474972389160427100987974982086390830 ∧ (Nat.primeFactors 237938715415981474693273790941395023547177272695502460994919425192843984701112925789381375496294693474972389160427100987974982086390830).card=11 := sf_cons (p:=29) (x:=8204783290206257748043923825565345639557836989500084861893773282511861541417687096185564672286023912930082384842313827171551106427270) (by norm_num1) (by decide) prod1_9
private theorem prod1_11 : Squarefree 7376100177895425715491487519183245729962495453560576290842502180978163525734500699470822640385135497724144063973240130627224444678115730 ∧ (Nat.primeFactors 7376100177895425715491487519183245729962495453560576290842502180978163525734500699470822640385135497724144063973240130627224444678115730).card=12 := sf_cons (p:=31) (x:=237938715415981474693273790941395023547177272695502460994919425192843984701112925789381375496294693474972389160427100987974982086390830) (by norm_num1) (by decide) prod1_10
private theorem prod1_12 : Squarefree 272915706582130751473185038209780092008612331781741322761172580696192050452176525880420437694250013415793330367009884833207304453090282010 ∧ (Nat.primeFactors 272915706582130751473185038209780092008612331781741322761172580696192050452176525880420437694250013415793330367009884833207304453090282010).card=13 := sf_cons (p:=37) (x:=7376100177895425715491487519183245729962495453560576290842502180978163525734500699470822640385135497724144063973240130627224444678115730) (by norm_num1) (by decide) prod1_11
private theorem prod1_13 : Squarefree 11189543969867360810400586566600983772353105603051394233208075808543874068539237561097237945464250550047526545047405278161499482576701562410 ∧ (Nat.primeFactors 11189543969867360810400586566600983772353105603051394233208075808543874068539237561097237945464250550047526545047405278161499482576701562410).card=14 := sf_cons (p:=41) (x:=272915706582130751473185038209780092008612331781741322761172580696192050452176525880420437694250013415793330367009884833207304453090282010) (by norm_num1) (by decide) prod1_12
private theorem prod1_14 : Squarefree 481150390704296514847225222363842302211183540931209952027947259767386584947187215127181231654962773652043641437038426960944477750798167183630 ∧ (Nat.primeFactors 481150390704296514847225222363842302211183540931209952027947259767386584947187215127181231654962773652043641437038426960944477750798167183630).card=15 := sf_cons (p:=43) (x:=11189543969867360810400586566600983772353105603051394233208075808543874068539237561097237945464250550047526545047405278161499482576701562410) (by norm_num1) (by decide) prod1_13
private theorem prod1_15 : Squarefree 22614068363101936197819585451100588203925626423766867745313521209067169492517799110977517887783250361646051147540806067164390454287513857630610 ∧ (Nat.primeFactors 22614068363101936197819585451100588203925626423766867745313521209067169492517799110977517887783250361646051147540806067164390454287513857630610).card=16 := sf_cons (p:=47) (x:=481150390704296514847225222363842302211183540931209952027947259767386584947187215127181231654962773652043641437038426960944477750798167183630) (by norm_num1) (by decide) prod1_14
private theorem prod1_16 : Squarefree 1198545623244402618484438028908331174808058200459643990501616624080559983103443352881808448052512269167240710819662721559712694077238234454422330 ∧ (Nat.primeFactors 1198545623244402618484438028908331174808058200459643990501616624080559983103443352881808448052512269167240710819662721559712694077238234454422330).card=17 := sf_cons (p:=53) (x:=22614068363101936197819585451100588203925626423766867745313521209067169492517799110977517887783250361646051147540806067164390454287513857630610) (by norm_num1) (by decide) prod1_15
private theorem prod1_17 : Squarefree 70714191771419754490581843705591539313675433827118995439595380820753039003103157820026698435098223880867201938360100572023048950557055832810917470 ∧ (Nat.primeFactors 70714191771419754490581843705591539313675433827118995439595380820753039003103157820026698435098223880867201938360100572023048950557055832810917470).card=18 := sf_cons (p:=59) (x:=1198545623244402618484438028908331174808058200459643990501616624080559983103443352881808448052512269167240710819662721559712694077238234454422330) (by norm_num1) (by decide) prod1_16
private theorem prod1_18 : Squarefree 4313565698056605023925492466041083898134201463454258721815318230065935379189292627021628604540991656732899318239966134893405985983980405801465965670 ∧ (Nat.primeFactors 4313565698056605023925492466041083898134201463454258721815318230065935379189292627021628604540991656732899318239966134893405985983980405801465965670).card=19 := sf_cons (p:=61) (x:=70714191771419754490581843705591539313675433827118995439595380820753039003103157820026698435098223880867201938360100572023048950557055832810917470) (by norm_num1) (by decide) prod1_17
private theorem prod1_19 : Squarefree 289008901769792536603007995224752621174991498051435334361626321414417670405682606010449116504246441001104254322077731037858201060926687188698219699890 ∧ (Nat.primeFactors 289008901769792536603007995224752621174991498051435334361626321414417670405682606010449116504246441001104254322077731037858201060926687188698219699890).card=20 := sf_cons (p:=67) (x:=4313565698056605023925492466041083898134201463454258721815318230065935379189292627021628604540991656732899318239966134893405985983980405801465965670) (by norm_num1) (by decide) prod1_18
private theorem prod1_20 : Squarefree 20519632025655270098813567660957436103424396361651908739675468820423654598803465026741887271801497311078402056867518903687932275325794790397573598692190 ∧ (Nat.primeFactors 20519632025655270098813567660957436103424396361651908739675468820423654598803465026741887271801497311078402056867518903687932275325794790397573598692190).card=21 := sf_cons (p:=71) (x:=289008901769792536603007995224752621174991498051435334361626321414417670405682606010449116504246441001104254322077731037858201060926687188698219699890) (by norm_num1) (by decide) prod1_19
private theorem prod1_21 : Squarefree 1497933137872834717213390439249892835549980934400589337996309223890926785712652946952157770841509303708723350151328879969219056098783019699022872704529870 ∧ (Nat.primeFactors 1497933137872834717213390439249892835549980934400589337996309223890926785712652946952157770841509303708723350151328879969219056098783019699022872704529870).card=22 := sf_cons (p:=73) (x:=20519632025655270098813567660957436103424396361651908739675468820423654598803465026741887271801497311078402056867518903687932275325794790397573598692190) (by norm_num1) (by decide) prod1_20
private theorem prod1_22 : Squarefree 118336717891953942659857844700741534008448493817646557701708428687383216071299582809220463896479234992989144661954981517568305431803858556222806943657859730 ∧ (Nat.primeFactors 118336717891953942659857844700741534008448493817646557701708428687383216071299582809220463896479234992989144661954981517568305431803858556222806943657859730).card=23 := sf_cons (p:=79) (x:=1497933137872834717213390439249892835549980934400589337996309223890926785712652946952157770841509303708723350151328879969219056098783019699022872704529870) (by norm_num1) (by decide) prod1_21
private theorem prod1_23 : Squarefree 9821947585032177240768201110161547322701224986864664289241799581052806933917865373165298503407776504418099006942263465958169350839720260166492976323602357590 ∧ (Nat.primeFactors 9821947585032177240768201110161547322701224986864664289241799581052806933917865373165298503407776504418099006942263465958169350839720260166492976323602357590).card=24 := sf_cons (p:=83) (x:=118336717891953942659857844700741534008448493817646557701708428687383216071299582809220463896479234992989144661954981517568305431803858556222806943657859730) (by norm_num1) (by decide) prod1_22
private theorem prod1_24 : Squarefree 874153335067863774428369898804377711720409023830955121742520162713699817118690018211711566803292108893210811617861448470277072224735103154817874892800609825510 ∧ (Nat.primeFactors 874153335067863774428369898804377711720409023830955121742520162713699817118690018211711566803292108893210811617861448470277072224735103154817874892800609825510).card=25 := sf_cons (p:=89) (x:=9821947585032177240768201110161547322701224986864664289241799581052806933917865373165298503407776504418099006942263465958169350839720260166492976323602357590) (by norm_num1) (by decide) prod1_23
private theorem prod1_25 : Squarefree 84792873501582786119551880184024638036879675311602646809024455783228882260512931766536021979919334562641448726932560501616876005799305006017333864601659153074470 ∧ (Nat.primeFactors 84792873501582786119551880184024638036879675311602646809024455783228882260512931766536021979919334562641448726932560501616876005799305006017333864601659153074470).card=26 := sf_cons (p:=97) (x:=874153335067863774428369898804377711720409023830955121742520162713699817118690018211711566803292108893210811617861448470277072224735103154817874892800609825510) (by norm_num1) (by decide) prod1_24
private theorem prod1_26 : Squarefree 8564080223659861398074739898586488441724847206471867327711470034106117108311806108420138219971852790826786321420188610663304476585729805607750720324767574460521470 ∧ (Nat.primeFactors 8564080223659861398074739898586488441724847206471867327711470034106117108311806108420138219971852790826786321420188610663304476585729805607750720324767574460521470).card=27 := sf_cons (p:=101) (x:=84792873501582786119551880184024638036879675311602646809024455783228882260512931766536021979919334562641448726932560501616876005799305006017333864601659153074470) (by norm_num1) (by decide) prod1_25
private theorem prod1_27 : Squarefree 882100263036965724001698209554408309497659262266602334754281413512930062156116029167274236657100837455158991106279426898320361088330169977598324193451060169433711410 ∧ (Nat.primeFactors 882100263036965724001698209554408309497659262266602334754281413512930062156116029167274236657100837455158991106279426898320361088330169977598324193451060169433711410).card=28 := sf_cons (p:=103) (x:=8564080223659861398074739898586488441724847206471867327711470034106117108311806108420138219971852790826786321420188610663304476585729805607750720324767574460521470) (by norm_num1) (by decide) prod1_26
private theorem prod1_28 : Squarefree 94384728144955332468181708422321689116249541062526449818708111245883516650704415120898343322309789607702012048371898678120278636451328187603020688699263438129407120870 ∧ (Nat.primeFactors 94384728144955332468181708422321689116249541062526449818708111245883516650704415120898343322309789607702012048371898678120278636451328187603020688699263438129407120870).card=29 := sf_cons (p:=107) (x:=882100263036965724001698209554408309497659262266602334754281413512930062156116029167274236657100837455158991106279426898320361088330169977598324193451060169433711410) (by norm_num1) (by decide) prod1_27
private theorem prod1_29 : Squarefree 10287935367800131239031806218033064113671199975815383030239184125801303314926781248177919422131767067239519313272536955915110371373194772448729255068219714756105376174830 ∧ (Nat.primeFactors 10287935367800131239031806218033064113671199975815383030239184125801303314926781248177919422131767067239519313272536955915110371373194772448729255068219714756105376174830).card=30 := sf_cons (p:=109) (x:=94384728144955332468181708422321689116249541062526449818708111245883516650704415120898343322309789607702012048371898678120278636451328187603020688699263438129407120870) (by norm_num1) (by decide) prod1_28
private theorem prod1_30 : Squarefree 1162536696561414830010594102637736244844845597267138282417027806215547274586726281044104894700889678598065682399796676018407471965171009286706405822708827767439907507755790 ∧ (Nat.primeFactors 1162536696561414830010594102637736244844845597267138282417027806215547274586726281044104894700889678598065682399796676018407471965171009286706405822708827767439907507755790).card=31 := sf_cons (p:=113) (x:=10287935367800131239031806218033064113671199975815383030239184125801303314926781248177919422131767067239519313272536955915110371373194772448729255068219714756105376174830) (by norm_num1) (by decide) prod1_29
private theorem prod1_31 : Squarefree 147642160463299683411345451034992503095295390852926561866962531389374503872514237692601321627012989181954341664774177854337748939576718179411713539484021126464868253484985330 ∧ (Nat.primeFactors 147642160463299683411345451034992503095295390852926561866962531389374503872514237692601321627012989181954341664774177854337748939576718179411713539484021126464868253484985330).card=32 := sf_cons (p:=127) (x:=1162536696561414830010594102637736244844845597267138282417027806215547274586726281044104894700889678598065682399796676018407471965171009286706405822708827767439907507755790) (by norm_num1) (by decide) prod1_30
private theorem prod1_32 : Squarefree 19341123020692258526886254085584017905483696201733379604572091612008060007299365137730773133138701582836018758085417298918245111084550081502934473672406767566897741206533078230 ∧ (Nat.primeFactors 19341123020692258526886254085584017905483696201733379604572091612008060007299365137730773133138701582836018758085417298918245111084550081502934473672406767566897741206533078230).card=33 := sf_cons (p:=131) (x:=147642160463299683411345451034992503095295390852926561866962531389374503872514237692601321627012989181954341664774177854337748939576718179411713539484021126464868253484985330) (by norm_num1) (by decide) prod1_31
private theorem prod1_33 : Squarefree 2649733853834839418183416809725010453051266379637473005826376550845104221000013023869115919240002116848534569857702169951799580218583361165902022893119727156664990545295031717510 ∧ (Nat.primeFactors 2649733853834839418183416809725010453051266379637473005826376550845104221000013023869115919240002116848534569857702169951799580218583361165902022893119727156664990545295031717510).card=34 := sf_cons (p:=137) (x:=19341123020692258526886254085584017905483696201733379604572091612008060007299365137730773133138701582836018758085417298918245111084550081502934473672406767566897741206533078230) (by norm_num1) (by decide) prod1_32
private theorem prod1_34 : Squarefree 368313005683042679127494936551776452974126026769608747809866340567469486719001810317807112774360294241946305210220601623300141650383087202060381182143642074776433685796009408733890 ∧ (Nat.primeFactors 368313005683042679127494936551776452974126026769608747809866340567469486719001810317807112774360294241946305210220601623300141650383087202060381182143642074776433685796009408733890).card=35 := sf_cons (p:=139) (x:=2649733853834839418183416809725010453051266379637473005826376550845104221000013023869115919240002116848534569857702169951799580218583361165902022893119727156664990545295031717510) (by norm_num1) (by decide) prod1_33
private theorem prod1_35 : Squarefree 54878637846773359189996745546214691493144777988671703423670084744552953521131269737353259803379683842049999476322869641871721105907079993106996796139402669141688619183605401901349610 ∧ (Nat.primeFactors 54878637846773359189996745546214691493144777988671703423670084744552953521131269737353259803379683842049999476322869641871721105907079993106996796139402669141688619183605401901349610).card=36 := sf_cons (p:=149) (x:=368313005683042679127494936551776452974126026769608747809866340567469486719001810317807112774360294241946305210220601623300141650383087202060381182143642074776433685796009408733890) (by norm_num1) (by decide) prod1_34
private theorem prod1_36 : Squarefree 8286674314862777237689508577478418415464861476289427216974182796427495981690821730340342230310332260149549920924753315922629886991969078959156516217049803040394981496724415687103791110 ∧ (Nat.primeFactors 8286674314862777237689508577478418415464861476289427216974182796427495981690821730340342230310332260149549920924753315922629886991969078959156516217049803040394981496724415687103791110).card=37 := sf_cons (p:=151) (x:=54878637846773359189996745546214691493144777988671703423670084744552953521131269737353259803379683842049999476322869641871721105907079993106996796139402669141688619183605401901349610) (by norm_num1) (by decide) prod1_35
private theorem prod1_37 : Squarefree 1301007867433456026317252846664111691227983251777440073064946699039116869125459011663433730158722164843479337585186270599852892257739145396587573046076819077342012094985733262875295204270 ∧ (Nat.primeFactors 1301007867433456026317252846664111691227983251777440073064946699039116869125459011663433730158722164843479337585186270599852892257739145396587573046076819077342012094985733262875295204270).card=38 := sf_cons (p:=157) (x:=8286674314862777237689508577478418415464861476289427216974182796427495981690821730340342230310332260149549920924753315922629886991969078959156516217049803040394981496724415687103791110) (by norm_num1) (by decide) prod1_36
private theorem prod1_38 : Squarefree 212064282391653332289712214006250205670161270039722731909586311943376049667449818901139698015871712869487132026385362107776021438011480699643774406510521509606747971482674521848673118296010 ∧ (Nat.primeFactors 212064282391653332289712214006250205670161270039722731909586311943376049667449818901139698015871712869487132026385362107776021438011480699643774406510521509606747971482674521848673118296010).card=39 := sf_cons (p:=163) (x:=1301007867433456026317252846664111691227983251777440073064946699039116869125459011663433730158722164843479337585186270599852892257739145396587573046076819077342012094985733262875295204270) (by norm_num1) (by decide) prod1_37
private theorem prod1_39 : Squarefree 35414735159406106492381939739043784346916932096633696228900914094543800294464119756490329568650576049204351048406355471998595580147917276840510325887257092104326911237606645148728410755433670 ∧ (Nat.primeFactors 35414735159406106492381939739043784346916932096633696228900914094543800294464119756490329568650576049204351048406355471998595580147917276840510325887257092104326911237606645148728410755433670).card=40 := sf_cons (p:=167) (x:=212064282391653332289712214006250205670161270039722731909586311943376049667449818901139698015871712869487132026385362107776021438011480699643774406510521509606747971482674521848673118296010) (by norm_num1) (by decide) prod1_38
private theorem prod1_40 : Squarefree 6126749182577256423182075574854574692016629252717629447599858138356077450942292717872827015376549656512352731374299496655757035365589688893408286378495476934048555644105949610730015060690024910 ∧ (Nat.primeFactors 6126749182577256423182075574854574692016629252717629447599858138356077450942292717872827015376549656512352731374299496655757035365589688893408286378495476934048555644105949610730015060690024910).card=41 := sf_cons (p:=173) (x:=35414735159406106492381939739043784346916932096633696228900914094543800294464119756490329568650576049204351048406355471998595580147917276840510325887257092104326911237606645148728410755433670) (by norm_num1) (by decide) prod1_39
private theorem prod1_41 : Squarefree 1096688103681328899749591527898968869870976636236455671120374606765737863718670396499236035752402388515711138915999609901380509330440554311920083261750690371194691460294964980320672695863514458890 ∧ (Nat.primeFactors 1096688103681328899749591527898968869870976636236455671120374606765737863718670396499236035752402388515711138915999609901380509330440554311920083261750690371194691460294964980320672695863514458890).card=42 := sf_cons (p:=179) (x:=6126749182577256423182075574854574692016629252717629447599858138356077450942292717872827015376549656512352731374299496655757035365589688893408286378495476934048555644105949610730015060690024910) (by norm_num1) (by decide) prod1_40
private theorem prod1_42 : Squarefree 198500546766320530854676066549713365446646771158798476472787803824598553333079341766361722471184832321343716143795929392149872188809740330457535070376874957186239154313388661438041757951296117059090 ∧ (Nat.primeFactors 198500546766320530854676066549713365446646771158798476472787803824598553333079341766361722471184832321343716143795929392149872188809740330457535070376874957186239154313388661438041757951296117059090).card=43 := sf_cons (p:=181) (x:=1096688103681328899749591527898968869870976636236455671120374606765737863718670396499236035752402388515711138915999609901380509330440554311920083261750690371194691460294964980320672695863514458890) (by norm_num1) (by decide) prod1_41
private theorem prod1_43 : Squarefree 37913604432367221393243128710995252800309533291330509006302470530498323686618154277375088991996302973376649783465022513900625588062660403117389198441983116822571678473857234334665975768697558358286190 ∧ (Nat.primeFactors 37913604432367221393243128710995252800309533291330509006302470530498323686618154277375088991996302973376649783465022513900625588062660403117389198441983116822571678473857234334665975768697558358286190).card=44 := sf_cons (p:=191) (x:=198500546766320530854676066549713365446646771158798476472787803824598553333079341766361722471184832321343716143795929392149872188809740330457535070376874957186239154313388661438041757951296117059090) (by norm_num1) (by decide) prod1_42
private theorem prod1_44 : Squarefree 7317325655446873728895923841222083790459739925226788238216376812386176471517303775533392175455286473861693408208749345182820738496093457801656115299302741546756333945454446226590533323358628763149234670 ∧ (Nat.primeFactors 7317325655446873728895923841222083790459739925226788238216376812386176471517303775533392175455286473861693408208749345182820738496093457801656115299302741546756333945454446226590533323358628763149234670).card=45 := sf_cons (p:=193) (x:=37913604432367221393243128710995252800309533291330509006302470530498323686618154277375088991996302973376649783465022513900625588062660403117389198441983116822571678473857234334665975768697558358286190) (by norm_num1) (by decide) prod1_43
private theorem prod1_45 : Squarefree 1441513154123034124592496996720750506720568765269677282928626232040076764888908843780078258564691435350753601417123621001015685483730411186926254713962640084710997787254525906638335064701649866340399229990 ∧ (Nat.primeFactors 1441513154123034124592496996720750506720568765269677282928626232040076764888908843780078258564691435350753601417123621001015685483730411186926254713962640084710997787254525906638335064701649866340399229990).card=46 := sf_cons (p:=197) (x:=7317325655446873728895923841222083790459739925226788238216376812386176471517303775533392175455286473861693408208749345182820738496093457801656115299302741546756333945454446226590533323358628763149234670) (by norm_num1) (by decide) prod1_44
private theorem prod1_46 : Squarefree 286861117670483790793906902347429350837393184288665779302796620175975276212892859912235573454373595634799966682007600579202121411262351826198324688078565376857488559663650655421028677875628323401739446768010 ∧ (Nat.primeFactors 286861117670483790793906902347429350837393184288665779302796620175975276212892859912235573454373595634799966682007600579202121411262351826198324688078565376857488559663650655421028677875628323401739446768010).card=47 := sf_cons (p:=199) (x:=1441513154123034124592496996720750506720568765269677282928626232040076764888908843780078258564691435350753601417123621001015685483730411186926254713962640084710997787254525906638335064701649866340399229990) (by norm_num1) (by decide) prod1_45
private theorem prod1_47 : Squarefree 60527695828472079857514356395307593026689961884908479432890086857130783280920393441481705998872828678942792969903603722211647617776356235327846509184577294516930086089030288293837051031757576237767023268050110 ∧ (Nat.primeFactors 60527695828472079857514356395307593026689961884908479432890086857130783280920393441481705998872828678942792969903603722211647617776356235327846509184577294516930086089030288293837051031757576237767023268050110).card=48 := sf_cons (p:=211) (x:=286861117670483790793906902347429350837393184288665779302796620175975276212892859912235573454373595634799966682007600579202121411262351826198324688078565376857488559663650655421028677875628323401739446768010) (by norm_num1) (by decide) prod1_46
private theorem prod2_0 : Squarefree 398153873699029074292271934118695327696998101638696014286587301772964347355284277929851791 ∧ (Nat.primeFactors 398153873699029074292271934118695327696998101638696014286587301772964347355284277929851791).card = 1 := sf_atom Hex.ECPP.row2_0
private theorem prod2_1 : Squarefree 88788313834883483567176641308469058076430576665429211185908968295371049460228393978356949393 ∧ (Nat.primeFactors 88788313834883483567176641308469058076430576665429211185908968295371049460228393978356949393).card=2 := sf_cons (p:=223) (x:=398153873699029074292271934118695327696998101638696014286587301772964347355284277929851791) (by norm_num1) (by decide) prod2_0
private theorem prod2_2 : Squarefree 20154947240518550769749097577022476183349740903052430939201335803049228227471845433087027512211 ∧ (Nat.primeFactors 20154947240518550769749097577022476183349740903052430939201335803049228227471845433087027512211).card=3 := sf_cons (p:=227) (x:=88788313834883483567176641308469058076430576665429211185908968295371049460228393978356949393) (by norm_num1) (by decide) prod2_1
private theorem prod2_3 : Squarefree 4615482918078748126272543345138147045987090666799006685077105898898273264091052604176929300296319 ∧ (Nat.primeFactors 4615482918078748126272543345138147045987090666799006685077105898898273264091052604176929300296319).card=4 := sf_cons (p:=229) (x:=20154947240518550769749097577022476183349740903052430939201335803049228227471845433087027512211) (by norm_num1) (by decide) prod2_2
private theorem prod2_4 : Squarefree 1075407519912348313421502599417188261714992125364168557622965674443297670533215256773224526969042327 ∧ (Nat.primeFactors 1075407519912348313421502599417188261714992125364168557622965674443297670533215256773224526969042327).card=5 := sf_cons (p:=233) (x:=4615482918078748126272543345138147045987090666799006685077105898898273264091052604176929300296319) (by norm_num1) (by decide) prod2_3
private theorem prod2_5 : Squarefree 257022397259051246907739121260707994549883117962036285271888796191948143257438446368800661945601116153 ∧ (Nat.primeFactors 257022397259051246907739121260707994549883117962036285271888796191948143257438446368800661945601116153).card=6 := sf_cons (p:=239) (x:=1075407519912348313421502599417188261714992125364168557622965674443297670533215256773224526969042327) (by norm_num1) (by decide) prod2_4
private theorem prod2_6 : Squarefree 61942397739431350504765128223830626686521831428850744750525199882259502525042665574880959528889868992873 ∧ (Nat.primeFactors 61942397739431350504765128223830626686521831428850744750525199882259502525042665574880959528889868992873).card=7 := sf_cons (p:=241) (x:=257022397259051246907739121260707994549883117962036285271888796191948143257438446368800661945601116153) (by norm_num1) (by decide) prod2_5
private theorem prod2_7 : Squarefree 15547541832597268976696047184181487298316979688641536932381825170447135133785709059295120841751357117211123 ∧ (Nat.primeFactors 15547541832597268976696047184181487298316979688641536932381825170447135133785709059295120841751357117211123).card=8 := sf_cons (p:=251) (x:=61942397739431350504765128223830626686521831428850744750525199882259502525042665574880959528889868992873) (by norm_num1) (by decide) prod2_6
private theorem prod2_8 : Squarefree 3995718250977498127010884126334642235667463779980874991622129068804913729382927228238846056330098779123258611 ∧ (Nat.primeFactors 3995718250977498127010884126334642235667463779980874991622129068804913729382927228238846056330098779123258611).card=9 := sf_cons (p:=257) (x:=15547541832597268976696047184181487298316979688641536932381825170447135133785709059295120841751357117211123) (by norm_num1) (by decide) prod2_7
private theorem prod2_9 : Squarefree 1050873900007082007403862525226010907980542974134970122796619945095692310827709861026816512814815978909417014693 ∧ (Nat.primeFactors 1050873900007082007403862525226010907980542974134970122796619945095692310827709861026816512814815978909417014693).card=10 := sf_cons (p:=263) (x:=3995718250977498127010884126334642235667463779980874991622129068804913729382927228238846056330098779123258611) (by norm_num1) (by decide) prod2_8
private theorem prod2_10 : Squarefree 282685079101905059991639019285796934246766060042306963032290765230741231612653952616213641947185498326633176952417 ∧ (Nat.primeFactors 282685079101905059991639019285796934246766060042306963032290765230741231612653952616213641947185498326633176952417).card=11 := sf_cons (p:=269) (x:=1050873900007082007403862525226010907980542974134970122796619945095692310827709861026816512814815978909417014693) (by norm_num1) (by decide) prod2_9
private theorem prod2_11 : Squarefree 76607656436616271257734174226450969180873602271465186981750797377530873767029221158993896967687270046517590954105007 ∧ (Nat.primeFactors 76607656436616271257734174226450969180873602271465186981750797377530873767029221158993896967687270046517590954105007).card=12 := sf_cons (p:=271) (x:=282685079101905059991639019285796934246766060042306963032290765230741231612653952616213641947185498326633176952417) (by norm_num1) (by decide) prod2_10
private theorem prod2_12 : Squarefree 21220320832942707138392366260726918463101987829195856793944970873576052033467094261041309460049373802885372694287086939 ∧ (Nat.primeFactors 21220320832942707138392366260726918463101987829195856793944970873576052033467094261041309460049373802885372694287086939).card=13 := sf_cons (p:=277) (x:=76607656436616271257734174226450969180873602271465186981750797377530873767029221158993896967687270046517590954105007) (by norm_num1) (by decide) prod2_11
private theorem prod2_13 : Squarefree 5962910154056900705888254919264264088131658580004035759098536815474870621404253487352607958273874038610789727094671429859 ∧ (Nat.primeFactors 5962910154056900705888254919264264088131658580004035759098536815474870621404253487352607958273874038610789727094671429859).card=14 := sf_cons (p:=281) (x:=21220320832942707138392366260726918463101987829195856793944970873576052033467094261041309460049373802885372694287086939) (by norm_num1) (by decide) prod2_12
private theorem prod2_14 : Squarefree 1687503573598102899766376142151786736941259378141142119824885918779388385857403736920788052191506352926853492767792014650097 ∧ (Nat.primeFactors 1687503573598102899766376142151786736941259378141142119824885918779388385857403736920788052191506352926853492767792014650097).card=15 := sf_cons (p:=283) (x:=5962910154056900705888254919264264088131658580004035759098536815474870621404253487352607958273874038610789727094671429859) (by norm_num1) (by decide) prod2_13
private theorem prod2_15 : Squarefree 494438547064244149631548209650473513923788997795354641108691574202360797056219294917790899292111361407568073380963060292478421 ∧ (Nat.primeFactors 494438547064244149631548209650473513923788997795354641108691574202360797056219294917790899292111361407568073380963060292478421).card=16 := sf_cons (p:=293) (x:=1687503573598102899766376142151786736941259378141142119824885918779388385857403736920788052191506352926853492767792014650097) (by norm_num1) (by decide) prod2_14
private theorem prod2_16 : Squarefree 151792633948722953936885300362695368774603222323173874820368313280124764696259323539761806082678187952123398527955659509790875247 ∧ (Nat.primeFactors 151792633948722953936885300362695368774603222323173874820368313280124764696259323539761806082678187952123398527955659509790875247).card=17 := sf_cons (p:=307) (x:=494438547064244149631548209650473513923788997795354641108691574202360797056219294917790899292111361407568073380963060292478421) (by norm_num1) (by decide) prod2_15
private theorem prod2_17 : Squarefree 47207509158052838674371328412798259688901602142507075069134545430118801820536649620865921691712916453110376942194210107544962201817 ∧ (Nat.primeFactors 47207509158052838674371328412798259688901602142507075069134545430118801820536649620865921691712916453110376942194210107544962201817).card=18 := sf_cons (p:=311) (x:=151792633948722953936885300362695368774603222323173874820368313280124764696259323539761806082678187952123398527955659509790875247) (by norm_num1) (by decide) prod2_16
private theorem prod2_18 : Squarefree 14775950366470538505078225793205855282626201470604714496639112719627184969827971331331033489506142849823547982906787763661573169168721 ∧ (Nat.primeFactors 14775950366470538505078225793205855282626201470604714496639112719627184969827971331331033489506142849823547982906787763661573169168721).card=19 := sf_cons (p:=313) (x:=47207509158052838674371328412798259688901602142507075069134545430118801820536649620865921691712916453110376942194210107544962201817) (by norm_num1) (by decide) prod2_17
private theorem prod2_19 : Squarefree 4683976266171160706109797576446256124592505866181694495434598732121817635435466912031937616173447283394064710581451721080718694626484557 ∧ (Nat.primeFactors 4683976266171160706109797576446256124592505866181694495434598732121817635435466912031937616173447283394064710581451721080718694626484557).card=20 := sf_cons (p:=317) (x:=14775950366470538505078225793205855282626201470604714496639112719627184969827971331331033489506142849823547982906787763661573169168721) (by norm_num1) (by decide) prod2_18
private theorem prod2_20 : Squarefree 1550396144102654193722342997803710777240119441706140877988852180332321637329139547882571350953411050803435419202460519677717887921366388367 ∧ (Nat.primeFactors 1550396144102654193722342997803710777240119441706140877988852180332321637329139547882571350953411050803435419202460519677717887921366388367).card=21 := sf_cons (p:=331) (x:=4683976266171160706109797576446256124592505866181694495434598732121817635435466912031937616173447283394064710581451721080718694626484557) (by norm_num1) (by decide) prod2_19
private theorem prod2_21 : Squarefree 522483500562594463284429590259850531929920251854969475882243184771992391779920027636426545271299524120757736271229195131390928229500472879679 ∧ (Nat.primeFactors 522483500562594463284429590259850531929920251854969475882243184771992391779920027636426545271299524120757736271229195131390928229500472879679).card=22 := sf_cons (p:=337) (x:=1550396144102654193722342997803710777240119441706140877988852180332321637329139547882571350953411050803435419202460519677717887921366388367) (by norm_num1) (by decide) prod2_20
private theorem prod2_22 : Squarefree 181301774695220278759697067820168134579682327393674408131138385115881359947632249589840011209140934869902934486116530710592652095636664089248613 ∧ (Nat.primeFactors 181301774695220278759697067820168134579682327393674408131138385115881359947632249589840011209140934869902934486116530710592652095636664089248613).card=23 := sf_cons (p:=347) (x:=522483500562594463284429590259850531929920251854969475882243184771992391779920027636426545271299524120757736271229195131390928229500472879679) (by norm_num1) (by decide) prod2_21
private theorem prod2_23 : Squarefree 63274319368631877287134276669238678968309132260392368437767296405442594621723655106854163911990186269596124135654669217996835581377195767147765937 ∧ (Nat.primeFactors 63274319368631877287134276669238678968309132260392368437767296405442594621723655106854163911990186269596124135654669217996835581377195767147765937).card=24 := sf_cons (p:=349) (x:=181301774695220278759697067820168134579682327393674408131138385115881359947632249589840011209140934869902934486116530710592652095636664089248613) (by norm_num1) (by decide) prod2_22
private theorem prod2_24 : Squarefree 22335834737127052682358399664241253675813123687918506058531855631121235901468450252719519860932535753167431819886098233952882960226150105803161375761 ∧ (Nat.primeFactors 22335834737127052682358399664241253675813123687918506058531855631121235901468450252719519860932535753167431819886098233952882960226150105803161375761).card=25 := sf_cons (p:=353) (x:=63274319368631877287134276669238678968309132260392368437767296405442594621723655106854163911990186269596124135654669217996835581377195767147765937) (by norm_num1) (by decide) prod2_23
private theorem prod2_25 : Squarefree 8018564670628611912966665479462610069616911403962743675012936171572523688627173640726307630074780335387108023339109265989084982721187887983334933898199 ∧ (Nat.primeFactors 8018564670628611912966665479462610069616911403962743675012936171572523688627173640726307630074780335387108023339109265989084982721187887983334933898199).card=26 := sf_cons (p:=359) (x:=22335834737127052682358399664241253675813123687918506058531855631121235901468450252719519860932535753167431819886098233952882960226150105803161375761) (by norm_num1) (by decide) prod2_24
private theorem prod2_26 : Squarefree 2942813234120700572058766230962777895549406485254326928729747574967116193726172726146554900237444383087068644565453100617994188658675954889883920740639033 ∧ (Nat.primeFactors 2942813234120700572058766230962777895549406485254326928729747574967116193726172726146554900237444383087068644565453100617994188658675954889883920740639033).card=27 := sf_cons (p:=367) (x:=8018564670628611912966665479462610069616911403962743675012936171572523688627173640726307630074780335387108023339109265989084982721187887983334933898199) (by norm_num1) (by decide) prod2_25
private theorem prod2_27 : Squarefree 1097669336327021313377919804149116155039928618999863944416195845462734340259862426852664977788566754891476604422914006530511832369686131173926702436258359309 ∧ (Nat.primeFactors 1097669336327021313377919804149116155039928618999863944416195845462734340259862426852664977788566754891476604422914006530511832369686131173926702436258359309).card=28 := sf_cons (p:=373) (x:=2942813234120700572058766230962777895549406485254326928729747574967116193726172726146554900237444383087068644565453100617994188658675954889883920740639033) (by norm_num1) (by decide) prod2_26
private theorem prod2_28 : Squarefree 416016678467941077770231605772515022760132946600948434933738225430376314958487859777160026581866800103869633076284408475063984468111043714918220223341918178111 ∧ (Nat.primeFactors 416016678467941077770231605772515022760132946600948434933738225430376314958487859777160026581866800103869633076284408475063984468111043714918220223341918178111).card=29 := sf_cons (p:=379) (x:=1097669336327021313377919804149116155039928618999863944416195845462734340259862426852664977788566754891476604422914006530511832369686131173926702436258359309) (by norm_num1) (by decide) prod2_27
private theorem prod2_29 : Squarefree 159334387853221432785998705010873253717130918548163250579621740339834128629100850294652290180854984439782069468216928445949506051286529742813678345539954662216513 ∧ (Nat.primeFactors 159334387853221432785998705010873253717130918548163250579621740339834128629100850294652290180854984439782069468216928445949506051286529742813678345539954662216513).card=30 := sf_cons (p:=383) (x:=416016678467941077770231605772515022760132946600948434933738225430376314958487859777160026581866800103869633076284408475063984468111043714918220223341918178111) (by norm_num1) (by decide) prod2_28
private theorem prod2_30 : Squarefree 61981076874903137353753496249229695695963927315235504475472856992195476036720230764619740880352588947075225023136385165474357853950460069954520876415042363602223557 ∧ (Nat.primeFactors 61981076874903137353753496249229695695963927315235504475472856992195476036720230764619740880352588947075225023136385165474357853950460069954520876415042363602223557).card=31 := sf_cons (p:=389) (x:=159334387853221432785998705010873253717130918548163250579621740339834128629100850294652290180854984439782069468216928445949506051286529742813678345539954662216513) (by norm_num1) (by decide) prod2_29
private theorem prod2_31 : Squarefree 24606487519336545529440138010944189191297679144148495276762724225901603986577931613554037129499977811988864334185144910693320068018332647771944787936771818350082752129 ∧ (Nat.primeFactors 24606487519336545529440138010944189191297679144148495276762724225901603986577931613554037129499977811988864334185144910693320068018332647771944787936771818350082752129).card=32 := sf_cons (p:=397) (x:=61981076874903137353753496249229695695963927315235504475472856992195476036720230764619740880352588947075225023136385165474357853950460069954520876415042363602223557) (by norm_num1) (by decide) prod2_30
private theorem prod2_32 : Squarefree 9867201495253954757305495342388619865710369336803546605981852414586543198617750577035168888929491102607534598008243109188021347275351391756549859962645499158383183603729 ∧ (Nat.primeFactors 9867201495253954757305495342388619865710369336803546605981852414586543198617750577035168888929491102607534598008243109188021347275351391756549859962645499158383183603729).card=33 := sf_cons (p:=401) (x:=24606487519336545529440138010944189191297679144148495276762724225901603986577931613554037129499977811988864334185144910693320068018332647771944787936771818350082752129) (by norm_num1) (by decide) prod2_31
private theorem prod2_33 : Squarefree 4035685411558867495737947595036945525075541058752650561846577637565896168234659986007384075572161860966481650585371431657900731035618719228428892724722009155778722093925161 ∧ (Nat.primeFactors 4035685411558867495737947595036945525075541058752650561846577637565896168234659986007384075572161860966481650585371431657900731035618719228428892724722009155778722093925161).card=34 := sf_cons (p:=409) (x:=9867201495253954757305495342388619865710369336803546605981852414586543198617750577035168888929491102607534598008243109188021347275351391756549859962645499158383183603729) (by norm_num1) (by decide) prod2_32
private theorem prod2_34 : Squarefree 1690952187443165480714200042320480175006651703617360585413716030140110494490322534137093927664735819744955811595270629864660406303924243356711706051658521836271284557354642459 ∧ (Nat.primeFactors 1690952187443165480714200042320480175006651703617360585413716030140110494490322534137093927664735819744955811595270629864660406303924243356711706051658521836271284557354642459).card=35 := sf_cons (p:=419) (x:=4035685411558867495737947595036945525075541058752650561846577637565896168234659986007384075572161860966481650585371431657900731035618719228428892724722009155778722093925161) (by norm_num1) (by decide) prod2_33
private theorem prod2_35 : Squarefree 711890870913572667380678217816922153677800367222908806459174448688986518180425786871716543546853780112626396681608935173022031053952106453175628247748237693070210798646304475239 ∧ (Nat.primeFactors 711890870913572667380678217816922153677800367222908806459174448688986518180425786871716543546853780112626396681608935173022031053952106453175628247748237693070210798646304475239).card=36 := sf_cons (p:=421) (x:=1690952187443165480714200042320480175006651703617360585413716030140110494490322534137093927664735819744955811595270629864660406303924243356711706051658521836271284557354642459) (by norm_num1) (by decide) prod2_34
private theorem prod2_36 : Squarefree 306824965363749819641072311879093448235131958273073695583904187384953189335763514141709830268693979228541976969773451059572495384253357881318695774779490445713260854216557228828009 ∧ (Nat.primeFactors 306824965363749819641072311879093448235131958273073695583904187384953189335763514141709830268693979228541976969773451059572495384253357881318695774779490445713260854216557228828009).card=37 := sf_cons (p:=431) (x:=711890870913572667380678217816922153677800367222908806459174448688986518180425786871716543546853780112626396681608935173022031053952106453175628247748237693070210798646304475239) (by norm_num1) (by decide) prod2_35
private theorem prod2_37 : Squarefree 132855210002503671904584311043647463085812137932240910187830513137684730982385601623360356506344493005958676027911904308794890501381703962610995270479519362993841949875769280082527897 ∧ (Nat.primeFactors 132855210002503671904584311043647463085812137932240910187830513137684730982385601623360356506344493005958676027911904308794890501381703962610995270479519362993841949875769280082527897).card=38 := sf_cons (p:=433) (x:=306824965363749819641072311879093448235131958273073695583904187384953189335763514141709830268693979228541976969773451059572495384253357881318695774779490445713260854216557228828009) (by norm_num1) (by decide) prod2_36
private theorem prod2_38 : Squarefree 58323437191099111966112512548161236294671528552253759572457595267443596901267279112655196506285232429615858776253325991560956930106568039586226923740509000354296615995462713956229746783 ∧ (Nat.primeFactors 58323437191099111966112512548161236294671528552253759572457595267443596901267279112655196506285232429615858776253325991560956930106568039586226923740509000354296615995462713956229746783).card=39 := sf_cons (p:=439) (x:=132855210002503671904584311043647463085812137932240910187830513137684730982385601623360356506344493005958676027911904308794890501381703962610995270479519362993841949875769280082527897) (by norm_num1) (by decide) prod2_37
private theorem prod2_39 : Squarefree 25837282675656906600987843058835427678539487148648415490598714703477513427261404646906252052284357966319825437880223414261503920037209641536698527217045487156953400885989982282609777824869 ∧ (Nat.primeFactors 25837282675656906600987843058835427678539487148648415490598714703477513427261404646906252052284357966319825437880223414261503920037209641536698527217045487156953400885989982282609777824869).card=40 := sf_cons (p:=443) (x:=58323437191099111966112512548161236294671528552253759572457595267443596901267279112655196506285232429615858776253325991560956930106568039586226923740509000354296615995462713956229746783) (by norm_num1) (by decide) prod2_38
private theorem prod2_40 : Squarefree 11600939921369951063843541533417107027664229729743138555278822901861403528840370686460907171475676726877601621608220313003415260096707129049977638720453423733472076997809502044891790243366181 ∧ (Nat.primeFactors 11600939921369951063843541533417107027664229729743138555278822901861403528840370686460907171475676726877601621608220313003415260096707129049977638720453423733472076997809502044891790243366181).card=41 := sf_cons (p:=449) (x:=25837282675656906600987843058835427678539487148648415490598714703477513427261404646906252052284357966319825437880223414261503920037209641536698527217045487156953400885989982282609777824869) (by norm_num1) (by decide) prod2_39
private theorem prod2_41 : Squarefree 5301629544066067636176498480771617911642552986492614319762422066150661412680049403712634577364384264183063941074956683042560773864195157975839780895247214646196739187998942434515548141218344717 ∧ (Nat.primeFactors 5301629544066067636176498480771617911642552986492614319762422066150661412680049403712634577364384264183063941074956683042560773864195157975839780895247214646196739187998942434515548141218344717).card=42 := sf_cons (p:=457) (x:=11600939921369951063843541533417107027664229729743138555278822901861403528840370686460907171475676726877601621608220313003415260096707129049977638720453423733472076997809502044891790243366181) (by norm_num1) (by decide) prod2_40
private theorem prod2_42 : Squarefree 2444051219814457180277365799635715857267216926773095201410476572495454911245502775111524540164981145788392476835555030882620516751393967826862138992708965951896696765667512462311667693101656914537 ∧ (Nat.primeFactors 2444051219814457180277365799635715857267216926773095201410476572495454911245502775111524540164981145788392476835555030882620516751393967826862138992708965951896696765667512462311667693101656914537).card=43 := sf_cons (p:=461) (x:=5301629544066067636176498480771617911642552986492614319762422066150661412680049403712634577364384264183063941074956683042560773864195157975839780895247214646196739187998942434515548141218344717) (by norm_num1) (by decide) prod2_41
private theorem prod2_43 : Squarefree 1131595714774093674468420365231336441914721437095943078253050653065395623906667784876635862096386270500025716774861979298653299255895407103837170353624251235728170602504058270050302141906067151430631 ∧ (Nat.primeFactors 1131595714774093674468420365231336441914721437095943078253050653065395623906667784876635862096386270500025716774861979298653299255895407103837170353624251235728170602504058270050302141906067151430631).card=44 := sf_cons (p:=463) (x:=2444051219814457180277365799635715857267216926773095201410476572495454911245502775111524540164981145788392476835555030882620516751393967826862138992708965951896696765667512462311667693101656914537) (by norm_num1) (by decide) prod2_42
private theorem prod2_44 : Squarefree 528455198799501745976752310563034118374174911123805417544174654981539756364413855537388947599012388323512009733860544332471090752503155117491958555142525327085055671369395212113491100270133359718104677 ∧ (Nat.primeFactors 528455198799501745976752310563034118374174911123805417544174654981539756364413855537388947599012388323512009733860544332471090752503155117491958555142525327085055671369395212113491100270133359718104677).card=45 := sf_cons (p:=467) (x:=1131595714774093674468420365231336441914721437095943078253050653065395623906667784876635862096386270500025716774861979298653299255895407103837170353624251235728170602504058270050302141906067151430631) (by norm_num1) (by decide) prod2_43
private theorem prod2_45 : Squarefree 253130040224961336322864356759693342701229782428302795003659659736157543298554236802409305899926934006962252662519200735253652470449011301278648147913269631673741666585940306602362237029393879304972140283 ∧ (Nat.primeFactors 253130040224961336322864356759693342701229782428302795003659659736157543298554236802409305899926934006962252662519200735253652470449011301278648147913269631673741666585940306602362237029393879304972140283).card=46 := sf_cons (p:=479) (x:=528455198799501745976752310563034118374174911123805417544174654981539756364413855537388947599012388323512009733860544332471090752503155117491958555142525327085055671369395212113491100270133359718104677) (by norm_num1) (by decide) prod2_44
private theorem prod2_46 : Squarefree 123274329589556170789234941741970657895498904042583461166782254291508723586395913322773331973264416861390617046646850758068528753108668503722701648033762310625112191627352929315350409433314819221521432317821 ∧ (Nat.primeFactors 123274329589556170789234941741970657895498904042583461166782254291508723586395913322773331973264416861390617046646850758068528753108668503722701648033762310625112191627352929315350409433314819221521432317821).card=47 := sf_cons (p:=487) (x:=253130040224961336322864356759693342701229782428302795003659659736157543298554236802409305899926934006962252662519200735253652470449011301278648147913269631673741666585940306602362237029393879304972140283) (by norm_num1) (by decide) prod2_45
private theorem prod2_47 : Squarefree 60527695828472079857514356395307593026689961884908479432890086857130783280920393441481705998872828678942792969903603722211647617776356235327846509184577294516930086089030288293837051031757576237767023268050111 ∧ (Nat.primeFactors 60527695828472079857514356395307593026689961884908479432890086857130783280920393441481705998872828678942792969903603722211647617776356235327846509184577294516930086089030288293837051031757576237767023268050111).card=48 := sf_cons (p:=491) (x:=123274329589556170789234941741970657895498904042583461166782254291508723586395913322773331973264416861390617046646850758068528753108668503722701648033762310625112191627352929315350409433314819221521432317821) (by norm_num1) (by decide) prod2_46

private def intervalProduct (start : ℕ) : ℕ → ℕ
  | 0 => start
  | h+1 => intervalProduct start h * intervalProduct (start+2^h) h

private theorem divisor_intervalProduct {p start h : ℕ} (hl : start≤p) (hu : p<start+2^h) :
    p ∣ intervalProduct start h := by
  induction h generalizing start with
  | zero =>
    simp only [pow_zero] at hu
    have he : p=start := by omega
    rw [he]
    exact dvd_rfl
  | succ h ih =>
    rw [intervalProduct]
    rw [pow_succ] at hu
    by_cases hh : p<start+2^h
    · exact dvd_mul_of_dvd_left (ih hl hh) _
    · exact dvd_mul_of_dvd_right (ih (by omega) (by omega)) _

private theorem realTrial : Nat.Coprime 106002969927271593445734424510170915983695204702116426327303129346989112576042720563015246933227370716187027968307537166745442412918312145933181277030783352919317138509685268465564012314811867316579725513223 (intervalProduct 2 15) := by decide +kernel

private theorem rough (p : ℕ) (hp : p ∈ Nat.primeFactors 106002969927271593445734424510170915983695204702116426327303129346989112576042720563015246933227370716187027968307537166745442412918312145933181277030783352919317138509685268465564012314811867316579725513223) : 25000≤p := by
  by_contra! hu
  have hbig := (Nat.prime_of_mem_primeFactors hp).one_lt
  have hl : p ∣ intervalProduct 2 15 := divisor_intervalProduct (by omega) (by norm_num; omega)
  exact Nat.not_coprime_of_dvd_of_dvd hbig (Nat.dvd_of_mem_primeFactors hp) hl realTrial

/-- The orbit has a jump of exactly 223 from the given explicit term. -/
theorem exact_gap_223 : ∃ i, a i=60527695828472079857514356395307593026689961884908479432890086857130783280920393441481705998872828678942792969903603722211647617776356235327846509184577294516930086089030288293837051031757576237767023268050110 ∧ a (i+1)-a i = 223 := by
  obtain ⟨j,hj⟩ := prime_occurs Hex.ECPP.row0_0 (by decide)
  have hz : a (j+1)=60527695828472079857514356395307593026689961884908479432890086857130783280920393441481705998872828678942792969903603722211647617776356235327846509184577294516930086089030288293837051031757576237767023268050110 := by
    rw [step,hj,next_after_odd_prime Hex.ECPP.row0_0 (by decide)]
  refine ⟨j+1,hz,?_⟩
  rw [step (j+1),hz]
  have hdiv : ∀ q : Fin 223, Nat.Prime q.val → q.val∣60527695828472079857514356395307593026689961884908479432890086857130783280920393441481705998872828678942792969903603722211647617776356235327846509184577294516930086089030288293837051031757576237767023268050110 := by decide +kernel
  have hh := primorial_escape (K:=222) (z:=60527695828472079857514356395307593026689961884908479432890086857130783280920393441481705998872828678942792969903603722211647617776356235327846509184577294516930086089030288293837051031757576237767023268050110) (by decide) (by decide)
    (fun p hp hk => hdiv ⟨p,by omega⟩ hp) prod1_47.1 prod2_47.1
    (prod1_47.2.trans prod2_47.2.symm)
  have hle := gap_upper (n:=60527695828472079857514356395307593026689961884908479432890086857130783280920393441481705998872828678942792969903603722211647617776356235327846509184577294516930086089030288293837051031757576237767023268050110) (r:=106002969927271593445734424510170915983695204702116426327303129346989112576042720563015246933227370716187027968307537166745442412918312145933181277030783352919317138509685268465564012314811867316579725513223) prod1_47.2
    (by decide) (by decide) rough (by decide) (by decide)
  omega
end Murthy
