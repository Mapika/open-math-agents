import OMAStatements.S_oeis_a316994

/-!
STATUS: PARTIAL. Rémy Sigrist's 18 July 2018 A316994. The literal greedy sequence is
infinite and injective. A putative missing positive integer forces nonnegligible jumps
strictly inside their new binary sum, matching neither endpoint. Prefixes are excluded
by the A316993 three-predecessor comparison and suffixes by the sum of all smaller values.
The full conjecture remains open in this file.
-/

namespace SigristSubstring
open OMA.S_oeis_a316994

def bin (y : ℕ) := (Nat.digits 2 y).reverse

private theorem binary_drop (k y : ℕ) : Nat.digits 2 (y/2^k) = (Nat.digits 2 y).drop k := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    by_cases hy : y=0
    · subst y; simp
    · rw [pow_succ', ← Nat.div_div_eq_div_mul, ih, Nat.digits_eq_cons_digits_div (by decide) hy]
      rfl

theorem prefix_iff {v y : ℕ} (_hv : 0 < v) : bin v <+: bin y ↔ ∃ k : ℕ, y / 2^k = v := by
  unfold bin
  rw [List.reverse_prefix]
  constructor
  · rintro ⟨l,he⟩
    refine ⟨l.length,(Nat.digits_inj_iff (b:=2)).mp ?_⟩
    rw [binary_drop,← he,List.drop_left]
  · rintro ⟨k,rfl⟩
    rw [binary_drop]
    exact List.drop_suffix _ _

noncomputable def S (n : ℕ) : ℕ := (terms n).sum
noncomputable def x (n : ℕ) : ℕ := next (terms n)

theorem S_succ (n : ℕ) : S (n+1) = S n + x n := by simp [S,terms,x,add_comm]

private def Good (n v : ℕ) : Prop := 0 < v ∧ v ∉ terms n ∧ Nat.digits 2 v <:+: Nat.digits 2 (S n+v)

private theorem step_exists (n : ℕ) :
    (Set.Nonempty {v | Good n v}) ∧ 0 < S n ∧ (n ≠ 0 → ∀ v∈terms n, v < S n) := by
  induction n with
  | zero =>
    refine ⟨⟨1,by change 0 < 1 ∧ 1 ∉ [2] ∧ Nat.digits 2 1 <:+: Nat.digits 2 3; decide⟩,by decide,by simp⟩
  | succ n ih =>
    have hm : Good n (x n) := Nat.sInf_mem ih.1
    have hn : 0 < x n := hm.1
    have hs := ih.2.1
    have strict : ∀ v∈terms (n+1), v < S (n+1) := by
      intro v hv
      change v ∈ x n :: terms n at hv
      rw [S_succ]
      rcases List.mem_cons.mp hv with rfl|h
      · omega
      · have : v ≤ S n := List.le_sum_of_mem h
        omega
    have pos : 0 < S (n+1) := by rw [S_succ]; omega
    refine ⟨⟨S (n+1),pos,fun h => (lt_irrefl _) (strict _ h), (List.reverse_prefix.mp ((prefix_iff pos).2 ⟨1,?_⟩)).isInfix⟩,
      pos,fun _ => strict⟩
    simp; omega

theorem step_spec (n : ℕ) :
    0 < x n ∧ x n ∉ terms n ∧ Nat.digits 2 (x n) <:+: Nat.digits 2 (S n+x n) ∧
    ∀ v, 0 < v → v ∉ terms n → Nat.digits 2 v <:+: Nat.digits 2 (S n+v) → x n ≤ v := by
  have hm : Good n (x n) := Nat.sInf_mem (step_exists n).1
  exact ⟨hm.1,hm.2.1,hm.2.2,fun v hp hu hv => Nat.sInf_le (show Good n v from ⟨hp,hu,hv⟩)⟩

theorem strict_S : StrictMono S := strictMono_nat_of_lt_succ fun n => by
  rw [S_succ]; exact Nat.lt_add_of_pos_right (step_spec n).1

theorem mem_terms {n v : ℕ} :
    v ∈ terms n ↔ v=2 ∨ ∃ i < n, x i=v := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    change v ∈ x n :: terms n ↔ _
    rw [List.mem_cons,ih]
    constructor
    · rintro (rfl|h|⟨i,hi,he⟩)
      · exact Or.inr ⟨n,by omega,rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨i,by omega,he⟩
    · rintro (h|⟨i,hi,he⟩)
      · exact Or.inr (Or.inl h)
      · by_cases hi' : i=n
        · subst i; exact Or.inl he.symm
        · exact Or.inr (Or.inr ⟨i,by omega,he⟩)

theorem x_injective : Function.Injective x := by
  intro a b he
  by_contra han
  rcases lt_or_gt_of_ne han with h|h
  · exact (step_spec b).2.1 (mem_terms.2 (Or.inr ⟨a,h,he⟩))
  · exact (step_spec a).2.1 (mem_terms.2 (Or.inr ⟨b,h,he.symm⟩))

private theorem terms_length (n : ℕ) : (terms n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms,ih]

theorem a_succ_succ (n : ℕ) : a (n+2) = x n := by
  simp [a,terms,List.getD,terms_length,x]
theorem a_one : a 1 = 2 := by simp [a,terms]

theorem pos_a {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  rcases n with _|(_|n)
  · omega
  · decide
  · rw [a_succ_succ]; exact (step_spec n).1

theorem inj_a : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro n hn m hm he
  change 1 ≤ n at hn
  change 1 ≤ m at hm
  rcases n with _|(_|n) <;> rcases m with _|(_|m) <;> try omega
  · have := (step_spec m).2.1 (mem_terms.2 (Or.inl (a_succ_succ m ▸ he.symm.trans a_one)))
    contradiction
  · have := (step_spec n).2.1 (mem_terms.2 (Or.inl (a_succ_succ n ▸ he.trans a_one)))
    contradiction
  · rw [a_succ_succ, a_succ_succ] at he
    have := x_injective he
    omega

theorem finish (small : ∀ C : ℕ, ∃ N, ∀ n ≥ N, C*x n ≤ S n) :
    type_of% @OMA.S_oeis_a316994.main := by
  classical
  refine ⟨fun n hn => pos_a hn, fun n hn => pos_a hn, inj_a,?_⟩
  intro h hh
  change 1 ≤ h at hh
  obtain ⟨N,hN⟩ := small h
  obtain ⟨M,hM⟩ := Filter.tendsto_atTop_atTop.mp x_injective.nat_tendsto_atTop (h+1)
  let P := max N M
  let k := S P + 2
  let A := 2^k-1
  have hA : S P < A := by
    have hz := Nat.lt_pow_self (n:=k) (a:=2) (by decide)
    dsimp [k,A] at *; omega
  have htar : S P < A*h := by nlinarith [Nat.mul_le_mul_left A hh]
  have ex : ∃ i, A*h ≤ S i := ⟨_, strict_S.id_le _⟩
  have htop := Nat.find_spec ex
  have hfar : P < Nat.find ex := by by_contra! hle; have := strict_S.monotone hle; omega
  let n := Nat.find ex - 1
  have hi : Nat.find ex = n+1 := by dsimp[n]; omega
  have hp : S n < A*h := lt_of_not_ge (Nat.find_min ex (m:=n) (by omega))
  rw [hi] at htop
  have hP : P ≤ n := by omega
  have hNn : N ≤ n := (le_max_left _ _).trans hP
  have hMn : M ≤ n+1 := (le_max_right _ _).trans (by omega : P ≤ n+1)
  have hsize := hN n hNn
  have inc : x n < A := by
    by_contra! hl
    have := Nat.mul_le_mul_left h hl
    nlinarith
  have hu : S (n+1) < A*h+A := by rw [S_succ]; omega
  have eqA : 2^k = A+1 := by dsimp [A]; have := Nat.two_pow_pos k; omega
  have qualify : bin h <+: bin (S (n+1)+h) := by
    refine (prefix_iff hh).2 ⟨k, Nat.div_eq_of_lt_le ?_ ?_⟩ <;> rw [eqA] <;> nlinarith
  have used : h ∈ terms (n+1) := by
    by_contra hmiss
    have t := (step_spec (n+1)).2.2.2 h hh hmiss (List.reverse_prefix.mp qualify).isInfix
    have f := hM (n+1) hMn
    omega
  rcases mem_terms.mp used with rfl|⟨i,_,he⟩
  · exact ⟨1,by decide,a_one⟩
  · exact ⟨i+2,by change 1 ≤ i+2; omega, (a_succ_succ i).trans he⟩

end SigristSubstring

namespace SigristSubstring
open OMA.S_oeis_a316994

def A (k : ℕ) : ℕ := 2^k - 1

theorem A_succ (k : ℕ) : A (k+1) = 2*A k + 1 := by
  unfold A
  have := Nat.two_pow_pos k
  rw [pow_succ]
  omega

theorem A_strict : StrictMono A := strictMono_nat_of_lt_succ fun k => by rw [A_succ]; omega

theorem pow_eq_A (k : ℕ) : 2^k = A k + 1 := by
  unfold A
  have := Nat.two_pow_pos k
  omega

def PrefixAt (n : ℕ) : Prop := bin (x n) <+: bin (S n+x n)

def NonprefixSmall : Prop := ∀ C : ℕ, ∃ N, ∀ n ≥ N, ¬PrefixAt n → C*x n ≤ S n

noncomputable def depth (n : ℕ) : ℕ := by
  classical
  exact if h : PrefixAt n then Nat.find ((prefix_iff (step_spec n).1).1 h) else n+1

theorem depth_eq (n : ℕ) (h : PrefixAt n) : (S n + x n) / 2^(depth n) = x n := by
  simp only [depth, dif_pos h]
  exact Nat.find_spec ((prefix_iff (step_spec n).1).1 h)

theorem depth_pos (n : ℕ) : 0 < depth n := by
  by_cases h : PrefixAt n
  swap
  · simp [depth,h]
  by_contra! hn
  have hd := depth_eq n h
  rw [show depth n = 0 by omega] at hd
  simp at hd
  have hS : 2 ≤ S n := strict_S.monotone (show 0≤n by omega)
  omega

private theorem depth_bounds (n : ℕ) (h : PrefixAt n) : A (depth n)*x n ≤ S n ∧
    S n ≤ A (depth n)*x n + A (depth n) := by
  obtain ⟨lo,up⟩ := (Nat.div_eq_iff (Nat.two_pow_pos _)).1 (depth_eq n h)
  rw [pow_eq_A] at lo up
  have := Nat.mul_add (x n) (A (depth n)) 1
  rw [Nat.mul_add, Nat.mul_one] at lo up
  rw [Nat.mul_comm (x n)] at lo up
  omega

theorem depth_low (n : ℕ) (h : PrefixAt n) : A (depth n)*x n ≤ S n := (depth_bounds n h).1
theorem depth_high (n : ℕ) (h : PrefixAt n) : S n ≤ A (depth n)*x n + A (depth n) := (depth_bounds n h).2

theorem predecessor (small : NonprefixSmall) {k r : ℕ} (hkr : k < r) (H : ℕ) : ∃ N : ℕ, ∀ n ≥ N, depth n = k →
    ∃ i : ℕ, H ≤ i ∧ i < n ∧ x i = S n / A r ∧ depth i < r ∧ PrefixAt i := by
  have hr : 0 < A r := A_strict (show 0<r by omega)
  have hAr := A_strict hkr
  obtain ⟨N,hN⟩ := Filter.tendsto_atTop_atTop.mp x_injective.nat_tendsto_atTop (A k+1)
  obtain ⟨E,hE⟩ := small (A r+1)
  let B := max H E
  refine ⟨max (max N k) (A r * (S B + A r + 3)),?_⟩
  intro n hn hk
  let y := S n / A r
  have hy : S B + A r + 3 ≤ y := (Nat.le_div_iff_mul_le hr).2 (by
    rw [Nat.mul_comm]
    exact (le_max_right _ _).trans (hn.trans (strict_S.id_le n)))
  have hbg : A k < x n := hN n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have hsmall : y < x n := by
    apply (Nat.div_lt_iff_lt_mul hr).2
    have pref : PrefixAt n := by
      by_contra h
      have hnk : k≤n := (le_max_right N k).trans ((le_max_left _ _).trans hn)
      simp [depth,h] at hk; omega
    have up := depth_high n pref
    rw [hk] at up
    nlinarith [Nat.mul_le_mul_left (x n) (show A k+1≤A r by omega)]
  have hdiv := Nat.div_add_mod (S n) (A r)
  change A r*y + S n % A r = S n at hdiv
  have hrem := Nat.mod_lt (S n) hr
  have hx : bin y <+: bin (S n + y) := by
    refine (prefix_iff (by omega)).2 ⟨r, Nat.div_eq_of_lt_le ?_ ?_⟩ <;> rw [pow_eq_A] <;> nlinarith [Nat.zero_le (S n % A r)]
  have used : y ∈ terms n := by
    by_contra hu
    have := (step_spec n).2.2.2 y (by omega) hu (List.reverse_prefix.mp hx).isInfix
    omega
  rcases mem_terms.mp used with h | ⟨i,hin,hi⟩
  · omega
  · refine ⟨i,?_,hin,hi,?_⟩
    · by_contra! h
      have hB : i < B := h.trans_le (le_max_left _ _)
      have hle := strict_S.monotone (Nat.succ_le_of_lt hB)
      rw [S_succ,hi] at hle
      omega
    · have hBE : B ≤ i := by
        by_contra! h
        have hle := strict_S.monotone (Nat.succ_le_of_lt h)
        rw [S_succ, hi] at hle; omega
      have pf : PrefixAt i := by
        by_contra hm
        have hbd := hE i ((le_max_right _ _).trans hBE) hm
        have hle := strict_S.monotone (Nat.succ_le_of_lt hin)
        rw [S_succ, hi] at hle
        rw [hi, Nat.add_mul, one_mul] at hbd
        omega
      refine ⟨?_,pf⟩
      by_contra! h
      have hh := depth_low i pf
      rw [hi] at hh
      have bound := Nat.mul_le_mul_right y (A_strict.monotone h)
      have he := strict_S.monotone (Nat.succ_le_of_lt hin)
      rw [S_succ,hi] at he
      omega

end SigristSubstring

namespace SigristCollide

theorem collisionOne {a b c S p y U V : ℕ} (ha : 0<a) (hb : b=2*a+1) (hc : c=2*b+1)
    (big : 100*c^6 < S) (hp : p=S/b) (hy : y=S/c) (hU : a*p≤U) (hU' : U≤a*p+a)
    (hV : b*y≤V) (hV' : V≤b*y+b) : U<V ∧ V<U+p := by
  have bpos : 0<b := by omega
  have cpos : 0<c := by omega
  have p1 : b*p ≤ S := by rw [hp,mul_comm]; exact Nat.div_mul_le_self _ _
  have p2 : S < b*p+b := by
    have r := Nat.mod_lt S bpos
    have e := Nat.mod_add_div S b
    rw [←hp] at e
    omega
  have y1 : c*y ≤ S := by rw [hy,mul_comm]; exact Nat.div_mul_le_self _ _
  have y2 : S < c*y+c := by
    have r := Nat.mod_lt S cpos
    have e := Nat.mod_add_div S c
    rw [←hy] at e
    omega
  have bump : b^2*c + (a+1)*b*c ≤ S := by
    have h1 : b^2*c ≤ c^3 := by
      calc b^2*c ≤ c^2*c := by gcongr; omega
           _ = c^3 := by ring
    have h2 : (a+1)*b*c ≤ c^3 := by
      calc (a+1)*b*c ≤ c*c*c := by gcongr <;> omega
           _ = c^3 := by ring
    have h3 : c^3 ≤ c^6 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have e1 : b^2 = a*c+(a+1) := by rw [hc,hb];ring
  have e2 : (a+1)*c = b^2+(3*a+2) := by rw [hc,hb];ring
  constructor
  · by_contra! h
    have h0 := Nat.mul_le_mul_left (b*c) h
    have hu : b*c*U ≤ a*c*S+b*a*c := calc
      _ ≤ b*c*(a*p+a) := Nat.mul_le_mul_left _ hU'
      _ = a*c*(b*p)+b*a*c := by ring
      _ ≤ _ := by gcongr
    have hv : b^2*S < b*c*V+b^2*c := calc
      _ < b^2*(c*y+c) := Nat.mul_lt_mul_of_pos_left y2 (by positivity)
      _ = b*c*(b*y)+b^2*c := by ring
      _ ≤ _ := by gcongr
    nth_rw 1 [e1] at hv
    nlinarith only [h0,hu,hv,bump,Nat.zero_le (a*S)]
  · by_contra! h
    have h0 := Nat.mul_le_mul_left (b*c) h
    have hv : b*c*V ≤ b^2*S+b^2*c := calc
      _ ≤ b*c*(b*y+b) := Nat.mul_le_mul_left _ hV'
      _ = b^2*(c*y)+b^2*c := by ring
      _ ≤ _ := by gcongr
    have hu : (a+1)*c*S < b*c*(U+p)+(a+1)*b*c := calc
      _ < (a+1)*c*(b*p+b) := Nat.mul_lt_mul_of_pos_left p2 (by positivity)
      _ = b*c*(a*p+p)+(a+1)*b*c := by ring
      _ ≤ _ := by gcongr
    rw [e2] at hu
    nlinarith only [h0,hv,hu,bump,Nat.zero_le (a*S)]
end SigristCollide

namespace SigristCollide
/-- The two-step depth-j interval strictly contains the one-step depth-j
branch through the larger denominator, even with inclusive endpoint errors. -/
theorem collisionTwo {a b c S p q y U W V : ℕ} (ha : 0<a) (hb : b=2*a+1) (hc : c=2*b+1)
    (big : 100*c^6 < S) (hp : p=S/b) (hq : q=U/b) (hy : y=S/c)
    (hU : a*p≤U) (hU' : U≤a*p+a) (hW : a*q≤W) (hW' : W≤a*q+a)
    (hV : a*y≤V) (hV' : V≤a*y+a) : W<V ∧ V<W+q := by
  have bp : b*p ≤ S := by rw [hp]; exact Nat.mul_div_le _ _
  have bp' : S ≤ b*p+b := by
    have h := Nat.mod_add_div S b
    have := Nat.mod_lt S (show 0<b by omega)
    rw [←hp] at h; omega
  have bq : b*q ≤ U := by rw [hq]; exact Nat.mul_div_le _ _
  have bq' : U ≤ b*q+b := by
    have h := Nat.mod_add_div U b
    have := Nat.mod_lt U (show 0<b by omega)
    rw [←hq] at h; omega
  have cy : c*y ≤ S := by rw [hy]; exact Nat.mul_div_le _ _
  have cy' : S ≤ c*y+c := by
    have h := Nat.mod_add_div S c
    have := Nat.mod_lt S (show 0<c by omega)
    rw [←hy] at h; omega
  have ac : a ≤ c := by omega
  have bc : b ≤ c := by omega
  have ac' : a+1 ≤ c := by omega
  have large : 3*c^4 < S := lt_of_le_of_lt (by
    gcongr <;> omega) big
  have e1 : a^2*b*c ≤ c^4 := by calc
    _ ≤ c^2*c*c := by gcongr
    _ = _ := by ring
  have e2 : a*b^2*c ≤ c^4 := by calc
    _ ≤ c*c^2*c := by gcongr
    _ = _ := by ring
  have e3 : (a+1)*c*b^2 ≤ c^4 := by calc
    _ ≤ c*c*c^2 := by gcongr
    _ = _ := by ring
  have e4 : (a+1)*c*a*b ≤ c^4 := by calc
    _ ≤ c*c*c*c := by gcongr
    _ = _ := by ring
  constructor
  · by_contra! h
    have hleft : a*S ≤ c*V+a*c := by
      nlinarith only [Nat.mul_le_mul_left a cy',Nat.mul_le_mul_left c hV]
    have hright : b^2*W ≤ a^2*S+a^2*b+a*b^2 := by
      nlinarith only [Nat.mul_le_mul_left (b^2) hW',Nat.mul_le_mul_left (a*b) bq,
        Nat.mul_le_mul_left (a*b) hU',Nat.mul_le_mul_left (a^2) bp]
    have iden : a*b^2*S = c*a^2*S+(a^2+a)*S := by rw [hc,hb]; ring
    have small := Nat.mul_le_mul_right S (show 1 ≤ a^2+a by omega)
    nlinarith only [Nat.mul_le_mul_left (b^2) hleft,Nat.mul_le_mul_left c hright,
      Nat.mul_le_mul_left (b^2*c) h,iden,small,e1,e2,large]
  · by_contra! h
    have hleft : a*S ≤ b^2*q+b^2+a*b := by
      nlinarith only [Nat.mul_le_mul_left a bp',Nat.mul_le_mul_left b hU,
        Nat.mul_le_mul_left b bq']
    have hright : c*V ≤ a*S+a*c := by
      nlinarith only [Nat.mul_le_mul_left c hV',Nat.mul_le_mul_left a cy]
    have mid : (a+1)*q ≤ V := by nlinarith only [hW,h]
    have iden : (a+1)*c*a*S = b^2*a*S+a*(3*a+2)*S := by rw [hc,hb]; ring
    have small := Nat.mul_le_mul_right S (show 1 ≤ a*(3*a+2) by exact Nat.mul_pos ha (by omega))
    nlinarith only [Nat.mul_le_mul_left ((a+1)*c) hleft,Nat.mul_le_mul_left (b^2) hright,
      Nat.mul_le_mul_left (b^2*c) mid,iden,small,e2,e3,e4,large]
end SigristCollide

namespace SigristSubstring

private theorem A_next (j : ℕ) : A (j+1)=2*A j+1 := by
  have h := Nat.two_pow_pos j
  simp only [A,pow_succ]
  omega

private theorem A_ge (j : ℕ) : j ≤ A j := by
  have h := Nat.lt_pow_self (n:=j) (a:=2) (by decide)
  unfold A
  omega

private theorem outside {u v : ℕ} (h : S u < S v) : S u + x u ≤ S v := by
  have huv : u<v := strict_S.lt_iff_lt.mp h
  rw [← S_succ]
  exact strict_S.monotone huv

/-- At all late events the number of appended binary digits exceeds any fixed bound. -/
theorem depth_escapes (small : NonprefixSmall) (j : ℕ) : ∃ N, ∀ n≥N, j≤depth n := by
  induction j with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ j ih =>
    by_cases hj : j=0
    · subst j
      exact ⟨0,fun n _ => depth_pos n⟩
    obtain ⟨B,hB⟩ := ih
    obtain ⟨K,hK⟩ := predecessor small (k:=j) (r:=j+1) (by omega) B
    obtain ⟨L,hL⟩ := predecessor small (k:=j) (r:=j+1) (by omega) (max B K)
    obtain ⟨M,hM⟩ := predecessor small (k:=j) (r:=j+2) (by omega) B
    refine ⟨max (max B L) (max M (100*(A (j+2))^6+1)),?_⟩
    intro n hN
    have hnB : B≤n := (le_max_left B L).trans ((le_max_left _ _).trans hN)
    have hnL : L≤n := (le_max_right B L).trans ((le_max_left _ _).trans hN)
    have hnM : M≤n := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hbig : 100*(A (j+2))^6 < S n :=
      (show 100*(A (j+2))^6+1 ≤ n from (le_max_right _ _).trans ((le_max_right _ _).trans hN)).trans (strict_S.id_le n)
    have hn := hB n hnB
    by_contra! hbad
    have hd : depth n=j := by omega
    obtain ⟨i,hi,_,hxi,hdi,hpi⟩ := hL n hnL hd
    have di : depth i=j := by have := hB i ((le_max_left _ _).trans hi); omega
    obtain ⟨v,hv,_,hxv,hdv,hpv⟩ := hM n hnM hd
    have dv := hB v hv
    obtain ⟨u,hu,_,hxu,hdu,hpu⟩ := hK i ((le_max_right _ _).trans hi) di
    have du : depth u=j := by have := hB u hu; omega
    have hi_lo := depth_low i hpi
    have hi_hi := depth_high i hpi
    have hu_lo := depth_low u hpu
    have hu_hi := depth_high u hpu
    have hv_lo := depth_low v hpv
    have hv_hi := depth_high v hpv
    rw [di] at hi_lo hi_hi
    rw [du] at hu_lo hu_hi
    have ha : 0<A j := lt_of_lt_of_le (by omega : 0<j) (A_ge j)
    rcases (show depth v=j ∨ depth v=j+1 by omega) with eq|eq
    · rw [eq] at hv_lo hv_hi
      obtain ⟨lt,lt'⟩ := SigristCollide.collisionTwo ha (A_next j) (A_next (j+1))
        hbig hxi hxu hxv hi_lo hi_hi hu_lo hu_hi hv_lo hv_hi
      exact (not_lt_of_ge (outside lt)) lt'
    · rw [eq] at hv_lo hv_hi
      obtain ⟨lt,lt'⟩ := SigristCollide.collisionOne ha (A_next j) (A_next (j+1))
        hbig hxi hxv hi_lo hi_hi hv_lo hv_hi
      exact (not_lt_of_ge (outside lt)) lt'

theorem vanishing_step (small : NonprefixSmall) : ∀ C : ℕ, ∃ N, ∀ n≥N, C*x n≤S n := by
  intro C
  obtain ⟨N,hN⟩ := depth_escapes small C
  obtain ⟨E,hE⟩ := small C
  refine ⟨max N E,fun n hn => ?_⟩
  by_cases h : PrefixAt n
  · exact (Nat.mul_le_mul_right _ ((hN n ((le_max_left _ _).trans hn)).trans (A_ge _))).trans (depth_low n h)
  · exact hE n ((le_max_right _ _).trans hn) h

theorem source_of_nonprefix_small (small : NonprefixSmall) :
    type_of% @OMA.S_oeis_a316994.main := finish (vanishing_step small)

end SigristSubstring

namespace SigristSubstring
open OMA.S_oeis_a316994

/-- A most-significant-first suffix is a prefix in the registered least-significant-first list. -/
def SuffixAt (n : ℕ) : Prop := Nat.digits 2 (x n) <+: Nat.digits 2 (S n + x n)

theorem suffix_iff_dvd (v s : ℕ) :
    Nat.digits 2 v <+: Nat.digits 2 (s+v) ↔ 2^(Nat.digits 2 v).length ∣ s := by
  constructor
  · rintro ⟨l,hl⟩
    have he := congrArg (Nat.ofDigits 2) hl
    rw [Nat.ofDigits_append, Nat.ofDigits_digits, Nat.ofDigits_digits] at he
    exact ⟨Nat.ofDigits 2 l,by omega⟩
  · rintro ⟨q,rfl⟩
    refine ⟨Nat.digits 2 q, ?_⟩
    rw [add_comm]
    exact Nat.digits_append_digits (by decide)

theorem suffix_initial (n : ℕ) (hn : SuffixAt n) {v : ℕ} (hp : 0 < v) (hl : v < x n) :
    v ∈ terms n := by
  by_contra hu
  have hd := (suffix_iff_dvd _ _).1 hn
  have hv := (suffix_iff_dvd v (S n)).2 (dvd_trans
    (Nat.pow_dvd_pow 2 (Nat.le_length_digits_le 2 _ _ hl.le)) hd)
  have := (step_spec n).2.2.2 v hp hu hv.isInfix
  omega

private theorem terms_nodup (n : ℕ) : (terms n).Nodup := by
  induction n with
  | zero => simp [terms]
  | succ n ih => exact List.nodup_cons.mpr ⟨(step_spec n).2.1,ih⟩

theorem suffix_sqrt (n : ℕ) (hn : SuffixAt n) : x n*(x n-1) ≤ 2*S n := by
  let T := (Finset.range (x n)).erase 0
  have sub : T ⊆ (terms n).toFinset := by
    intro v hv
    obtain ⟨h,hl⟩ := Finset.mem_erase.mp hv
    exact List.mem_toFinset.mpr (suffix_initial n hn (by omega) (Finset.mem_range.mp hl))
  have h := Finset.sum_le_sum_of_subset (f:=id) sub
  rw [List.sum_toFinset id (terms_nodup n)] at h
  change (∑ i ∈ (Finset.range (x n)).erase 0, id i) ≤ _ at h
  rw [Finset.sum_erase _ (by rfl : id (0 : ℕ) = 0)] at h
  simp at h
  have hh := Finset.sum_range_id_mul_two (x n)
  change _ ≤ 2*(terms n).sum
  omega

def InteriorSmall : Prop := ∀ C : ℕ, ∃ N, ∀ n ≥ N, ¬ PrefixAt n → ¬ SuffixAt n → C*x n ≤ S n

theorem source_of_interior_small (hs : InteriorSmall) : type_of% @OMA.S_oeis_a316994.main := by
  apply source_of_nonprefix_small
  intro C
  obtain ⟨N,hN⟩ := hs C
  obtain ⟨M,hM⟩ := Filter.tendsto_atTop_atTop.mp x_injective.nat_tendsto_atTop (2*C+1)
  refine ⟨max N M,fun n hn hpr => ?_⟩
  by_cases su : SuffixAt n
  · have hsz := hM n ((le_max_right _ _).trans hn)
    have hu := suffix_sqrt n su
    have hm := Nat.mul_le_mul_left (x n) (show 2*C ≤ x n-1 by omega)
    nlinarith
  · exact hN n ((le_max_left _ _).trans hn) hpr su

end SigristSubstring
