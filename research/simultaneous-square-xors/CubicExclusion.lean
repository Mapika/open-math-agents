import OMAStatements.S_oeis_a224242

/-!
Machine-checked partial results for Ratushnyak's simultaneous square XORs,
OEIS A224242. The known A059153 family is verified for every index.
The smaller-XOR bound reduces the number of one-sided inverse queries needed
for exact enumeration. Four positive exceptions outside the source list are
verified directly from the registered predicate. The main theorem cubic_exclusion
proves that every simultaneous hit of exact valuation t = 2^(s+4) and
8*k < t^3 belongs to the known family.
-/


namespace SquareNeighbors

theorem xor_blocks (s a b u v : ℕ) (hu : u < 2^s) (hv : v < 2^s) :
    (a*2^s+u) ^^^ (b*2^s+v) = (a ^^^ b)*2^s + (u ^^^ v) := by
  have h : 0 < 2^s := by positivity
  have hm := Nat.div_add_mod (((a*2^s+u) ^^^ (b*2^s+v))) (2^s)
  rw [Nat.xor_div_two_pow, Nat.xor_mod_two_pow, Nat.mul_comm a (2^s),
    Nat.mul_comm b (2^s)] at hm
  simp only [Nat.mul_add_mod, Nat.mul_add_div h, Nat.mod_eq_of_lt hu,
    Nat.mod_eq_of_lt hv, Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hv, add_zero] at hm
  rwa [Nat.mul_comm (2^s), eq_comm, Nat.mul_comm (2^s) a, Nat.mul_comm (2^s) b] at hm

theorem odd_xor_pred {w : ℕ} (hw : Odd w) : w ^^^ (w-1) = 1 := by
  obtain ⟨t, rfl⟩ := hw
  have h := xor_blocks 1 t t 1 0 (by decide) (by decide)
  simpa [two_mul, Nat.mul_two] using h

theorem known_family (n : ℕ) : OMA.S_oeis_a224242.P (2^(n+2)*(2^(n+1)-1)) := by
  let t := 2^(n+2)
  let u := 2^(n+1)-1
  have hpos : 1 ≤ u := by
    dsimp [u]
    rw [pow_succ]
    have : 0 < 2^n := by positivity
    omega
  have ht : t = 2*u+2 := by
    dsimp [t,u]; rw [pow_succ (2:ℕ) (n+1)]
    have : 0 < 2^(n+1) := by positivity
    omega
  have ho : Odd (u^2) := by
    apply Odd.pow
    dsimp [u]; rw [pow_succ]
    have h : 0 < 2^n := by positivity
    exact ⟨2^n-1, by omega⟩
  have hp : t^2 = 2^(2*(n+2)) := by rw [mul_comm 2, pow_mul]
  have la : 2*(t*u)+1<t^2 := by rw [ht]; nlinarith
  have lb : 2*t+1<t^2 := by rw [ht]; nlinarith
  have hA := xor_blocks (2*(n+2)) (u^2) (u^2) 0 (2*(t*u)+1) (by positivity) (hp ▸ la)
  have hB := xor_blocks (2*(n+2)) (u^2) (u^2-1) 0 (2*t+1) (by positivity) (hp ▸ lb)
  rw [←hp] at hA hB
  simp only [add_zero, Nat.xor_self, Nat.zero_xor, zero_mul, zero_add] at hA
  simp only [add_zero, odd_xor_pred ho, Nat.zero_xor, one_mul] at hB
  have w0 : (t*u)^2 = u^2*t^2 := by ring
  have wp : (t*u+1)^2 = u^2*t^2+(2*(t*u)+1) := by ring
  have wm : (t*u-1)^2 = (u^2-1)*t^2+(2*t+1) := by
    have htu : 1 ≤ t*u := by rw [ht]; nlinarith
    have hu : 1 ≤ u^2 := by nlinarith
    zify [htu, hu]
    have ht' : (t:ℤ) = 2*(u:ℤ)+2 := by exact_mod_cast ht
    rw [ht']
    ring
  change IsSquare ((t*u)^2 ^^^ (t*u+1)^2) ∧ IsSquare ((t*u)^2 ^^^ (t*u-1)^2)
  rw [w0, wp, wm, hA, hB]
  constructor
  · exact ⟨2*u+1, by rw [ht]; ring⟩
  · exact ⟨t+1, by ring⟩

end SquareNeighbors


namespace SquareNeighbors

theorem xor_lt_same_quot {u v s : ℕ} (h : u / 2^s = v / 2^s) :
    u ^^^ v < 2^s := by
  have hz : (u ^^^ v) / 2^s = 0 := by
    rw [Nat.xor_div_two_pow, h, Nat.xor_self]
  have hpos : 0 < 2^s := by positivity
  exact (Nat.div_eq_zero_iff.mp hz).resolve_left (by omega)

theorem min_xor_lt {u v w s : ℕ} (hl : u ≤ v) (hr : v ≤ w) (h : w ≤ u + 2^s) :
    u ^^^ v < 2^s ∨ v ^^^ w < 2^s := by
  have hw := Nat.div_le_div_right (c := 2^s) h
  rw [Nat.add_div_right _ (by positivity)] at hw
  have hv := Nat.div_le_div_right (c := 2^s) hl
  have hv' := Nat.div_le_div_right (c := 2^s) hr
  by_cases hab : u / 2^s = v / 2^s
  · exact Or.inl (xor_lt_same_quot hab)
  · exact Or.inr (xor_lt_same_quot (by omega))

theorem smaller_xor {k s : ℕ} (hk : 0 < k) (h : 4*k ≤ 2^s) :
    k^2 ^^^ (k-1)^2 < 2^s ∨ k^2 ^^^ (k+1)^2 < 2^s := by
  rcases k with _|k
  · omega
  simp only [Nat.add_one_sub_one]
  rw [Nat.xor_comm ((k+1)^2) (k^2)]
  apply min_xor_lt
  · nlinarith
  · nlinarith
  · nlinarith

end SquareNeighbors


namespace SquareNeighbors

/-- A positive odd number whose square is 1 modulo 2t is 1 or −1 modulo t. -/
theorem root_form {d r : ℕ} (h : 2^(d+2) ∣ r^2-1) (hr : Odd r) :
    2^(d+1) ∣ r-1 ∨ 2^(d+1) ∣ r+1 := by
  obtain ⟨q,rfl⟩ := hr
  have hs : (2*q+1)^2-1 = 4*(q*(q+1)) := by
    have he : (2*q+1)^2=4*(q*(q+1))+1 := by ring
    omega
  rw [hs,show 2^(d+2)=4*2^d by ring] at h
  have hm := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) h
  by_cases hq : Odd q
  · have hd := (Nat.coprime_two_left.mpr hq).pow_left d |>.dvd_of_dvd_mul_left hm
    right
    rw [show 2*q+1+1 = 2*(q+1) by omega, pow_succ', Nat.mul_dvd_mul_iff_left (by decide)]
    exact hd
  · have hq' : Odd (q+1) := by rw [Nat.odd_iff] at *;omega
    have hd := (Nat.coprime_two_left.mpr hq').pow_left d |>.dvd_of_dvd_mul_right hm
    left
    simpa [pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0<2)] using
      Nat.mul_dvd_mul_left 2 hd

end SquareNeighbors


namespace SquareNeighbors
open OMA.S_oeis_a224242

private theorem square_of_shape (n : ℕ) : IsSquare (2*(2^(n+2)*(2^(n+1)-1))+1) := by
  let u := 2^(n+1)-1
  have ht : 2^(n+2) = 2*u+2 := by
    dsimp [u]
    rw [pow_succ (2:ℕ) (n+1)]
    have : 0 < 2^(n+1) := by positivity
    omega
  refine ⟨2*u+1,?_⟩
  change 2*(2^(n+2)*u)+1 = _
  rw [ht]
  ring

/-- The four additional positive indices in the exhaustive unsigned 64-bit range. -/
theorem four_exceptions (k : ℕ)
    (hk : k ∈ [60188705974796,1286448054958360,5109760075990972,263413278050849288]) :
    P k ∧ ∀ n : ℕ, k ≠ 2^(n+2)*(2^(n+1)-1) := by
  have check : ∀ a ∈ [60188705974796,1286448054958360,5109760075990972,263413278050849288],
      P a ∧ ¬IsSquare (2*a+1) := by decide +kernel
  obtain ⟨hp,hn⟩ := check k hk
  exact ⟨hp,fun n he => hn (he ▸ square_of_shape n)⟩

end SquareNeighbors


namespace SquareNeighbors

def X (x : ℤ) : ℕ := (x^2).toNat ^^^ ((x+1)^2).toNat

-- The bitwise addition identity is also used in Squee451's A224511 proof, #61561.
private theorem xor_add_and (a b : ℕ) : (a ^^^ b) + 2 * (a &&& b) = a + b := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp
  | bit u a ih =>
    obtain ⟨v, b, rfl⟩ : ∃ v c, b = Nat.bit v c :=
      ⟨b.bodd, b.div2, (Nat.bit_bodd_div2 b).symm⟩
    rw [Nat.xor_bit, Nat.land_bit]
    have h := ih b
    cases u <;> cases v <;> simp [Nat.bit] <;> omega

theorem low_difference {x : ℤ} (s : ℕ) (h : (2:ℤ)^s ∣ x) :
    ∃ v : ℤ, (X x : ℤ) = 2*x+1+2*((2:ℤ)^s)^2*v := by
  have ha : 2^(2*s) ∣ (x^2).toNat := by
    obtain ⟨u,hu⟩ := h
    have he : ((x^2).toNat:ℤ)=x^2 := Int.toNat_of_nonneg (sq_nonneg x)
    have hd : (2:ℤ)^(2*s) ∣ ((x^2).toNat:ℤ) := by
      refine ⟨u^2,?_⟩
      rw [he,hu,show 2*s=s*2 by omega,pow_mul]
      ring
    exact_mod_cast hd
  have hm : 2^(2*s) ∣ ((x^2).toNat &&& X x) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.and_mod_two_pow,Nat.mod_eq_zero_of_dvd ha,Nat.zero_and]
  obtain ⟨u,hu⟩ := hm
  refine ⟨u,?_⟩
  have he := xor_add_and (x^2).toNat (X x)
  have hc : (x^2).toNat ^^^ X x = ((x+1)^2).toNat := by simp [X]
  rw [hc,hu] at he
  zify at he
  rw [Int.toNat_of_nonneg (sq_nonneg x),Int.toNat_of_nonneg (sq_nonneg (x+1)),
    show 2*s=s*2 by omega,pow_mul] at he
  nlinarith

/-- An absolute value representation with the sign attached to the constant, for either neighbor. -/
theorem low_root {x : ℤ} {s r : ℕ} (h : (2:ℤ)^(s+1) ∣ x)
    (hw : r^2=X x) : ∃ i : ℕ, (r:ℤ)=(2:ℤ)^(s+1)*i+1 ∨ (r:ℤ)=(2:ℤ)^(s+1)*i-1 := by
  obtain ⟨q,hq⟩ := low_difference (s+1) h
  have et : (r:ℤ)^2=(X x:ℤ) := by exact_mod_cast hw
  obtain ⟨m,hm⟩ := h
  let t : ℤ := 2^(s+1)
  have hp : 0<t := by dsimp [t];positivity
  change x=t*m at hm
  change (X x:ℤ)=2*x+1+2*t^2*q at hq
  have he : (r:ℤ)^2-1=2*t*(m+t*q) := by rw [et,hq,hm];ring
  have ho : Odd r := by
    rw [Nat.odd_iff]
    have hz : (r:ℤ)^2%2=1 := by
      have := congrArg (fun u : ℤ => u%2) he
      rw [Int.mul_assoc] at this
      omega
    by_contra hn
    have hh : ∃ v:ℕ, r=2*v := by exact ⟨r/2,by omega⟩
    obtain ⟨v,rfl⟩ := hh
    push_cast at hz
    rw [mul_pow] at hz
    omega
  have hn : 1≤r := by obtain ⟨z,hz⟩:=ho;omega
  have hd : 2^(s+2) ∣ r^2-1 := by
    have hp' : (2:ℤ)^(s+2) ∣ ((r^2-1:ℕ):ℤ) := by
      zify [show 1≤r^2 by nlinarith]
      exact ⟨m+t*q,by rw [he,pow_succ (2:ℤ) (s+1)]; dsimp [t];ring⟩
    exact_mod_cast hp'
  rcases root_form hd ho with hh|hh
  · obtain ⟨i,hi⟩ := hh
    refine ⟨i,Or.inl ?_⟩
    zify [hn] at hi;omega
  · obtain ⟨i,hi⟩ := hh
    refine ⟨i,Or.inr ?_⟩
    zify at hi;omega

end SquareNeighbors

namespace SquareNeighbors

private theorem even_gap {t b : ℤ} (he : Even t) (ht : t<2*b^2) : t+2≤2*b^2 := by
  obtain ⟨v,rfl⟩:=he;omega

theorem coefficient_size {t b : ℤ} (ht : 16≤t) (he : Even t)
    (low : 2*(t*b+1)^2<t^3) : 2*b^2≤t := by
  have rough : -2*b<t := by
    by_contra! hn
    let z := -(t*b+1)
    have hmul := mul_le_mul_of_nonneg_left hn (show 0≤t by omega)
    have p : 2*t≤z := by dsimp [z];nlinarith [mul_nonneg (show 0≤t-5 by omega) (show 0≤t by omega)]
    have q : t^2≤4*z := by dsimp [z]; nlinarith [sq_nonneg (t-2)]
    have both := mul_le_mul p q (sq_nonneg t) (show 0≤z by omega)
    dsimp [z] at both
    nlinarith
  by_contra! hn
  have gap:=even_gap he hn
  have a:=mul_nonneg (sub_nonneg.mpr gap) (sq_nonneg t)
  have d:=mul_nonneg (show 0≤t+2*b by omega) (show 0≤2*t by omega)
  nlinarith

theorem quarter_size {t b : ℤ} (ht : 16≤t) (hb : 2*b^2≤t) : 4*|b|<t := by
  by_contra! hn
  have hh := mul_le_mul hn hn (by omega : 0≤t) (by positivity : 0≤4*|b|)
  rw [show 4*|b| *(4*|b|)=16*b^2 by rw [show 4*|b| *(4*|b|)=16*|b| ^2 by ring,sq_abs]] at hh
  nlinarith [mul_nonneg (show 0≤t-16 by omega) (show 0≤t by omega)]

end SquareNeighbors

namespace SquareNeighbors

private theorem basic_rep {s r : ℕ} {x : ℤ} (h : (2:ℤ)^(s+1) ∣ x)
    (hw : r^2=X x) :
    ∃ a b : ℤ, 2*x=a*((2:ℤ)^(s+1))^2+2*b*2^(s+1) ∧
      a%2=(b^2)%2 ∧ (r:ℤ)^2=(2^(s+1)*b+1)^2 := by
  let t : ℤ:=2^(s+1)
  obtain ⟨v,hv⟩ := low_difference (s+1) h
  have et : (r:ℤ)^2=(X x:ℤ) := by exact_mod_cast hw
  obtain ⟨i,hi|hi⟩ := low_root h hw
  · refine ⟨(i:ℤ)^2-2*v,i,?_,?_,?_⟩
    · rw [hi] at et; nlinarith
    · omega
    · rw [hi]
  · refine ⟨(i:ℤ)^2-2*v,-(i:ℤ),?_,?_,?_⟩
    · rw [hi] at et; nlinarith
    · rw [neg_sq];omega
    · rw [hi];ring

theorem coeff_shape {s r : ℕ} {k : ℤ} (q : ℤ) (hq : Odd q)
    (hk : k=2^(s+4)*q) (small : (8:ℤ)*k<((2:ℤ)^(s+4))^3) (pos : 0<k)
    (root : r^2=X k ∨ r^2=X (-k)) (low : 2*(r:ℤ)^2<((2:ℤ)^(s+4))^3) :
    let t := (2:ℤ)^(s+4)
    ∃ a b : ℤ, 2*k=a*t^2+2*b*t ∧ Odd b ∧ Odd a ∧ 1≤a ∧
      4*a≤t ∧ 2*b^2≤t ∧ 4*|b|<t := by
  let t : ℤ := 2^(s+4)
  change ∃ a b : ℤ, 2*k=a*t^2+2*b*t ∧ Odd b ∧ Odd a ∧ 1≤a ∧ 4*a≤t ∧ 2*b^2≤t ∧ 4*|b|<t
  have t16 : t=16*2^s := by dsimp [t];ring
  have ht : 16≤t := by
    rw [t16]
    have : 0<(2:ℤ)^s:=by positivity
    omega
  have he : Even t := ⟨8*2^s, by rw [t16];ring⟩
  have hp : t∣k := ⟨q,hk⟩
  obtain ⟨a,b,eq,par,hb⟩ : ∃ a b : ℤ, 2*k=a*t^2+2*b*t ∧ a%2=(b^2)%2 ∧ 2*b^2≤t := by
    rcases root with hh|hh
    · obtain ⟨a,b,eq,par,pow⟩:=basic_rep (s:=s+3) hp hh
      exact ⟨a,b,eq,par,coefficient_size ht he (pow ▸ low)⟩
    · obtain ⟨a,b,eq,par,pow⟩:=basic_rep (s:=s+3) (dvd_neg.mpr hp) hh
      refine ⟨-a,-b,?_,?_,?_⟩
      · change 2*(-k)=a*t^2+2*b*t at eq;nlinarith
      · rw [neg_sq];omega
      · rw [neg_sq];exact coefficient_size ht he (pow ▸ low)
  have hb4:=quarter_size ht hb
  have eq2 : 2*q=a*t+2*b := by
    apply mul_right_cancel₀ (show t ≠0 by omega)
    change k=t*q at hk
    nlinarith [eq]
  have aodd : Odd b := by
    obtain ⟨m,hm⟩ := hq
    rw [t16] at eq2
    ring_nf at eq2
    exact ⟨m-4*a*2^s,by nlinarith⟩
  have oa : Odd a := by
    rw [Int.odd_iff]
    have hbp : Odd (b^2) := aodd.pow
    rw [Int.odd_iff] at hbp
    omega
  have hbP := le_abs_self b
  have hbM := neg_le_abs b
  change 8*k<t^3 at small
  have hap : 0<a := by
    by_contra! ha
    obtain ⟨m,hm⟩:=oa
    have ha' : a≤-1 := by omega
    nlinarith only [eq,pos,mul_nonneg (show 0≤-1-a by omega) (sq_nonneg t),
      mul_nonneg (show 0≤t-2*b by omega) (show 0≤t by omega)]
  have bound : 4*a≤t := by
    by_contra! hh
    have h1 : t+4≤4*a := by omega
    have hh2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
    have hbmin := neg_abs_le b
    nlinarith [mul_nonneg (show 0≤4*t+8*b by omega) (show 0≤t by omega)]
  exact ⟨a,b,eq,aodd,oa,by omega,bound,hb,hb4⟩

end SquareNeighbors

namespace SquareNeighbors

private theorem middle (s H m n l : ℕ) (hm : m<2^s) (hn : n<2^s) (hl : l<(2^s)^2) :
    ((H*2^s+m)*(2^s)^2) ^^^ ((H*2^s+n)*(2^s)^2+l) = (m ^^^ n)*(2^s)^2+l := by
  have pow : (2^s)^2=2^(2*s) := by rw [mul_comm 2, pow_mul]
  have h:=xor_blocks (2*s) (H*2^s+m) (H*2^s+n) 0 l (by positivity) (pow ▸ hl)
  rw [←pow,xor_blocks s H H m n hm hn] at h
  simpa using h

private theorem middle_lt (s m n : ℕ) (hm : m<2^s) (hn : n<2^s) :
    m ^^^ n<2^s := xor_lt_same_quot (by rw [Nat.div_eq_of_lt hm,Nat.div_eq_of_lt hn])

theorem forward_eval (s : ℕ) (a b k : ℤ) (hp : 0<a)
    (hs : 2*k=a*((2:ℤ)^(s+4))^2+2*b*2^(s+4))
    (hc : b^2+a<2^(s+4)) (hb : 4*|b|<2^(s+4)) :
    let t := (2:ℤ)^(s+4)
    let d : ℤ := if b<0 then 1 else 0
    let f := (b^2).toNat ^^^ (b^2+a-d).toNat
    (X k:ℤ)=(f:ℤ)*t^2+d*t^2+2*b*t+1 ∧ (X k:ℤ)<t^3 := by
  let t := (2:ℤ)^(s+4)
  let d : ℤ:=if b<0 then 1 else 0
  let low := d*t^2+2*b*t+1
  let H := a^2*(4*2^s)+a*b
  have t16 : t=16*2^s := by dsimp [t];ring
  have ht : 16≤t := by
    rw [t16]
    have : 0<(2:ℤ)^s:=by positivity
    omega
  change 2*k=a*t^2+2*b*t at hs
  change b^2+a<t at hc
  change 4*|b|<t at hb
  have Hb : 4*H=a^2*t+4*a*b := by dsimp [H];rw [t16];ring
  have sq : k^2=(H*t+b^2)*t^2 := by
    have := congrArg (fun x : ℤ => x^2) hs
    have h2 := congrArg (fun x : ℤ => x*t^3) Hb
    nlinarith only [this,h2]
  have H0 : 0≤H := by
    by_contra! hh
    have : H*t≤ -t := by nlinarith [mul_nonneg (show 0≤-1-H by omega) (show 0≤t by omega)]
    nlinarith [mul_neg_of_neg_of_pos (by omega : H*t+b^2<0) (sq_pos_of_pos (by omega : 0<t)),sq_nonneg k]
  have m0 : 0≤b^2 := sq_nonneg b
  have m1 : b^2<t := by omega
  have hd : d=0 ∨ d=1 := by dsimp [d];split <;> simp
  have n0 : 0≤b^2+a-d := by omega
  have n1 : b^2+a-d<t := by omega
  have lo0 : 0≤low := by
    dsimp [low,d]
    split
    · have hb1 := neg_le_abs b
      nlinarith [mul_nonneg (show 0≤t+2*b by omega) (show 0≤t by omega)]
    · next hh => nlinarith [mul_nonneg (show 0≤b by omega) (show 0≤t by omega)]
  have lo1 : low<t^2 := by
    dsimp [low,d]
    split
    · next hh => nlinarith [mul_nonneg (show 0≤-1-b by omega) (show 0≤t by omega)]
    · have hb1 := le_abs_self b
      nlinarith [mul_nonneg (show 0≤t-2*b-1 by omega) (show 0≤t by omega)]
  have plus : (k+1)^2=(H*t+(b^2+a-d))*t^2+low := by dsimp [low];nlinarith
  let T := (2:ℕ)^(s+4)
  have et : (T:ℤ)=t := by simp [T,t]
  have conv {n:ℤ} (hn:0≤n) (hb:n<t) : n.toNat<T := by
    have : (n.toNat:ℤ)<(T:ℤ) := by rw [Int.toNat_of_nonneg hn,et];exact hb
    exact_mod_cast this
  have m := conv m0 m1
  have n := conv n0 n1
  have q : low.toNat<T^2 := by
    have : (low.toNat:ℤ)<(T:ℤ)^2 := by rw [Int.toNat_of_nonneg lo0,et]; exact lo1
    exact_mod_cast this
  have s0 : (k^2).toNat=(H.toNat*T+(b^2).toNat)*T^2 := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg (sq_nonneg k),Int.toNat_of_nonneg H0,Int.toNat_of_nonneg m0,et,sq]
  have s1 : ((k+1)^2).toNat=(H.toNat*T+(b^2+a-d).toNat)*T^2+low.toNat := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg (sq_nonneg (k+1)),Int.toNat_of_nonneg H0,Int.toNat_of_nonneg n0,
      Int.toNat_of_nonneg lo0,et,plus]
  let f := (b^2).toNat ^^^ (b^2+a-d).toNat
  have xf : X k=f*T^2+low.toNat := by
    unfold X; rw [s0,s1];exact middle (s+4) _ _ _ _ m n q
  have xf' : (X k:ℤ)=(f:ℤ)*t^2+low := by rw [xf];push_cast;rw [et,Int.toNat_of_nonneg lo0]
  have bound : (f:ℤ)<t := by
    rw [←et];exact_mod_cast middle_lt (s+4) _ _ m n
  change (X k:ℤ)=(f:ℤ)*t^2+d*t^2+2*b*t+1 ∧ (X k:ℤ)<t^3
  rw [xf'];constructor
  · dsimp [low];ring
  · nlinarith [mul_nonneg (show 0≤t-1-(f:ℤ) by omega) (sq_nonneg t)]

end SquareNeighbors

namespace SquareNeighbors

private theorem bound_root {t j : ℤ} (ht : 16≤t) (h4 : 4∣t) (small : (t*j+1)^2<t^3) :
    4*|j|≤t := by
  by_contra! hn
  obtain ⟨u,hu⟩:=h4
  have gap : t+4≤4*|j| := by omega
  have mult:=mul_le_mul_of_nonneg_right gap (show 0≤t by omega)
  have hh : t^2≤4*|t*j+1| := by
    by_cases hj : 0≤j
    · rw [abs_of_nonneg hj] at mult
      rw [abs_of_nonneg (by nlinarith [mul_nonneg (show 0≤t by omega) hj] : 0≤t*j+1)]
      nlinarith
    · rw [abs_of_neg (by omega : j<0)] at mult
      have hj0 := neg_le_abs (t*j+1)
      nlinarith
  have both := mul_le_mul hh hh (sq_nonneg t) (by positivity : 0≤4*|t*j+1|)
  rw [show 4*|t*j+1| * (4*|t*j+1|)=16*(t*j+1)^2 by
    rw [show 4*|t*j+1| * (4*|t*j+1|)=16*|t*j+1| ^2 by ring,sq_abs]] at both
  nlinarith [mul_nonneg (show 0≤t-16 by omega) (pow_nonneg (show 0≤t by omega) 3)]

theorem classify {s : ℕ} {a b k : ℤ} {r : ℕ}
    (pow : (2:ℤ)^(s+4)∣k) (fw : r^2=X k)
    (ha : 1≤a) (hs : 2*k=a*((2:ℤ)^(s+4))^2+2*b*2^(s+4)) (bo : Odd b)
    (hc : b^2+a<2^(s+4)) (hb : 4*|b|<2^(s+4)) :
    a=1 ∧ b= -1 := by
  let t : ℤ := 2^(s+4)
  let d : ℤ := if b<0 then 1 else 0
  let m := (b^2).toNat
  let n := (b^2+a-d).toNat
  let f := m ^^^ n
  have ed : d=0 ∨ d=1 := by dsimp [d];split <;> simp
  have m0 : 0≤b^2 := sq_nonneg b
  have et : (m:ℤ)=b^2 := Int.toNat_of_nonneg m0
  have en : (n:ℤ)=b^2+a-d := Int.toNat_of_nonneg (by omega)
  obtain ⟨eval,low⟩:=forward_eval s a b k ha hs hc hb
  change (X k:ℤ)=(f:ℤ)*t^2+d*t^2+2*b*t+1 at eval
  change (X k:ℤ)<t^3 at low
  change 4*|b|<t at hb
  have t4 : t=4*(4*2^s) := by dsimp [t];ring
  have ht : 16≤t := by
    rw [t4]
    have : 0<(2:ℤ)^s := by positivity
    omega
  obtain ⟨j,hj⟩ : ∃ j : ℤ,(r:ℤ)^2=(t*j+1)^2 := by
    obtain ⟨i,hi|hi⟩:=low_root (s:=s+3) pow fw
    · exact ⟨i,by rw [hi]⟩
    · exact ⟨-i,by change (r:ℤ)=t*i-1 at hi;rw [hi];ring⟩
  have num : (r:ℤ)^2=(X k:ℤ) := by exact_mod_cast fw
  have jbound:=bound_root (j:=j) ht (⟨_,t4⟩ : 4∣t) (by simpa only [←hj,num] using low)
  have eq : t*(2*(j-b))=t*(t*((f:ℤ)+d-j^2)) := by nlinarith only [num,eval,hj]
  have eq' := mul_left_cancel₀ (show t≠0 by omega) eq
  have ja:=le_abs_self j
  have jb:=neg_le_abs j
  have ba:=le_abs_self b
  have bb:=neg_le_abs b
  have zd : t ∣ 2*(j-b) := ⟨_,eq'⟩
  have ze := Int.eq_zero_of_abs_lt_dvd zd (abs_lt.mpr ⟨by omega,by omega⟩)
  have jval : j=b := by omega
  have fc : (f:ℤ)+d=b^2 := by
    have e : ((f:ℤ)+d-b^2)*t^2=0 := by rw [jval] at hj;nlinarith only [num,hj,eval]
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by positivity))
  have nf : m ^^^ f=n := by simp [f]
  by_cases sign : b<0
  · have dd : d=1 := by simp [d,sign]
    have fe : f=m-1 := by omega
    have om : Odd m := by
      have : Odd (m:ℤ) := et ▸ bo.pow (n:=2)
      exact_mod_cast this
    rw [fe,odd_xor_pred om] at nf
    have nn : (n:ℤ)=1 := by exact_mod_cast nf.symm
    have he : b^2+a=2 := by omega
    have bz : b= -1 := by
      by_contra h
      nlinarith [mul_nonneg (show 0≤-2-b by omega) (show 0≤-b by omega)]
    exact ⟨by rw [bz] at he;norm_num at he;omega,bz⟩
  · have dd : d=0 := by simp [d,sign]
    have fe : f=m := by omega
    rw [fe,Nat.xor_self] at nf
    have nn : (n:ℤ)=0 := by exact_mod_cast nf.symm
    omega

end SquareNeighbors

namespace SquareNeighbors
open OMA.S_oeis_a224242

/-- A simultaneous square-XOR solution with exact power-of-two divisor
`t = 2^(s+4)` and `8*k < t^3` is the known A059153 term of that valuation. -/
theorem cubic_exclusion (s q : ℕ) (hq : Odd q) (hit : P (2^(s+4)*q))
    (small : 8*(2^(s+4)*q)<(2^(s+4))^3) :
    2^(s+4)*q=2^(s+4)*(2^(s+3)-1) := by
  let t : ℕ:=2^(s+4)
  let k := t*q
  have hqpos : 0<q := by obtain ⟨z,hz⟩:=hq;omega
  have hk : 0<k := by dsimp [k,t];positivity
  have hf : X (k:ℤ)=k^2 ^^^ (k+1)^2 := by
    simp only [X,←Int.natCast_add_one,←Int.natCast_pow,Int.toNat_natCast]
  have hm : X (-(k:ℤ))=k^2 ^^^ (k-1)^2 := by
    have id : (-(k:ℤ)+1)^2=((k-1:ℕ):ℤ)^2 := by rw [Int.natCast_sub (by omega)];norm_num;ring
    simp only [X,neg_sq,id,←Int.natCast_pow,Int.toNat_natCast]
  have exp : t^3=2*2^(3*s+11) := by
    dsimp [t];rw [←pow_mul,show (s+4)*3=(3*s+11)+1 by omega,pow_succ];ring
  change 8*k<t^3 at small
  have hkB : 4*k≤2^(3*s+11) := by omega
  have edge := smaller_xor hk hkB
  obtain ⟨rp,ep⟩:=hit.1
  obtain ⟨rm,em⟩:=hit.2
  change k^2 ^^^ (k+1)^2=rp*rp at ep
  change k^2 ^^^ (k-1)^2=rm*rm at em
  have hpEq : rp^2=X (k:ℤ) := by rw [hf,ep,pow_two]
  have hmEq : rm^2=X (-(k:ℤ)) := by rw [hm,em,pow_two]
  obtain ⟨r,hr,hl⟩ : ∃ r:ℕ, (r^2=X (k:ℤ) ∨ r^2=X (-(k:ℤ))) ∧ 2*r^2<t^3 := by
    rcases edge with h|h
    · refine ⟨rm,Or.inr hmEq,?_⟩;rw [←hm,←hmEq] at h;omega
    · refine ⟨rp,Or.inl hpEq,?_⟩;rw [←hf,←hpEq] at h;omega
  have et : (t:ℤ)=(2:ℤ)^(s+4) := by simp [t]
  have ek : (k:ℤ)=(2:ℤ)^(s+4)*q := by simp [k,et]
  have oc : Odd (q:ℤ) := by exact_mod_cast hq
  have sm : 8*(k:ℤ)<((2:ℤ)^(s+4))^3 := by rw [←et];exact_mod_cast small
  have lo : 2*(r:ℤ)^2<((2:ℤ)^(s+4))^3 := by rw [←et];exact_mod_cast hl
  obtain ⟨a,b,eq,bo,_,ap,bd,bs,ab⟩ := coeff_shape (s:=s) (q:ℤ) oc ek sm
    (by exact_mod_cast hk) hr lo
  have hc : b^2+a<(2:ℤ)^(s+4) := by
    have hh : 0<(2:ℤ)^(s+4) := by positivity
    omega
  obtain ⟨rfl,rfl⟩ := classify (s:=s) (⟨_,ek⟩) hpEq ap eq bo hc ab
  have ht : (2:ℤ)^(s+4)=2*2^(s+3) := by rw [pow_succ']
  have hp : 1≤(2:ℕ)^(s+3) := by exact Nat.one_le_two_pow
  change k=t*(2^(s+3)-1)
  apply Int.ofNat_inj.mp
  push_cast [hp]
  rw [ht] at eq
  rw [et,ht]
  nlinarith only [eq]

end SquareNeighbors
