import OMAStatements.S_oeis_a360923

/-!
# Safe landings, prescribed depth and exceptional neighbors

These theorems use the literal Move, Reach and T from OEIS A360923.
Earlier trajectory bounds are due to Bekos et al. (2016) and Schoeters.
The source time formula was previously kernel-verified by xor2k in PR 55932.
-/

namespace Lander
open OMA.S_oeis_a360923

/-- Exactly this many legal moves, with altitude nonnegative at every visited state. -/
def Safe : ℕ → ℤ × ℤ → Prop
  | 0,p => p=(0,0)
  | h+1,p => 0≤p.2 ∧ ∃ q, Move p q ∧ Safe h q

def Viable (v z : ℤ) : Prop := 0≤z ∧ (v≤0 → v*(v+1)≤2*z)

def Capacity (h : ℕ) (v z : ℤ) : Prop := |v|≤h ∧ 4*z+2*v*(v-1)≤((h:ℤ)-v)^2

-- The unrestricted lower bound is the invariant used in xor2k's proof of A360923, PR 55932.
theorem necessary : ∀ (h : ℕ) (p : ℤ × ℤ), Reach h p (0,0) → Capacity h p.1 p.2
  | 0,p,hp => by change p=(0,0) at hp; subst p; norm_num [Capacity, Viable]
  | h+1,p,hp => by
    obtain ⟨q,hm,hq⟩ := hp
    obtain ⟨ha,hb⟩ := necessary h q hq
    rw [abs_le] at ha
    unfold Capacity; rw [abs_le]; push_cast
    rcases hm with a|a|a <;> rw [a] at ha hb <;> simp only at ha hb <;>
      exact ⟨⟨by linarith [ha.1],by linarith [ha.2]⟩,by nlinarith [ha.1,ha.2]⟩

theorem safe_reach : ∀ (h : ℕ) p, Safe h p → Reach h p (0,0)
  | 0,_,hp => hp
  | h+1,_,⟨_,q,hm,hq⟩ => ⟨q,hm,safe_reach h q hq⟩

theorem safe_viable : ∀ (h : ℕ) p, Safe h p → Viable p.1 p.2
  | 0,p,hp => by change p=(0,0) at hp; subst p; norm_num [Capacity, Viable]
  | h+1,p,⟨hz,q,hm,hq⟩ => by
    obtain ⟨ha,hb⟩ := safe_viable h q hq
    refine ⟨hz,fun hv => ?_⟩
    by_cases pos : p.1=0
    · simp [pos]; omega
    · rcases hm with a|a|a <;> rw [a] at ha hb <;> simp only at ha hb <;>
        have v := hb (by omega) <;> nlinarith

private theorem twice_gap (x y : ℤ) (h : 2*y<x*(x+1)) : 2*y≤x*(x+1)-2 := by
  have e : Even (x*(x+1)) := by
    rcases Int.even_or_odd x with hx|hx
    · exact hx.mul_right _
    · exact (hx.add_odd (by decide : Odd (1:ℤ))).mul_left _
  obtain ⟨k,hk⟩ := e
  omega

private theorem choose_down (h : ℕ) (d z : ℤ) (hd : 0≤d) (hz : d*(d-1)≤2*z)
    (ha : d≤(h:ℤ)+1) (hb : 4*z+2*d*(d+1)≤((h:ℤ)+1+d)^2) :
    ∃ e : ℤ, (e=d+1 ∨ e=d ∨ e=d-1) ∧ 0≤e ∧ e≤h ∧
      e*(e+1)≤2*z ∧ 4*(z-e)+2*e*(e+1)≤((h:ℤ)+e)^2 := by
  by_cases h1 : d+1≤(h:ℤ) ∧ (d+1)*(d+2)≤2*z
  · exact ⟨d+1,Or.inl rfl,by omega,h1.1,by nlinarith [h1.2],by nlinarith⟩
  by_cases h2 : d≤(h:ℤ) ∧ d*(d+1)≤2*z
  · refine ⟨d,Or.inr (Or.inl rfl),hd,h2.1,h2.2,?_⟩
    by_cases edge : d=(h:ℤ)
    · rw [←edge] at hb ⊢
      ring_nf at hb ⊢; omega
    · have lim := twice_gap (d+1) z (by have := not_and.mp h1 (show d+1≤(h:ℤ) by omega); linarith)
      have sq := mul_self_le_mul_self (show 0≤2*d+1 by omega) (show 2*d+1≤(h:ℤ)+d by omega)
      nlinarith
  · have ed : 0<d := by
      by_contra! hh; have : d=0 := by omega
      subst d; norm_num at hz h2; omega
    refine ⟨d-1,Or.inr (Or.inr rfl),by omega,by omega,by nlinarith,?_⟩
    by_cases edge : d=(h:ℤ)+1
    · have e : (h:ℤ)=d-1 := by omega
      rw [e] at hb ⊢; nlinarith
    · have lim := twice_gap d z (by have := not_and.mp h2 (show d≤(h:ℤ) by omega); omega)
      have sq := mul_self_le_mul_self (show 0≤2*d-1 by omega) (show 2*d-1≤(h:ℤ)+(d-1) by omega)
      nlinarith

theorem sufficient (h : ℕ) : ∀ (v z : ℤ), Viable v z → Capacity h v z → Safe h (v,z) := by
  induction h with
  | zero =>
    intro v z ⟨hz,_⟩ ⟨ha,hb⟩
    have e : v=0 := by simpa using ha
    subst v; simp at hb; have : z=0 := by omega
    subst z; rfl
  | succ h ih =>
    intro v z ⟨hz,hv⟩ ⟨ha,hb⟩
    rw [abs_le] at ha; push_cast at ha hb
    refine ⟨hz,?_⟩
    by_cases vp : 0<v
    · refine ⟨(v-1,z+(v-1)), Or.inr (Or.inr rfl), ih _ _ ⟨by omega,?_⟩ ⟨?_,?_⟩⟩
      · intro h0; have : v=1 := by omega
        subst v; simp; omega
      · rw [abs_le]; omega
      · nlinarith
    · obtain ⟨e,hm,he,eh,slow,fast⟩ := choose_down h (-v) z (by omega) (by have := hv (by omega); nlinarith) (by omega) (by nlinarith)
      refine ⟨(-e,z-e),?_,ih _ _ ⟨?_,?_⟩ ⟨?_,?_⟩⟩
      · rcases hm with hh|hh|hh
        · right;right; ext <;> dsimp <;> linarith
        · right;left; ext <;> dsimp <;> linarith
        · left; ext <;> dsimp <;> linarith
      · by_cases h0 : e=0
        · omega
        have sq := mul_nonneg he (show 0≤e-1 by omega); nlinarith
      · intro _; nlinarith
      · rw [abs_le]; omega
      · nlinarith

theorem safe_iff (h : ℕ) (v z : ℤ) : Safe h (v,z) ↔ Viable v z ∧ Reach h (v,z) (0,0) :=
  ⟨fun p => ⟨safe_viable h _ p,safe_reach h _ p⟩,fun ⟨a,b⟩ => sufficient h v z a (necessary h _ b)⟩
end Lander

namespace Lander
open OMA.S_oeis_a360923

/-- The trajectory visits some state satisfying P, including either endpoint. -/
def Via (n : ℕ) (p q : ℤ × ℤ) (P : ℤ × ℤ → Prop) : Prop :=
  ∃ a b r, a+b=n ∧ Reach a p r ∧ P r ∧ Reach b r q

theorem append {a b : ℕ} {p q r : ℤ × ℤ} (h : Reach a p q) (j : Reach b q r) : Reach (a+b) p r := by
  induction a generalizing p with
  | zero => change p=q at h; simpa [h] using j
  | succ a ih => obtain ⟨s,m,hs⟩ := h; rw [Nat.succ_add]; exact ⟨s,m,ih hs⟩

private theorem prefix_via {a b : ℕ} {p q r : ℤ × ℤ} {P : ℤ × ℤ → Prop}
    (h : Reach a p q) (j : Via b q r P) : Via (a+b) p r P := by
  obtain ⟨t,u,s,e,hs,ps,sr⟩ := j; exact ⟨a+t,u,s,by omega,append h hs,ps,sr⟩

private theorem suffix_via {a b : ℕ} {p q r : ℤ × ℤ} {P : ℤ × ℤ → Prop}
    (h : Via a p q P) (j : Reach b q r) : Via (a+b) p r P := by
  obtain ⟨t,u,s,e,hs,ps,sr⟩ := h; exact ⟨t,u+b,s,by omega,hs,ps,append sr j⟩

private theorem at_start {n : ℕ} {p q : ℤ × ℤ} {P : ℤ × ℤ → Prop}
    (h : Reach n p q) (hp : P p) : Via n p q P := ⟨0,n,p,by omega,rfl,hp,h⟩

private theorem down_to_rest (c : ℤ) : ∀ (n : ℕ) (p q : ℤ × ℤ), Reach n p q →
    p.2≤c → p.1≤0 → 0≤q.1 → Via n p q (fun r => r.1=0 ∧ r.2≤c) := by
  intro n; induction n with
  | zero => intro p q h hz hv he; change p=q at h; subst q; exact at_start rfl ⟨by omega,hz⟩
  | succ n ih =>
    intro p q h hz hv he
    by_cases s : p.1=0
    · exact at_start h ⟨s,hz⟩
    obtain ⟨r,m,rest⟩ := h
    have data : r.1≤0 ∧ r.2≤c := by rcases m with e|e|e <;> rw [e] <;> dsimp <;> constructor <;> omega
    have b := ih r q rest data.2 data.1 he
    have step : Reach 1 p r := ⟨r,m,rfl⟩
    simpa [Nat.add_comm] using prefix_via step b

/-- Starting above c, a path to a point at or below c contains a downward-moving
(or stopped) state at or below c. The first crossing gives such a state. -/
private theorem enters (c : ℤ) : ∀ (n : ℕ) (p q : ℤ × ℤ), Reach n p q →
    c<p.2 → q.2≤c → Via n p q (fun r => r.1≤0 ∧ r.2≤c) := by
  intro n; induction n with
  | zero => intro p q h hp hq; change p=q at h; subst q; omega
  | succ n ih =>
    intro p q h hp hq
    obtain ⟨r,m,rest⟩ := h
    have step : Reach 1 p r := ⟨r,m,rfl⟩
    by_cases high : c<r.2
    · simpa [Nat.add_comm] using prefix_via step (ih r q rest high hq)
    · have hvr : r.1≤0 := by rcases m with e|e|e <;> rw [e] at high ⊢ <;> dsimp at high ⊢ <;> omega
      simpa [Nat.add_comm] using prefix_via step (at_start rest (P:= fun s => s.1≤0 ∧ s.2≤c) ⟨hvr,by omega⟩)

theorem underground_rest {n : ℕ} {p : ℤ × ℤ} {c : ℤ} (high : c<p.2) :
    Via n p (0,0) (fun r => r.2≤c) ↔ Via n p (0,0) (fun r => r.1=0 ∧ r.2≤c) := by
  constructor
  · rintro ⟨a,b,q,e,pq,hq,qe⟩
    obtain ⟨u,v,r,f,pr,⟨vr,zr⟩,rq⟩ := enters c a p q pq high hq
    have stop := down_to_rest c (v+b) r (0,0) (append rq qe) zr vr (by decide)
    have full := prefix_via pr stop
    rwa [show u+(v+b)=n by omega] at full
  · rintro ⟨a,b,r,e,hp,⟨_,hr⟩,hq⟩; exact ⟨a,b,r,e,hp,hr,hq⟩

end Lander

namespace Lander
open OMA.S_oeis_a360923

private theorem shift (c : ℤ) : ∀ (n : ℕ) (p q : ℤ × ℤ), Reach n p q →
    Reach n (p.1,p.2+c) (q.1,q.2+c) := by
  intro n; induction n with
  | zero => intro p q h; change p=q at h; subst q; rfl
  | succ n ih =>
    rintro p q ⟨r,m,rest⟩
    refine ⟨_,?_,ih r q rest⟩
    rcases m with e|e|e <;> rw [e] <;> simp [Move,add_right_comm]

private theorem flip : ∀ (n : ℕ) (p q : ℤ × ℤ), Reach n p q → Reach n (-p.1,-p.2) (-q.1,-q.2) := by
  intro n; induction n with
  | zero => intro p q h; change p=q at h; subst q; rfl
  | succ n ih =>
    rintro p q ⟨r,m,rest⟩; refine ⟨_,?_,ih r q rest⟩
    rcases m with e|e|e <;> rw [e] <;> simp [Move] <;> omega

private theorem cap_mono {n : ℕ} {v x y : ℤ} (xy : x≤y) (h : Capacity n v y) : Capacity n v x :=
  ⟨h.1,by linarith [h.2]⟩

/-- Exact horizons for successful trajectories required to visit depth b below ground.
The two inequalities are precisely the two rest-to-point travel time bounds. -/
theorem depth_iff (n : ℕ) (v z b : ℤ) (ok : Viable v z) (hb : 0<b) :
    Via n (v,z) (0,0) (fun p => p.2≤ -b) ↔
      ∃ i j : ℕ, i+j=n ∧ Capacity i v (z+b) ∧ Capacity j 0 b := by
  rw [underground_rest (p:=(v,z)) (c:= -b) (by dsimp; linarith [ok.1])]
  constructor
  · rintro ⟨i,j,⟨w,a⟩,t,h0,⟨rfl',low⟩,h1⟩
    dsimp at rfl' low; subst w
    have first : Reach i (v,z-a) (0,0) := by simpa [sub_eq_add_neg] using shift (-a) i _ _ h0
    have last : Reach j (0,-a) (0,0) := by simpa using flip j _ _ h1
    exact ⟨i,j,t,cap_mono (by linarith) (necessary i _ first),cap_mono (by linarith) (necessary j _ last)⟩
  · rintro ⟨i,j,t,one,two⟩
    have v1 : Viable v (z+b) := ⟨by linarith [ok.1],fun hv => by linarith [ok.2 hv]⟩
    have v2 : Viable 0 b := by simp [Viable]; omega
    have first := safe_reach i _ (sufficient i v (z+b) v1 one)
    have last := safe_reach j _ (sufficient j 0 b v2 two)
    refine ⟨i,j,(0,-b),t,?_,⟨rfl,le_rfl⟩,?_⟩
    · simpa using shift (-b) i _ _ first
    · simpa using flip j _ _ last

/-- Even allowing motion below ground, every shortest landing from a viable state stays
at nonnegative altitude. Any trajectory crossing below zero loses at least two moves. -/
theorem crash_loses_two (n : ℕ) (v z : ℤ) (ok : Viable v z)
    (crashed : Via n (v,z) (0,0) (fun p => p.2<0)) :
    ∃ i, i+2≤n ∧ Safe i (v,z) := by
  have h : Via n (v,z) (0,0) (fun p => p.2≤ -1) := by
    obtain ⟨a,b,s,t,h,p,q⟩ := crashed; exact ⟨a,b,s,t,h,by omega,q⟩
  obtain ⟨i,j,t,first,last⟩ := (depth_iff n v z 1 ok (by decide)).1 h
  have len : 2≤j := by
    by_contra! small
    interval_cases j <;> norm_num [Capacity] at last
  exact ⟨i,by omega,sufficient i _ _ ok (cap_mono (by omega) first)⟩
end Lander

namespace Lander
open OMA.S_oeis_a360923

private theorem viable_nat (i j : ℕ) : Viable i j := by
  refine ⟨by positivity,fun h => ?_⟩
  have : i=0 := by omega
  simp [this]
private theorem reach_of_cap {i j h : ℕ} (cap : Capacity h i j) : Reach h ((i:ℤ),(j:ℤ)) (0,0) :=
  safe_reach h _ (sufficient h _ _ (viable_nat i j) cap)
private theorem cap_time (i j : ℕ) : Capacity (T i j) i j := by
  apply necessary (T i j) ((i:ℤ),(j:ℤ))
  apply Nat.sInf_mem (s := {n : ℕ | Reach n ((i:ℤ),(j:ℤ)) (0,0)})
  refine ⟨4*j+4*i+4,reach_of_cap ?_⟩
  unfold Capacity; rw [abs_of_nonneg (Nat.cast_nonneg i)]; push_cast
  exact ⟨by linarith,by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℤ) i) (Nat.cast_nonneg (α:=ℤ) j),sq_nonneg (j:ℤ),sq_nonneg (i:ℤ)]⟩
private theorem time_le {i j h : ℕ} (cap : Capacity h i j) : T i j ≤ h :=
  Nat.sInf_le (s := {n : ℕ | Reach n ((i:ℤ),(j:ℤ)) (0,0)}) (reach_of_cap cap)

private theorem down_box {i j u w h : ℕ} (hi : u ≤ i) (hj : w ≤ j) (cap : Capacity h i j) : Capacity h u w := by
  obtain ⟨a,b⟩ := cap
  rw [abs_of_nonneg (Nat.cast_nonneg i)] at a
  have iu : (u:ℤ) ≤ i := by exact_mod_cast hi
  have jw : (w:ℤ) ≤ j := by exact_mod_cast hj
  have prod : (u:ℤ)*(u-1) ≤ (i:ℤ)*(i-1) := by
    by_cases e : u=i
    · simp [e]
    · nlinarith [mul_nonneg (show 0 ≤ (i:ℤ)-u by omega) (show 0 ≤ (i:ℤ)+u-1 by omega)]
  have sq := mul_self_le_mul_self (show 0 ≤ (h:ℤ)-i by omega) (show (h:ℤ)-i ≤ (h:ℤ)-u by omega)
  exact ⟨by rw [abs_of_nonneg (Nat.cast_nonneg u)];omega,by nlinarith⟩

private theorem large_enough {i j h : ℕ} (ne : i ≠ 1 ∨ j ≠ 0) (cap : Capacity h i j) : 2*i ≤ h := by
  obtain ⟨a,b⟩ := cap
  rw [abs_of_nonneg (Nat.cast_nonneg i)] at a
  by_contra! bad
  have sq := mul_self_le_mul_self (show 0 ≤ (h:ℤ)-i by omega) (show (h:ℤ)-i ≤ (i:ℤ)-1 by omega)
  by_cases small : i ≤ 1
  · interval_cases i
    · omega
    · have e : h=1 := by omega
      subst h; norm_num at b; omega
  · have hh : 0 ≤ ((i:ℤ)-2)*i := mul_nonneg (by omega) (by positivity)
    nlinarith

private theorem ordinary {i j u w : ℕ} (hi : u ≤ i+1) (hj : w ≤ j+1) (ne : i ≠ 1 ∨ j ≠ 0) : T u w ≤ T i j+3 := by
  have h := cap_time i j
  have g := large_enough ne h
  apply time_le; apply down_box hi hj
  obtain ⟨a,b⟩ := h
  unfold Capacity; rw [abs_of_nonneg (by positivity)]; push_cast
  exact ⟨by omega,by nlinarith [show (2:ℤ)*i ≤ T i j by exact_mod_cast g]⟩

private theorem initial : T 1 0=1 ∧ T 2 1=5 := by
  have a := cap_time 1 0; have b := cap_time 2 1
  have h1 : T 1 0 ≤ 1 := time_le (by norm_num [Capacity])
  have h2 : T 2 1 ≤ 5 := time_le (by norm_num [Capacity])
  norm_num [Capacity] at a b
  have : 5 ≤ T 2 1 := by by_contra! hh; interval_cases h : T 2 1 <;> simp_all
  omega

/-- Of all pairs of neighbors, the unique directed increase greater than three
is from (1,0) to (2,1). The two times are respectively one and five. -/
theorem neighbor_exception (i j u w : ℕ) (hi : u ≤ i+1) (hj : w ≤ j+1) :
    T i j+3 < T u w ↔ i=1 ∧ j=0 ∧ u=2 ∧ w=1 := by
  constructor
  · intro inc
    by_cases ne : i ≠ 1 ∨ j ≠ 0
    · have := ordinary hi hj ne; omega
    push Not at ne; obtain ⟨rfl,rfl⟩ := ne
    refine ⟨rfl,rfl,?_⟩
    by_contra! different
    have b : T u w ≤ 4 := by
      apply time_le
      interval_cases u <;> interval_cases w <;> norm_num [Capacity] <;> simp_all
    rw [initial.1] at inc; omega
  · rintro ⟨rfl,rfl,rfl,rfl⟩; rw [initial.1,initial.2]; decide
end Lander

#print axioms Lander.safe_iff
#print axioms Lander.depth_iff
#print axioms Lander.crash_loses_two
#print axioms Lander.neighbor_exception
