import EndpointReplay
import Backward
/-! STATUS: PARTIAL. Centered second differences for literal harmonic chains. -/
namespace HarmonicBlocks
open Finset

noncomputable def center (j : ℕ) : ℝ := j + 1/2

private theorem Chain.product_bounds {u : ℕ → ℕ} (h : Chain u) (n : ℕ) :
    let a := u n
    let b := u (n+1)
    let d := u (n+2)
    prodMiddle b*a^2 ≤ prodOuter a d*a^2+prodMiddle b ∧
    prodOuter a (d-1)*a^2 ≤ prodMiddle b*a^2+prodOuter a (d-1) := by
  dsimp only
  let a := u n
  let b := u (n+1)
  let d := u (n+2)
  have ha : 0 < a := (h.positive_large _).1
  have hab : a ≤ b := by have : 2*a < b := h.double_lt n; omega
  have hbd : b < d := by have : 2*b < d := h.double_lt (n+1); omega
  have hpos : mass a b < mass b d := (h.increment n).1
  have hlow : mass b (d-1) ≤ mass a b := by
    by_contra! hh
    have hx := Nat.sInf_le (s:={j : ℕ | block u n < mass b j}) hh
    have hd : d = sInf {j : ℕ | block u n < mass b j} := h.next n
    omega
  constructor
  · by_contra! hf
    exact (not_lt_of_ge hpos.le) ((compare_blocks a b d ha hab hbd.le).2 hf)
  · by_contra! hf
    exact (not_lt_of_ge hlow) ((compare_blocks a b (d-1) ha hab (by omega)).1 hf)

theorem Chain.curvature_bounds {u : ℕ → ℕ} (h : Chain u) (n : ℕ) (L : ℝ)
    (hL3 : L ≤ 3)
    (hband : ((u (n+1):ℝ)+1)/((u n:ℝ)+1) ≤ L ∧ L ≤ ((u (n+1):ℝ)+2)/(u n:ℝ))
    (hsize : 3 ≤ u n) :
    -(16/(u n:ℝ)) ≤ delta L (fun i => center (u i)) n ∧
      delta L (fun i => center (u i)) n ≤ 1 + 41/(u n:ℝ) := by
  let a : ℝ := u n
  let x := center (u n)
  let y := center (u (n+1))
  let z := center (u (n+2))
  have ha : 3 ≤ a := by dsimp [a]; exact_mod_cast hsize
  have hp : 0 < a := by linarith
  have hxx : x = a+1/2 := rfl
  have hx : 0 < x := by linarith
  have hy : 0 < y := by dsimp [y,center]; positivity
  have hd : 1 ≤ u (n+2) := (h.positive_large _).1
  have hp_bounds := h.product_bounds n
  dsimp only at hp_bounds
  have pp (k : ℕ) : (prodOuter (u n) k : ℝ) = 4*x*center k := by
    simp [prodOuter,x,center]; ring
  have pq : (prodMiddle (u (n+1)) : ℝ) = 4*y^2 := by
    simp [prodMiddle,y,center]; ring
  have pz : center (u (n+2)-1) = z-1 := by simp [z,center,Nat.cast_sub hd]; ring
  have hl0 : (prodMiddle (u (n+1)):ℝ)*a^2 ≤
      (prodOuter (u n) (u (n+2)):ℝ)*a^2 + (prodMiddle (u (n+1)):ℝ) := by
    dsimp [a]; exact_mod_cast hp_bounds.1
  have hu0 : (prodOuter (u n) (u (n+2)-1):ℝ)*a^2 ≤
      (prodMiddle (u (n+1)):ℝ)*a^2 + (prodOuter (u n) (u (n+2)-1):ℝ) := by
    dsimp [a]; exact_mod_cast hp_bounds.2
  rw [pq,pp] at hl0
  rw [pq,pp,pz] at hu0
  change _ ≤ 4*x*z*a^2 + _ at hl0
  have hab1 := (div_le_iff₀ (by positivity)).mp hband.1
  have hab2 := (le_div_iff₀ (show (0:ℝ)<u n from hp)).mp hband.2
  have he1 : -(3:ℝ) ≤ y - L*x := by
    dsimp [x,y,center]
    linarith
  have he2 : y - L*x ≤ 3 := by
    dsimp [x,y,center]
    linarith
  have hy4 : y ≤ 4*a := by
    have h1 : y ≤ L*(a+1)+(-1/2) := by dsimp [a,y,center]; linarith
    have hh := mul_le_mul_of_nonneg_right hL3 (show 0 ≤ a+1 by linarith)
    linarith
  have hysq := mul_le_mul hy4 hy4 hy.le (by linarith : 0 ≤ 4*a)
  let Q := y^2/x
  have hQ : Q*x = y^2 := div_mul_cancel₀ _ hx.ne'
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hQ16 : Q ≤ 16*a := by
    apply (div_le_iff₀ hx).mpr
    nlinarith
  have hpos : 0 < a^2 := by positivity
  have hl : Q*(a^2-1) ≤ z*a^2 := by
    apply (mul_le_mul_iff_right₀ hx).mp
    nlinarith only [hl0, congrArg (fun t => t*(a^2-1)) hQ,hQ]
  have hh : (z-1)*(a^2-1) ≤ Q*a^2 := by
    apply (mul_le_mul_iff_right₀ hx).mp
    nlinarith only [hu0,congrArg (fun t => t*a^2) hQ]
  have hlz : -(16/a) ≤ z-Q := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    have heq : a^2 * -(16/a) = -16*a := by field_simp
    rw [heq]
    nlinarith only [hl,hQ16]
  have huz : z-Q ≤ 1+32/a := by
    have hP : 0 < a^2-1 := by nlinarith
    apply (mul_le_mul_iff_right₀ hP).mp
    have heq : (a^2-1)*(1+32/a) = (a^2-1)+32*a-32/a := by field_simp; ring
    rw [heq]
    have hh32 : 32/a ≤ 16*a := by apply (div_le_iff₀ hp).mpr; nlinarith
    nlinarith only [hh,hQ16,hh32]
  have hdlt : delta L (fun i => center (u i)) n = z-Q + (y-L*x)^2/x := by
    change z-2*L*y+L^2*x = z-y^2/x+(y-L*x)^2/x
    field_simp; ring
  have herr0 : 0 ≤ (y-L*x)^2/x := by positivity
  have herr : (y-L*x)^2/x ≤ 9/a := by
    apply (div_le_div_iff₀ hx hp).mpr
    have hsq : (y-L*x)^2 ≤ 9 := by nlinarith only [mul_nonneg (by linarith : 0 ≤ 3+(y-L*x)) (by linarith : 0 ≤ 3-(y-L*x))]
    nlinarith [mul_le_mul_of_nonneg_right hsq hp.le]
  rw [hdlt]
  change -(16/a) ≤ _ ∧ _ ≤ 1+41/a
  constructor
  · linarith
  · have hs : 41/a = 32/a+9/a := by ring
    linarith

theorem Chain.grows_with_index {u : ℕ → ℕ} (h : Chain u) (n : ℕ) : n < u n := by
  induction n with
  | zero => exact h.first_pos
  | succ n ih => have hd := h.double_lt n; omega

/-- The tail errors tend to zero on both sides of the permitted interval. -/
theorem Chain.curvature_eventually {u : ℕ → ℕ} (h : Chain u) {L : ℝ} (hL3 : L ≤ 3)
    (hband : ∀ n, ((u (n+1):ℝ)+1)/((u n:ℝ)+1) ≤ L ∧ L ≤ ((u (n+1):ℝ)+2)/(u n:ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, -ε ≤ delta L (fun i => center (u i)) n ∧
      delta L (fun i => center (u i)) n ≤ 1 + ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (41/ε)
  filter_upwards [Filter.eventually_ge_atTop (max 3 N)] with n hn
  have hu := h.grows_with_index n
  have hx : (N:ℝ) ≤ u n := by exact_mod_cast (show N ≤ u n by omega)
  have hp : (0:ℝ) < u n := by exact_mod_cast (h.positive_large n).1
  have hh : 41/(u n:ℝ) ≤ ε := (div_le_iff₀ hp).mpr (by
    have := (div_lt_iff₀ hε).mp (hN.trans_le hx); linarith)
  have hd := h.curvature_bounds n L hL3 (hband n) (by omega)
  have he : 16/(u n:ℝ) ≤ 41/(u n:ℝ) := by gcongr; norm_num
  constructor <;> linarith [hd.1,hd.2]

theorem Chain.curvature_late {u : ℕ → ℕ} (h : Chain u) {L : ℝ} (hL3 : L ≤ 3)
    (hband : ∀ n, ((u (n+1):ℝ)+1)/((u n:ℝ)+1) ≤ L ∧ L ≤ ((u (n+1):ℝ)+2)/(u n:ℝ))
    {n : ℕ} (hs : 164 ≤ u n) :
    -(1/4) ≤ delta L (fun i => center (u i)) n ∧ delta L (fun i => center (u i)) n ≤ 5/4 := by
  have hd := h.curvature_bounds n L hL3 (hband n) (by omega)
  have hp : (0:ℝ) < u n := by exact_mod_cast (h.positive_large n).1
  have hs' : (164:ℝ) ≤ u n := by exact_mod_cast hs
  have he : 41/(u n:ℝ) ≤ 1/4 := (div_le_iff₀ hp).mpr (by linarith)
  have he' : 16/(u n:ℝ) ≤ 41/(u n:ℝ) := by gcongr; norm_num
  constructor <;> linarith [hd.1,hd.2]

theorem delta_window {x y z L lo hi : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hlo : 0 ≤ lo)
    (h1 : lo ≤ L) (h2 : L ≤ hi) (hl : -(1/4) ≤ z-2*hi*y+lo^2*x)
    (hh : z-2*lo*y+hi^2*x ≤ 5/4) :
    -(1/4) ≤ z-2*L*y+L^2*x ∧ z-2*L*y+L^2*x ≤ 5/4 := by
  have hp : 0 ≤ L := hlo.trans h1
  have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlo h1 2) hx
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp h2 2) hx
  have c := mul_le_mul_of_nonneg_right h1 hy
  have d := mul_le_mul_of_nonneg_right h2 hy
  constructor <;> linarith

end HarmonicBlocks
#print axioms HarmonicBlocks.Chain.curvature_bounds
