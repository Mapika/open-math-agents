import CenteredBlocks

/-! STATUS: PARTIAL. Integer certificates for strict consecutive harmonic block comparisons. -/
namespace HarmonicBlocks
open Real Finset

private theorem log_separates {p q s : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (hc : p < (p-q)*s) : 1/s < log (p/q) := by
  have hi : 1/s < 1-q/p := by
    apply (div_lt_iff₀ hs).mpr
    have he : (1-q/p)*s = ((p-q)*s)/p := by field_simp
    rw [he]
    apply (lt_div_iff₀ hp).mpr
    linarith
  have hh := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at hh
  rw [Real.log_div hp.ne' hq.ne']
  linarith

def prodOuter (u w : ℕ) := (2*w+1)*(2*u+1)
def prodMiddle (v : ℕ) := (2*v+1)^2

/-- A true test implies strict increase; the opposite test implies strict decrease. -/
theorem compare_blocks (u v w : ℕ) (hu : 0 < u) (huv : u ≤ v) (hvw : v ≤ w) :
    let p := prodOuter u w
    let q := prodMiddle v
    ((q*u^2+p < p*u^2) → mass u v < mass v w) ∧
      ((p*u^2+q < q*u^2) → mass v w < mass u v) := by
  dsimp only
  let p : ℝ := prodOuter u w
  let q : ℝ := prodMiddle v
  let s : ℝ := (u:ℝ)^2
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have hv' : (0:ℝ) < v := by exact_mod_cast hu.trans_le huv
  have hp : 0 < p := by dsimp [p,prodOuter]; positivity
  have hq : 0 < q := by dsimp [q,prodMiddle]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hlog : log (p/q) =
      (log (2*(w:ℝ)+1)-log (2*(v:ℝ)+1)) -
      (log (2*(v:ℝ)+1)-log (2*(u:ℝ)+1)) := by
    dsimp [p,q,prodOuter,prodMiddle]
    push_cast
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    ring
  have ha := centered_block u v hu huv
  have hb := centered_block v w (hu.trans_le huv) hvw
  dsimp only at ha hb
  have hrec : 1/(v:ℝ)^2 ≤ 1/(u:ℝ)^2 := by
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have hw0 : 0 ≤ 1/(w:ℝ)^2 := by positivity
  constructor
  · intro h
    have hc : q*s+p < p*s := by dsimp [p,q,s]; exact_mod_cast h
    have hh := log_separates hp hq hs (by linarith)
    rw [hlog] at hh
    dsimp [s] at hh
    linarith [ha.1,hb.2]
  · intro h
    have hc : p*s+q < q*s := by dsimp [p,q,s]; exact_mod_cast h
    have hh := log_separates hq hp hs (by linarith)
    rw [show q/p = (p/q)⁻¹ by simp, Real.log_inv, hlog] at hh
    dsimp [s] at hh
    linarith [hb.1,ha.2,show 0 ≤ 1/(v:ℝ)^2 by positivity]

end HarmonicBlocks
#print axioms HarmonicBlocks.compare_blocks
