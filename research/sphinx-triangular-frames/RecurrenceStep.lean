import OMAReductions.R_oeis_a366704_R1

/-!
# Exact finite-state representation of sphinx tilings on triangular frames

STATUS: PARTIAL. For every width at least 20, the registered number of
unordered tilings is a fixed nonnegative integer combination of products of
three entries of the same physical four-row strip transition matrix. The
source-to-strip counting bijection is unconditional. The last theorem reduces
Knecht's two all-width formulas to the 45 stated finite board counts.

Craig Knecht posed the original residue formulas in OEIS A366704 and developed
exact covering programs. Huber, Knecht, Trump and Ziff, Physical Review Research
6 (2024), 013227, studied sphinx polyads and enumeration.
https://oeis.org/A366704 and https://doi.org/10.1103/PhysRevResearch.6.013227
-/


namespace KnechtSphinx

abbrev State := Fin 343
def transitions : Array (List State) := #[
  [163, 173, 217, 225, 246, 252, 295, 306, 342],
  [],
  [],
  [],
  [],
  [338, 340],
  [175, 227, 254, 308, 337],
  [],
  [170, 222, 249, 303, 330],
  [],
  [],
  [175, 227, 254, 308],
  [],
  [],
  [],
  [],
  [172, 224, 251, 305],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [24, 44, 45, 90, 91, 109, 110, 181, 183, 184, 190, 191],
  [],
  [],
  [],
  [144],
  [],
  [135],
  [1, 2],
  [],
  [],
  [],
  [],
  [51],
  [],
  [],
  [],
  [120],
  [],
  [49],
  [],
  [51],
  [],
  [],
  [0],
  [46, 148, 155, 199, 206, 231, 238, 272, 279],
  [],
  [339, 341],
  [],
  [],
  [],
  [],
  [173, 225, 252, 306],
  [],
  [],
  [],
  [],
  [],
  [72, 95, 123, 188, 212, 219],
  [],
  [167, 179],
  [51, 74],
  [],
  [],
  [78],
  [24, 97, 107],
  [],
  [],
  [1],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [333],
  [],
  [],
  [],
  [138],
  [],
  [],
  [],
  [6],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [335],
  [],
  [],
  [],
  [140],
  [],
  [],
  [],
  [8],
  [],
  [],
  [],
  [],
  [],
  [],
  [268, 329],
  [],
  [],
  [163, 217, 246, 295],
  [],
  [154, 205, 237, 278],
  [],
  [],
  [],
  [258, 264, 319, 325],
  [12, 13],
  [],
  [],
  [],
  [],
  [56],
  [],
  [],
  [],
  [],
  [],
  [56],
  [],
  [11],
  [56],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [156, 207, 239, 280],
  [],
  [],
  [56],
  [],
  [],
  [],
  [],
  [14],
  [],
  [],
  [],
  [],
  [],
  [158, 209, 241, 282],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [286, 287],
  [],
  [],
  [],
  [],
  [300],
  [],
  [],
  [],
  [],
  [],
  [300],
  [],
  [285],
  [],
  [],
  [],
  [300],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [300],
  [],
  [],
  [],
  [],
  [288],
  [26, 27],
  [],
  [],
  [],
  [],
  [64],
  [],
  [],
  [],
  [124],
  [],
  [64],
  [],
  [25],
  [64, 80],
  [],
  [],
  [82],
  [48, 101, 113],
  [],
  [],
  [64],
  [],
  [],
  [],
  [],
  [28],
  [],
  [],
  [],
  [29],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [31],
  [117, 118],
  [],
  [],
  [],
  [],
  [128],
  [],
  [],
  [],
  [],
  [],
  [128],
  [],
  [116],
  [125],
  [],
  [65],
  [],
  [67],
  [],
  [],
  [32],
  [128],
  [],
  [],
  [],
  [],
  [86],
  [103, 115],
  [],
  [],
  [33],
  [],
  [],
  [128],
  [],
  [],
  [],
  [],
  [119],
  [],
  [],
  [],
  [],
  [],
  [],
  [37],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [128],
  [],
  [],
  [69],
  [],
  [41],
  [],
  [105, 119],
  [],
  [45],
  [],
  [],
  [48]]

def neighbors (s : State) : List State := transitions[s.val]?.getD []

def paths : ℕ → State → Multiset State
  | 0,s => {s}
  | n+1,s => (↑(neighbors s) : Multiset State).bind (paths n)

def advance (v : State → ℤ) (s : State) : ℤ := ((↑(neighbors s) : Multiset State).map v).sum

def walk (n : ℕ) (s t : State) : ℤ := (advance^[n]) (fun u => if u=t then 1 else 0) s


def Short (f : ℕ → ℤ) : Prop :=
  ∀ k, f k + 8 * f (k+2) + f (k+4) = 5 * f (k+1) + 5 * f (k+3)

end KnechtSphinx

namespace KnechtSphinx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bags : ∀ s : State, paths 6 s + 8 • paths 12 s + paths 18 s = 5 • paths 9 s + 5 • paths 15 s := by decide +kernel

private theorem eval_paths (n : ℕ) (v : State → ℤ) (s : State) : ((paths n s).map v).sum = (advance^[n]) v s := by
  induction n generalizing s with
  | zero => simp [paths]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp [paths, advance, Multiset.map_bind, Multiset.sum_bind, ih]

private theorem seed (v : State → ℤ) (s : State) :
    (advance^[6]) v s + 8 * (advance^[12]) v s + (advance^[18]) v s = 5 * (advance^[9]) v s + 5 * (advance^[15]) v s := by
  have h := congrArg (fun m : Multiset State => (m.map v).sum) (bags s)
  change _ = _ at h
  simp only [Multiset.map_add, Multiset.map_nsmul, Multiset.sum_add, Multiset.sum_nsmul, eval_paths, nsmul_eq_mul, Nat.cast_ofNat] at h
  exact h

theorem walk_short (s t : State) (b : ℕ) (hb : 6 ≤ b) : Short (fun j => walk (b + 3*j) s t) := by
  intro k
  let v : State → ℤ := fun u => if u = t then 1 else 0
  have h := seed ((advance^[b+3*k-6]) v) s
  simp only [← Function.iterate_add_apply] at h
  rw [show 6+(b+3*k-6) = b+3*k by omega,
      show 9+(b+3*k-6) = b+3*(k+1) by omega,
      show 12+(b+3*k-6) = b+3*(k+2) by omega,
      show 15+(b+3*k-6) = b+3*(k+3) by omega,
      show 18+(b+3*k-6) = b+3*(k+4) by omega] at h
  exact h

end KnechtSphinx

namespace KnechtSphinx
open OMA.S_oeis_a366704
def masks : Array ℕ := #[
  0, 1, 4, 5, 6, 7, 12, 14, 15, 16, 17, 24, 25,
  28, 29, 30, 31, 48, 49, 56, 57, 60, 61, 62, 63, 192,
  193, 196, 197, 204, 206, 207, 224, 225, 228, 229, 230, 231, 236,
  238, 239, 240, 241, 248, 249, 252, 253, 254, 255, 259, 262, 263,
  275, 279, 283, 286, 287, 307, 311, 315, 318, 319, 451, 454, 455,
  483, 486, 487, 499, 503, 507, 510, 511, 1036, 1037, 1048, 1049, 1052,
  1053, 1228, 1229, 1244, 1245, 1260, 1261, 1276, 1277, 1307, 1311, 1592, 1593,
  1596, 1597, 1851, 1854, 1855, 3086, 3087, 3102, 3103, 3278, 3279, 3310, 3311,
  3326, 3327, 3596, 3597, 3608, 3609, 3612, 3613, 3788, 3789, 3820, 3821, 3832,
  3833, 3836, 3837, 3855, 3867, 3870, 3871, 4047, 4079, 4091, 4094, 4095, 4144,
  4145, 4148, 4156, 4158, 4159, 4208, 4209, 4212, 4220, 4222, 4223, 4403, 4407,
  4467, 4471, 6368, 6369, 6372, 6373, 6374, 6375, 6380, 6382, 6383, 6384, 6385,
  6396, 6398, 6399, 6627, 6630, 6631, 6643, 6647, 7230, 7231, 7294, 7295, 7404,
  7405, 7416, 7417, 7420, 7421, 7675, 7679, 7740, 7741, 7804, 7805, 7999, 8063,
  12344, 12345, 12348, 12349, 12603, 12606, 12607, 14384, 14385, 14388, 14389, 14396, 14398,
  14399, 14432, 14433, 14436, 14437, 14438, 14439, 14444, 14446, 14447, 14448, 14449, 14460,
  14462, 14463, 14643, 14646, 14647, 14691, 14694, 14695, 14707, 14711, 15420, 15421, 15468,
  15469, 15480, 15481, 15484, 15485, 15739, 15743, 49376, 49377, 49380, 49381, 49382, 49383,
  49388, 49390, 49391, 49392, 49393, 49404, 49406, 49407, 49635, 49638, 49639, 49651, 49655,
  50412, 50413, 50424, 50425, 50428, 50429, 50683, 50687, 52462, 52463, 52478, 52479, 52972,
  52973, 52984, 52985, 52988, 52989, 53231, 53243, 53246, 53247, 57536, 57537, 57540, 57541,
  57542, 57543, 57548, 57550, 57551, 57552, 57553, 57564, 57566, 57567, 57584, 57585, 57592,
  57593, 57596, 57597, 57598, 57599, 57795, 57798, 57799, 57811, 57815, 57843, 57847, 57851,
  57854, 57855, 58572, 58573, 58584, 58585, 58588, 58589, 58843, 58847, 59128, 59129, 59132,
  59133, 59387, 59390, 59391, 60622, 60623, 60638, 60639, 61132, 61133, 61144, 61145, 61148,
  61149, 61391, 61403, 61406, 61407, 61680, 61681, 61684, 61692, 61694, 61695, 61939, 61943,
  64766, 64767, 65276, 65277, 65535]
def mask (s : State) : ℕ := masks[s.val]?.getD 0

/-- Encode planar triple-centroid coordinates by four rows, two parities per row. -/
def tileBits (p : Finset Point) : ℕ :=
  ∑ c ∈ p, 2^(8*(c.1.toNat/3)+2*(c.2.toNat/3)+(c.1.toNat%3-1))

/-- Physical placements in rows 0..3 that first meet column 0, generated from the actual sphinx. -/
def physicalTiles : Finset ℕ :=
  let anchors := (Finset.range 9).product (Finset.range 12)
  anchors.biUnion (fun p => ((copiesAt ((p.1 : ℤ), (p.2 : ℤ))).filter (fun t =>
    (∀ c ∈ t, 0 ≤ c.1 ∧ c.1 < 9 ∧ 0 ≤ c.2 ∧ c.2 < 12) ∧ ∃ c ∈ t, c.1 < 3)).image tileBits)

def compactTiles : List ℕ := [287, 1055, 1148, 4220, 15880, 15904, 63520, 63616, 66311, 67100, 67331, 67352, 265244, 268400, 269324, 269408, 407584, 790024, 920584, 923680, 1060976, 1077296, 1630336, 3160096, 3682336, 3694720, 12640384, 14729344]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem physical_tiles_checked : physicalTiles = compactTiles.toFinset := by decide +kernel

/-- Fill the first available bit of the leftmost strip column. -/
def fill (tiles : Finset ℕ) : ℕ → ℕ → Multiset ℕ
  | 0,s => if s%256=255 then {s/256} else 0
  | n+1,s =>
    if s%256=255 then {s/256} else
    let i := ((List.range 8).find? (fun i => !s.testBit i)).getD 8
    (tiles.val.filter (fun t => t.testBit i ∧ (s &&& t) = 0)).bind
      (fun t => fill tiles n (s ||| t))

def physicalAdvance (v : ℕ → ℤ) (s : ℕ) : ℤ :=
  ((fill physicalTiles 8 s).map v).sum

def physicalWalk (n s t : ℕ) : ℤ :=
  (physicalAdvance^[n]) (fun u => if u = t then 1 else 0) s

set_option maxRecDepth 12000 in
private theorem transition_checked : ∀ s : State,
    fill compactTiles.toFinset 8 (mask s) = ((↑(neighbors s):Multiset State).map mask) := by decide +kernel

private def locate : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,lo,_,_ => lo
  | n+1,lo,hi,x =>
    let mid := (lo+hi)/2
    if masks[mid]?.getD 0 < x then locate n (mid+1) hi x else locate n lo mid x

private theorem mask_inverse : ∀ s : State, locate 9 0 343 (mask s) = s.val := by decide +kernel

private theorem masks_injective : Function.Injective mask := by
  intro s t h
  exact Fin.ext ((mask_inverse s).symm.trans ((congrArg (locate 9 0 343) h).trans (mask_inverse t)))

private theorem intertwines (v : ℕ → ℤ) (s : State) :
    physicalAdvance v (mask s) = advance (v ∘ mask) s := by
  simp only [physicalAdvance, physical_tiles_checked, transition_checked, Multiset.map_map, advance]

theorem physical_agrees (n : ℕ) (s t : State) : physicalWalk n (mask s) (mask t) = walk n s t := by
  let v : ℕ → ℤ := fun u => if u=mask t then 1 else 0
  have iter (k : ℕ) : ((physicalAdvance^[k]) v) ∘ mask = (advance^[k]) (v ∘ mask) := by
    induction k with
    | zero => simp only [Function.iterate_zero, id_eq]
    | succ k ih =>
      ext s
      simp only [Function.iterate_succ_apply', Function.comp_apply]
      rw [intertwines, ih]
  have v_eq : v ∘ mask = (fun u => if u=t then (1:ℤ) else 0) := by
    ext u
    simp [v, masks_injective.eq_iff]
  exact congrFun ((iter n).trans (congrArg (advance^[n]) v_eq)) s

end KnechtSphinx

namespace KnechtSphinx
open scoped BigOperators
def coeff : Fin 17 → ℤ := ![1, -45, 792, -7425, 42053, -154080, 380394, -648450, 773520, -648450, 380394, -154080, 42053, -7425, 792, -45, 1]
def Long (f : ℕ → ℤ) : Prop := ∀ k, ∑ i : Fin 17, coeff i * f (k + i.val) = 0
private theorem windows {f : ℕ → ℤ} (h : Short f) (k : ℕ) :
  f (k + 4) = (-1) * f k + (5) * f (k + 1) + (-8) * f (k + 2) + (5) * f (k + 3) ∧
  f (k + 5) = (-5) * f k + (24) * f (k + 1) + (-35) * f (k + 2) + (17) * f (k + 3) ∧
  f (k + 6) = (-17) * f k + (80) * f (k + 1) + (-112) * f (k + 2) + (50) * f (k + 3) ∧
  f (k + 7) = (-50) * f k + (233) * f (k + 1) + (-320) * f (k + 2) + (138) * f (k + 3) ∧
  f (k + 8) = (-138) * f k + (640) * f (k + 1) + (-871) * f (k + 2) + (370) * f (k + 3) ∧
  f (k + 9) = (-370) * f k + (1712) * f (k + 1) + (-2320) * f (k + 2) + (979) * f (k + 3) ∧
  f (k + 10) = (-979) * f k + (4525) * f (k + 1) + (-6120) * f (k + 2) + (2575) * f (k + 3) ∧
  f (k + 11) = (-2575) * f k + (11896) * f (k + 1) + (-16075) * f (k + 2) + (6755) * f (k + 3) ∧
  f (k + 12) = (-6755) * f k + (31200) * f (k + 1) + (-42144) * f (k + 2) + (17700) * f (k + 3) ∧
  f (k + 13) = (-17700) * f k + (81745) * f (k + 1) + (-110400) * f (k + 2) + (46356) * f (k + 3) ∧
  f (k + 14) = (-46356) * f k + (214080) * f (k + 1) + (-289103) * f (k + 2) + (121380) * f (k + 3) ∧
  f (k + 15) = (-121380) * f k + (560544) * f (k + 1) + (-756960) * f (k + 2) + (317797) * f (k + 3) ∧
  f (k + 16) = (-317797) * f k + (1467605) * f (k + 1) + (-1981832) * f (k + 2) + (832025) * f (k + 3) := by
  have e4 : f (k + 4) = (-1) * f k + (5) * f (k + 1) + (-8) * f (k + 2) + (5) * f (k + 3) := by
    have r := h k
    omega
  have e5 : f (k + 5) = (-5) * f k + (24) * f (k + 1) + (-35) * f (k + 2) + (17) * f (k + 3) := by
    have r := h (k + 1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    omega
  have e6 : f (k + 6) = (-17) * f k + (80) * f (k + 1) + (-112) * f (k + 2) + (50) * f (k + 3) := by
    have r := h (k + 2)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    omega
  have e7 : f (k + 7) = (-50) * f k + (233) * f (k + 1) + (-320) * f (k + 2) + (138) * f (k + 3) := by
    have r := h (k + 3)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    omega
  have e8 : f (k + 8) = (-138) * f k + (640) * f (k + 1) + (-871) * f (k + 2) + (370) * f (k + 3) := by
    have r := h (k + 4)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    omega
  have e9 : f (k + 9) = (-370) * f k + (1712) * f (k + 1) + (-2320) * f (k + 2) + (979) * f (k + 3) := by
    have r := h (k + 5)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    omega
  have e10 : f (k + 10) = (-979) * f k + (4525) * f (k + 1) + (-6120) * f (k + 2) + (2575) * f (k + 3) := by
    have r := h (k + 6)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    omega
  have e11 : f (k + 11) = (-2575) * f k + (11896) * f (k + 1) + (-16075) * f (k + 2) + (6755) * f (k + 3) := by
    have r := h (k + 7)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    omega
  have e12 : f (k + 12) = (-6755) * f k + (31200) * f (k + 1) + (-42144) * f (k + 2) + (17700) * f (k + 3) := by
    have r := h (k + 8)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    omega
  have e13 : f (k + 13) = (-17700) * f k + (81745) * f (k + 1) + (-110400) * f (k + 2) + (46356) * f (k + 3) := by
    have r := h (k + 9)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    omega
  have e14 : f (k + 14) = (-46356) * f k + (214080) * f (k + 1) + (-289103) * f (k + 2) + (121380) * f (k + 3) := by
    have r := h (k + 10)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    omega
  have e15 : f (k + 15) = (-121380) * f k + (560544) * f (k + 1) + (-756960) * f (k + 2) + (317797) * f (k + 3) := by
    have r := h (k + 11)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    omega
  have e16 : f (k + 16) = (-317797) * f k + (1467605) * f (k + 1) + (-1981832) * f (k + 2) + (832025) * f (k + 3) := by
    have r := h (k + 12)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    omega
  exact ⟨e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩
set_option maxHeartbeats 3000000 in
private theorem triple {f g h : ℕ → ℤ} (hf : Short f) (hg : Short g) (hh : Short h) :
    Long (fun j => f j * g j * h j) := by
  intro k
  obtain ⟨f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16⟩ := windows hf k
  obtain ⟨g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16⟩ := windows hg k
  obtain ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := windows hh k
  simp only [Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, coeff, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one]
  rw [f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  ring
theorem long_products {ι : Type} [Fintype ι] (w : ι → ℤ) (f g h : ι → ℕ → ℤ)
    (hf : ∀ t, Short (f t)) (hg : ∀ t, Short (g t)) (hh : ∀ t, Short (h t)) :
    Long (fun k => ∑ t, w t * (f t k * g t k * h t k)) := by
  intro k
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t ht
  have e := triple (hf t) (hg t) (hh t) k
  calc
    _ = w t * ∑ i : Fin 17, coeff i * (f t (k+i.val) * g t (k+i.val) * h t (k+i.val)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = 0 := by rw [e, mul_zero]

theorem unique {f g : ℕ → ℤ} (hf : Long f) (hg : Long g) (h : ∀ j < 16, f j = g j) : ∀ j, f j = g j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases small : j < 16
    · exact h j small
    obtain ⟨k,rfl⟩ : ∃ k, j=k+16 := ⟨j-16,by omega⟩
    have e := hf k
    have d := hg k
    rw [Fin.sum_univ_castSucc] at e d
    have c : coeff (Fin.last 16)=1 := by decide
    have eq : (∑ i : Fin 16, coeff i.castSucc * f (k + i.val)) =
        ∑ i : Fin 16, coeff i.castSucc * g (k + i.val) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih (k+i.val) (by omega)]
    simp only [c, Fin.val_last, Fin.val_castSucc, one_mul] at e d
    omega

theorem long_affine (a b : ℤ) : Long (fun j => a * (j : ℤ) + b) := by
  intro k
  simp [coeff, Fin.sum_univ_succ, Nat.cast_add]
  ring

end KnechtSphinx


namespace KnechtSphinx
open OMA.S_oeis_a366704

/-- One choice of three incoming/outgoing pairs in the four-row strips. -/
structure Term where
  multiplicity : ℕ
  left₁ : State
  right₁ : State
  left₂ : State
  right₂ : State
  left₃ : State
  right₃ : State

def value (e : Term) (j : ℕ) : ℤ :=
  (e.multiplicity : ℤ) * (physicalWalk j (mask e.left₁) (mask e.right₁) *
    physicalWalk j (mask e.left₂) (mask e.right₂) * physicalWalk j (mask e.left₃) (mask e.right₃))

def contraction : Prop := ∃ d : ℕ, ∃ e : Fin d → Term, ∀ n : ℕ, 20 ≤ n →
  (a n : ℤ) = ∑ t, value (e t) (n-14)

private theorem residue (geometry : contraction) (n : ℕ) (hn : 20 ≤ n) :
    Long (fun j => (a (n+3*j) : ℤ)) := by
  obtain ⟨d, e, eq⟩ := geometry
  have h := long_products (fun t => ((e t).multiplicity : ℤ))
    (fun t k => walk ((n-14)+3*k) (e t).left₁ (e t).right₁)
    (fun t k => walk ((n-14)+3*k) (e t).left₂ (e t).right₂)
    (fun t k => walk ((n-14)+3*k) (e t).left₃ (e t).right₃)
    (fun t => walk_short _ _ _ (by omega))
    (fun t => walk_short _ _ _ (by omega))
    (fun t => walk_short _ _ _ (by omega))
  convert h using 1
  funext j
  rw [eq _ (by omega)]
  rw [show n+3*j-14 = n-14+3*j by omega]
  simp only [value, physical_agrees]

theorem source_of_frames (geometry : contraction)
    (one : ∀ k : ℕ, k ≤ 22 → a (3*k+1) = 180*k+216)
    (two : ∀ k : ℕ, k ≤ 21 → a (3*k+2) = 144) :
    (∀ k : ℕ, a (3*k+2) = 144) ∧ (∀ k : ℕ, a (3*k+1) = 180*k+216) := by
  constructor
  · intro k
    by_cases hk : k < 6
    · exact two k (by omega)
    obtain ⟨j,rfl⟩ : ∃ j, k = j + 6 := ⟨k-6,by omega⟩
    have aff : Long (fun _ => (144 : ℤ)) := by simpa using long_affine 0 144
    have eq := unique (residue geometry 20 (by decide)) aff (by
      intro j hj
      exact_mod_cast (show a (20+3*j) = 144 by
        rw [show 20+3*j = 3*(j+6)+2 by omega]
        exact two _ (by omega))) j
    change (a (20+3*j) : ℤ) = 144 at eq
    rw [show 3*(j+6)+2 = 20+3*j by omega]
    exact_mod_cast eq
  · intro k
    by_cases hk : k < 7
    · exact one k (by omega)
    obtain ⟨j,rfl⟩ : ∃ j, k = j+7 := ⟨k-7,by omega⟩
    have eq := unique (residue geometry 22 (by decide)) (long_affine 180 1476) (by
      intro j hj
      rw [show 22+3*j = 3*(j+7)+1 by omega, one _ (by omega)]
      push_cast
      ring) j
    change (a (22+3*j) : ℤ) = 180*(j:ℤ)+1476 at eq
    rw [show 3*(j+7)+1 = 22+3*j by omega]
    zify
    linarith

end KnechtSphinx


namespace KnechtCover
open Finset
variable {α : Type*} [DecidableEq α]

def family (A : Finset (Finset α)) (B : Finset α) : Finset (Finset (Finset α)) :=
  A.powerset.filter fun s =>
    s.biUnion id = B ∧ ∀ t ∈ s, ∀ u ∈ s, t ≠ u → Disjoint t u

theorem mem_family {A : Finset (Finset α)} {B : Finset α} {s : Finset (Finset α)} :
    s ∈ family A B ↔ s ⊆ A ∧ s.biUnion id = B ∧ ∀ t ∈ s, ∀ u ∈ s, t ≠ u → Disjoint t u := by
  simp [family]

theorem tile_subset {A : Finset (Finset α)} {B : Finset α} {s : Finset (Finset α)} {t : Finset α}
    (hs : s ∈ family A B) (ht : t ∈ s) : t ⊆ B := by
  rw [← (mem_family.mp hs).2.1]
  exact subset_biUnion_of_mem id ht

theorem piece_unique {A : Finset (Finset α)} {B : Finset α} {s : Finset (Finset α)} {p : α}
    (hs : s ∈ family A B) (hp : p ∈ B) : ∃! t, t ∈ s ∧ p ∈ t := by
  obtain ⟨_,hB,dis⟩ := mem_family.mp hs
  rw [← hB, mem_biUnion] at hp
  obtain ⟨t,ht,hp⟩ := hp
  refine ⟨t,⟨ht,hp⟩,?_⟩
  rintro u ⟨hu,hpu⟩
  by_contra hu'
  exact Finset.disjoint_left.mp (dis u hu t ht hu') hpu hp

theorem erase_tile {A : Finset (Finset α)} {B : Finset α} {s : Finset (Finset α)} {t : Finset α}
    (hs : s ∈ family A B) (ht : t ∈ s) : s.erase t ∈ family A (B \ t) := by
  obtain ⟨hA,hB,dis⟩ := mem_family.mp hs
  apply mem_family.mpr
  refine ⟨(erase_subset ..).trans hA,?_,fun u hu v hv => dis u (mem_of_mem_erase hu) v (mem_of_mem_erase hv)⟩
  ext p
  simp only [mem_biUnion, id_eq, mem_erase, mem_sdiff]
  constructor
  · rintro ⟨u,⟨une,us⟩,pu⟩
    refine ⟨?_,fun pt => Finset.disjoint_left.mp (dis u us t ht une) pu pt⟩
    rw [← hB, mem_biUnion]
    exact ⟨u,us,pu⟩
  · rintro ⟨pb,pt⟩
    rw [← hB, mem_biUnion] at pb
    obtain ⟨u,us,pu⟩ := pb
    exact ⟨u,⟨fun h => pt (h ▸ pu),us⟩,pu⟩

theorem insert_tile {A : Finset (Finset α)} {B t : Finset α} {s : Finset (Finset α)}
    (hs : s ∈ family A (B \ t)) (ht : t ∈ A) (sub : t ⊆ B) :
    insert t s ∈ family A B := by
  obtain ⟨hA,hB,dis⟩ := mem_family.mp hs
  have dj {u} (hu : u ∈ s) : Disjoint u t := by
    apply Finset.disjoint_left.mpr
    intro p pu
    exact (Finset.mem_sdiff.mp (tile_subset hs hu pu)).2
  apply mem_family.mpr
  refine ⟨insert_subset ht hA,?_,?_⟩
  · rw [biUnion_insert, hB]
    exact union_sdiff_of_subset sub
  · intro u hu v hv neq
    rcases mem_insert.mp hu with rfl|hu
    · rcases mem_insert.mp hv with eq|hv
      · exact (neq eq.symm).elim
      · exact (dj hv).symm
    · rcases mem_insert.mp hv with rfl|hv
      · exact dj ((mem_insert.mp hu).resolve_left neq)
      · exact dis u hu v hv neq

theorem count_first (A : Finset (Finset α)) (B : Finset α) (p : α) (hp : p ∈ B) :
    (family A B).card = ∑ t ∈ A.filter (fun t => p ∈ t ∧ t ⊆ B), (family A (B \ t)).card := by
  classical
  let choices := A.filter (fun t => p ∈ t ∧ t ⊆ B)
  let pairs := choices.sigma (fun t => family A (B \ t))
  suffices h : pairs.card = (family A B).card by
    simpa [pairs, choices] using h.symm
  apply Finset.card_bij (fun z _ => insert z.1 z.2)
  · rintro ⟨t,s⟩ hz
    obtain ⟨ht,hs⟩ := mem_sigma.mp hz
    obtain ⟨ht,_,hsub⟩ := mem_filter.mp ht
    exact insert_tile hs ht hsub
  · rintro ⟨t,s⟩ hz ⟨u,r⟩ hy eq
    obtain ⟨ht,hs⟩ := mem_sigma.mp hz
    obtain ⟨hu,hr⟩ := mem_sigma.mp hy
    obtain ⟨ht,pt,st⟩ := mem_filter.mp ht
    obtain ⟨hu,pu,su⟩ := mem_filter.mp hu
    change insert t s = insert u r at eq
    have hcover := insert_tile hs ht st
    have uu : u ∈ insert t s := eq.symm ▸ mem_insert_self ..
    have tu : t = u := (piece_unique hcover hp).unique ⟨mem_insert_self ..,pt⟩ ⟨uu,pu⟩
    subst u
    have absent {v : Finset (Finset α)} (hv : v ∈ family A (B \ t)) : t ∉ v :=
      fun tin => (mem_sdiff.mp (tile_subset hv tin pt)).2 pt
    have se := congrArg (fun z : Finset (Finset α) => z.erase t) eq
    simp only [erase_insert (absent hs), erase_insert (absent hr)] at se
    cases se
    rfl
  · intro s hs
    obtain ⟨t,⟨ht,pt⟩,_⟩ := piece_unique hs hp
    refine ⟨⟨t,s.erase t⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨(mem_family.mp hs).1 ht,pt,tile_subset hs ht⟩,erase_tile hs ht⟩,?_⟩
    exact insert_erase ht

open OMA.S_oeis_a366704

def placements (n : ℕ) := ((frame n).biUnion copiesAt).filter (· ⊆ frame n)
theorem source_count (n : ℕ) : a n = (family (placements n) (frame n)).card := rfl

end KnechtCover


namespace KnechtCover
open Finset
variable {α : Type*} [DecidableEq α]

def partials (A : Finset (Finset α)) (B : Finset α) : Finset (Finset (Finset α)) :=
  A.powerset.filter fun s => s.biUnion id ⊆ B ∧
    ∀ t ∈ s, ∀ u ∈ s, t ≠ u → Disjoint t u

theorem mem_partials {A : Finset (Finset α)} {B : Finset α} {s : Finset (Finset α)} :
    s ∈ partials A B ↔ s ⊆ A ∧ s.biUnion id ⊆ B ∧
      ∀ t ∈ s, ∀ u ∈ s, t ≠ u → Disjoint t u := by simp [partials]

private theorem area_mono {u v : Finset (Finset α)} (h : u ⊆ v) : u.biUnion id ⊆ v.biUnion id := by
  intro x hx
  obtain ⟨t,ht,xt⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨t,h ht,xt⟩

theorem glue_partial {A D : Finset (Finset α)} {B : Finset α} {u v : Finset (Finset α)}
    (hu : u ∈ partials A B) (hv : v ∈ family D (B \ u.biUnion id)) :
    u ∪ v ∈ family (A∪D) B := by
  obtain ⟨au,ub,du⟩ := mem_partials.mp hu
  obtain ⟨dv,vb,dd⟩ := mem_family.mp hv
  have mixed {a b} (ha : a ∈ u) (hb : b ∈ v) : Disjoint a b := by
    apply Finset.disjoint_left.mpr
    intro x xa xb
    have h := tile_subset hv hb xb
    exact (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨a,ha,xa⟩)
  apply mem_family.mpr
  refine ⟨union_subset_union au dv,?_,?_⟩
  · rw [union_biUnion, vb]
    exact union_sdiff_of_subset ub
  · intro a ha b hb ne
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact du a ha b hb ne
    · exact mixed ha hb
    · exact (mixed hb ha).symm
    · exact dd a ha b hb ne

theorem split_partial {A D : Finset (Finset α)} {B : Finset α} {s : Finset (Finset α)}
    (sep : Disjoint A D) (hs : s ∈ family (A∪D) B) :
    (s∩A ∈ partials A B) ∧ (s∩D ∈ family D (B \ (s∩A).biUnion id)) := by
  obtain ⟨ss,area,dis⟩ := mem_family.mp hs
  constructor
  · apply mem_partials.mpr
    exact ⟨inter_subset_right,area ▸ area_mono inter_subset_left,
      fun a ha b hb => dis a (mem_inter.mp ha).1 b (mem_inter.mp hb).1⟩
  · apply mem_family.mpr
    refine ⟨inter_subset_right,?_,fun a ha b hb => dis a (mem_inter.mp ha).1 b (mem_inter.mp hb).1⟩
    ext x
    simp only [mem_biUnion, mem_inter, mem_sdiff, id_eq]
    constructor
    · rintro ⟨t,⟨ts,td⟩,xt⟩
      refine ⟨tile_subset hs ts xt,?_⟩
      rintro ⟨q,⟨qs,qa⟩,xq⟩
      have hne : q ≠ t := fun h => Finset.disjoint_left.mp sep qa (h ▸ td)
      exact Finset.disjoint_left.mp (dis q qs t ts hne) xq xt
    · rintro ⟨xb,notA⟩
      rw [←area,mem_biUnion] at xb
      obtain ⟨t,ts,xt⟩ := xb
      refine ⟨t,⟨ts,?_⟩,xt⟩
      rcases mem_union.mp (ss ts) with ta|td
      · exact (notA ⟨t,⟨ts,ta⟩,xt⟩).elim
      · exact td

theorem cut_count (A D : Finset (Finset α)) (B : Finset α) (sep : Disjoint A D) :
    (family (A∪D) B).card =
      ∑ u ∈ partials A B, (family D (B \ u.biUnion id)).card := by
  classical
  let pairs := (partials A B).sigma fun u => family D (B \ u.biUnion id)
  suffices pairs.card = (family (A∪D) B).card by simpa [pairs] using this.symm
  have recover {u v : Finset (Finset α)} (hu : u ⊆ A) (hv : v ⊆ D) :
      (u∪v)∩A = u ∧ (u∪v)∩D = v := by
    constructor <;> ext x <;> simp only [mem_inter,mem_union]
    · exact ⟨fun h => h.1.resolve_right (fun hx => Finset.disjoint_left.mp sep h.2 (hv hx)),
        fun h => ⟨Or.inl h,hu h⟩⟩
    · exact ⟨fun h => h.1.resolve_left (fun hx => Finset.disjoint_left.mp sep (hu hx) h.2),
        fun h => ⟨Or.inr h,hv h⟩⟩
  apply Finset.card_bij (fun z _ => z.1∪z.2)
  · rintro ⟨u,v⟩ hz
    obtain ⟨hu,hv⟩ := mem_sigma.mp hz
    exact glue_partial hu hv
  · rintro ⟨u,v⟩ hz ⟨u',v'⟩ hy eq
    obtain ⟨hu,hv⟩ := mem_sigma.mp hz
    obtain ⟨hu',hv'⟩ := mem_sigma.mp hy
    obtain ⟨ru,rv⟩ := recover (mem_partials.mp hu).1 (mem_family.mp hv).1
    obtain ⟨ru',rv'⟩ := recover (mem_partials.mp hu').1 (mem_family.mp hv').1
    change u∪v=u'∪v' at eq
    rw [eq,ru'] at ru
    rw [eq,rv'] at rv
    change u'=u at ru
    change v'=v at rv
    subst u'; subst v'; rfl
  · intro s hs
    obtain ⟨ha,hd⟩ := split_partial sep hs
    refine ⟨⟨s∩A,s∩D⟩,mem_sigma.mpr ⟨ha,hd⟩,?_⟩
    change (s∩A)∪(s∩D)=s
    rw [←inter_union_distrib_left, inter_eq_left.mpr (mem_family.mp hs).1]

end KnechtCover


namespace KnechtCover
open Finset
variable {α : Type*} [DecidableEq α]

theorem independent_count (A D : Finset (Finset α)) (X Y : Finset α)
    (tileSep : Disjoint A D) (cellSep : Disjoint X Y)
    (inX : ∀ t ∈ A, t ⊆ X) (inY : ∀ t ∈ D, t ⊆ Y) :
    (family (A ∪ D) (X ∪ Y)).card = (family A X).card * (family D Y).card := by
  classical
  rw [←card_product, eq_comm]
  apply Finset.card_bij (fun z _ => z.1 ∪ z.2)
  · rintro ⟨u,v⟩ huv
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    obtain ⟨au,ux,du⟩ := mem_family.mp hu
    have hu' : u ∈ partials A (X∪Y) := mem_partials.mpr
      ⟨au,ux ▸ subset_union_left,du⟩
    apply glue_partial hu'
    rw [ux, union_sdiff_left, sdiff_eq_self_of_disjoint cellSep.symm]
    exact hv
  · rintro ⟨u,v⟩ hab ⟨u',v'⟩ hcd he
    obtain ⟨h₁,h₂⟩ := mem_product.mp hab
    obtain ⟨h₃,h₄⟩ := mem_product.mp hcd
    have recover {u v : Finset (Finset α)} (hu : u ∈ family A X) (hv : v ∈ family D Y) :
        (u∪v)∩A = u ∧ (u∪v)∩D = v := by
      have us := (mem_family.mp hu).1
      have vs := (mem_family.mp hv).1
      constructor <;> ext x <;> simp only [mem_inter,mem_union]
      · exact ⟨fun h => h.1.resolve_right (fun h' => Finset.disjoint_left.mp tileSep h.2 (vs h')),
          fun h => ⟨Or.inl h,us h⟩⟩
      · exact ⟨fun h => h.1.resolve_left (fun h' => Finset.disjoint_left.mp tileSep (us h') h.2),
          fun h => ⟨Or.inr h,vs h⟩⟩
    apply Prod.ext
    · exact (recover h₁ h₂).1.symm.trans ((congrArg (· ∩ A) he).trans (recover h₃ h₄).1)
    · exact (recover h₁ h₂).2.symm.trans ((congrArg (· ∩ D) he).trans (recover h₃ h₄).2)
  · intro s hs
    have part (C E : Finset (Finset α)) (P Q : Finset α)
        (all : s ∈ family (C∪E) (P∪Q)) (dj : Disjoint P Q)
        (ins : ∀ t ∈ C, t ⊆ P) (out : ∀ t ∈ E, t ⊆ Q) :
        s ∩ C ∈ family C P := by
      obtain ⟨sub,un,dis⟩ := mem_family.mp all
      apply mem_family.mpr
      refine ⟨inter_subset_right,?_,fun a ha b hb => dis a (mem_inter.mp ha).1 b (mem_inter.mp hb).1⟩
      ext x
      constructor
      · intro h
        obtain ⟨t,ht,xt⟩ := mem_biUnion.mp h
        exact ins _ (mem_inter.mp ht).2 xt
      · intro h
        obtain ⟨t,ht,xt⟩ := mem_biUnion.mp (un ▸ mem_union_left Q h)
        rcases mem_union.mp (sub ht) with tc|te
        · exact mem_biUnion.mpr ⟨t,mem_inter.mpr ⟨ht,tc⟩,xt⟩
        · exact (Finset.disjoint_left.mp dj h (out _ te xt)).elim
    refine ⟨(s∩A,s∩D), mem_product.mpr ⟨part A D X Y hs cellSep inX inY,
        part D A Y X (by simpa [union_comm] using hs) cellSep.symm inY inX⟩,?_⟩
    change (s∩A)∪(s∩D)=s
    rw [←inter_union_distrib_left, inter_eq_left.mpr (mem_family.mp hs).1]

end KnechtCover


namespace KnechtCover
open Finset
variable {α : Type*} [DecidableEq α]

theorem pool_congr {A D : Finset (Finset α)} {R : Finset α}
    (same : ∀ t ⊆ R, t ∈ A ↔ t ∈ D) : family A R = family D R := by
  ext s
  constructor <;> intro hs
  · obtain ⟨sub,area,dis⟩ := mem_family.mp hs
    exact mem_family.mpr ⟨fun t ht => (same t (tile_subset hs ht)).mp (sub ht),area,dis⟩
  · obtain ⟨sub,area,dis⟩ := mem_family.mp hs
    exact mem_family.mpr ⟨fun t ht => (same t (tile_subset hs ht)).mpr (sub ht),area,dis⟩

theorem board_support {A : Finset (Finset α)} {R X : Finset α}
    (hA : ∀ t ∈ A, t ⊆ X) (h : (family A R).Nonempty) : R ⊆ X := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨sub,area,_⟩ := mem_family.mp hs
  rw [←area]
  intro p hp
  obtain ⟨t,ht,pt⟩ := mem_biUnion.mp hp
  exact hA t (sub ht) pt

theorem split_supports (A D : Finset (Finset α)) (X Y R : Finset α)
    (tileSep : Disjoint A D) (cellSep : Disjoint X Y)
    (inX : ∀ t ∈ A, t ⊆ X) (inY : ∀ t ∈ D, t ⊆ Y) (covered : R ⊆ X∪Y) :
    (family (A∪D) R).card = (family A (R∩X)).card * (family D (R∩Y)).card := by
  classical
  let a := A.filter (· ⊆ R)
  let d := D.filter (· ⊆ R)
  have ha : family A (R∩X) = family a (R∩X) := pool_congr (fun t ht => by
    simp [a,ht.trans inter_subset_left])
  have hd : family D (R∩Y) = family d (R∩Y) := pool_congr (fun t ht => by
    simp [d,ht.trans inter_subset_left])
  have h : family (A∪D) R = family (a∪d) R := pool_congr (fun t ht => by simp [a,d,ht])
  rw [ha,hd,h]
  have sides : (R∩X)∪(R∩Y)=R := by rw [←inter_union_distrib_left,inter_eq_left.mpr covered]
  conv_lhs => rw [←sides]
  apply independent_count
  · exact tileSep.mono (filter_subset ..) (filter_subset ..)
  · exact cellSep.mono inter_subset_right inter_subset_right
  · intro t ht
    obtain ⟨mem,sub⟩ := mem_filter.mp ht
    exact subset_inter sub (inX t mem)
  · intro t ht
    obtain ⟨mem,sub⟩ := mem_filter.mp ht
    exact subset_inter sub (inY t mem)

theorem three_supports (A D F : Finset (Finset α)) (X Y Z R : Finset α)
    (h₁ : Disjoint A D) (h₂ : Disjoint A F) (h₃ : Disjoint D F)
    (g₁ : Disjoint X Y) (g₂ : Disjoint X Z) (g₃ : Disjoint Y Z)
    (inX : ∀ t ∈ A, t ⊆ X) (inY : ∀ t ∈ D, t ⊆ Y) (inZ : ∀ t ∈ F, t ⊆ Z)
    (covered : R ⊆ X∪(Y∪Z)) :
    (family (A∪(D∪F)) R).card =
      (family A (R∩X)).card * ((family D (R∩Y)).card * (family F (R∩Z)).card) := by
  have both {t} (ht : t∈D∪F) : t ⊆ Y∪Z := by
    rcases mem_union.mp ht with hd|hf
    · exact (inY t hd).trans subset_union_left
    · exact (inZ t hf).trans subset_union_right
  rw [split_supports A (D∪F) X (Y∪Z) R (disjoint_union_right.mpr ⟨h₁,h₂⟩)
    (disjoint_union_right.mpr ⟨g₁,g₂⟩) inX (fun _ h => both h) covered]
  rw [split_supports D F Y Z (R∩(Y∪Z)) h₃ g₃ inY inZ inter_subset_right]
  simp [inter_assoc]
end KnechtCover


namespace KnechtGeometry
open Finset OMA.S_oeis_a366704

theorem mem_triangle_iff (n : ℕ) (p : Point) : p ∈ triangle n ↔
    0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 % 3 = p.2 % 3 ∧ p.1 % 3 ≠ 0 ∧ p.1+p.2 < 3*(n:ℤ) := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩, hm, rfl⟩ := mem_image.mp h
    obtain ⟨_,he,hn,hs⟩ := mem_filter.mp hm
    dsimp at he hn hs ⊢
    omega
  · rintro ⟨hx,hy,he,hn,hs⟩
    apply mem_image.mpr
    refine ⟨(p.1.toNat,p.2.toNat),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,?_⟩,?_⟩
    · dsimp; omega
    · dsimp; omega
    · dsimp; omega
    · exact Prod.ext (Int.toNat_of_nonneg hx) (Int.toNat_of_nonneg hy)

theorem mem_frame_iff (n : ℕ) (p : Point) : p ∈ frame n ↔
    0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 % 3 = p.2 % 3 ∧ p.1 % 3 ≠ 0 ∧
    p.1+p.2 < 3*((n:ℤ)+12) ∧
    (p.1/3 < 4 ∨ p.2/3 < 4 ∨ (3*((n:ℤ)+12)-p.1-p.2)/3 < 4) := by
  simp only [frame, mem_sdiff, mem_triangle_iff, Nat.cast_add, Nat.cast_ofNat, mem_image]
  constructor
  · rintro ⟨⟨hx,hy,he,hn,hs⟩,inner⟩
    refine ⟨hx,hy,he,hn,hs,?_⟩
    by_contra! h
    apply inner
    refine ⟨(p.1-12,p.2-12), ?_,?_⟩
    · have hphase : p.1%3=1 ∨ p.1%3=2 := by omega
      dsimp
      rcases hphase with hphase|hphase <;> omega
    · ext <;> simp
  · rintro ⟨hx,hy,he,hn,hs,short⟩
    refine ⟨⟨hx,hy,he,hn,hs⟩,?_⟩
    rintro ⟨⟨a,b⟩,mem,h⟩
    obtain ⟨ha,hb,_,_,hc⟩ := mem
    obtain ⟨hx',hy'⟩ := Prod.mk.inj (show (a+12,b+12) = (p.1,p.2) from h)
    dsimp at ha hb hc
    omega

def straight (L u v : ℤ) : Prop := v < 4 ∧ 12 ≤ u ∧ u < L-12
def corner (u v e : ℤ) : Prop := (v < 4 ∧ u < 12) ∨ (u < 4 ∧ u+v ≤ 12-e)

def region (L u v w e : ℤ) : Fin 6 → Prop :=
  ![straight L u v, straight L v w, straight L w u, corner u v e, corner v w e, corner w u e]

private theorem exactly_one {L u v w e : ℤ} (big : 32 ≤ L) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (he : 1 ≤ e) (he' : e ≤ 2) (sum : u+v+w+e=L)
    (thin : u<4 ∨ v<4 ∨ w<4) : ∃! i, region L u v w e i := by
  have separate (i j : Fin 6) (a : region L u v w e i) (b : region L u v w e j) : i=j := by
    fin_cases i <;> fin_cases j <;> simp_all [region, straight, corner] <;> omega
  have any : straight L u v ∨ straight L v w ∨ straight L w u ∨
      corner u v e ∨ corner v w e ∨ corner w u e := by unfold straight corner; omega
  obtain h|h|h|h|h|h := any
  · exact ⟨0,h,fun j hj => separate _ _ hj h⟩
  · exact ⟨1,h,fun j hj => separate _ _ hj h⟩
  · exact ⟨2,h,fun j hj => separate _ _ hj h⟩
  · exact ⟨3,h,fun j hj => separate _ _ hj h⟩
  · exact ⟨4,h,fun j hj => separate _ _ hj h⟩
  · exact ⟨5,h,fun j hj => separate _ _ hj h⟩

def atRegion (n : ℕ) (p : Point) := region ((n:ℤ)+12) (p.1/3) (p.2/3)
  ((3*((n:ℤ)+12)-p.1-p.2)/3) (p.1%3)

theorem frame_partition {n : ℕ} (hn : 20 ≤ n) {p : Point} (hp : p ∈ frame n) :
    ∃! i, atRegion n p i := by
  obtain ⟨hx,hy,he,hnz,hs,ht⟩ := (mem_frame_iff ..).mp hp
  apply exactly_one <;> omega

end KnechtGeometry


namespace KnechtGeometry
open Finset OMA.S_oeis_a366704
abbrev Pose := Fin 6 × Bool

def move (g : Pose) (d p : Point) : Point :=
  (orient g p).1 + 3*d.1 |> fun x => (x,(orient g p).2 + 3*d.2)
def tile (g : Pose) (d : Point) : Finset Point := sphinx.image (move g d)

theorem anchor_mem (g : Pose) (d : Point) : move g d (1,1) ∈ tile g d :=
  mem_image_of_mem _ (by decide : ((1,1):Point) ∈ sphinx)

theorem tile_copies (g : Pose) (d : Point) : tile g d ∈ copiesAt (move g d (1,1)) := by
  apply mem_image.mpr
  refine ⟨g,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · dsimp [move]
    constructor <;> omega
  · apply Finset.image_congr
    intro p _
    ext <;> simp [move] <;> ring

theorem mem_placements_iff (n : ℕ) (t : Finset Point) :
    t ∈ KnechtCover.placements n ↔ t ⊆ frame n ∧ ∃ g d, t = tile g d := by
  constructor
  · intro ht
    obtain ⟨hc,hs⟩ := mem_filter.mp ht
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hc
    obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hg
    refine ⟨hs,g,((a.1-(orient g (1,1)).1)/3,(a.2-(orient g (1,1)).2)/3),?_⟩
    apply Finset.image_congr
    intro p _
    ext <;> dsimp [move] <;> omega
  · rintro ⟨hs,g,d,rfl⟩
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,hs (anchor_mem g d),tile_copies g d⟩,hs⟩

def U (p : Point) : ℤ := p.1/3
def V (p : Point) : ℤ := p.2/3
def W (L : ℤ) (p : Point) : ℤ := (3*L-p.1-p.2)/3

private theorem all_spans : ∀ g : Pose, ∀ p ∈ sphinx, ∀ q ∈ sphinx,
    |U (orient g p) - U (orient g q)| ≤ 2 ∧
    |V (orient g p) - V (orient g q)| ≤ 2 ∧
    |W 0 (orient g p) - W 0 (orient g q)| ≤ 2 := by decide +kernel

theorem tile_spans {g : Pose} {d p q : Point} (hp : p ∈ tile g d) (hq : q ∈ tile g d) (L : ℤ) :
    |U p - U q| ≤ 2 ∧ |V p - V q| ≤ 2 ∧ |W L p - W L q| ≤ 2 := by
  obtain ⟨p,ap,rfl⟩ := mem_image.mp hp
  obtain ⟨q,aq,rfl⟩ := mem_image.mp hq
  obtain ⟨a,b,c⟩ := all_spans g p ap q aq
  simp only [U,V,W,move, mul_zero, zero_sub] at *
  rw [abs_le] at a b c
  constructor
  · rw [abs_le]; omega
  constructor <;> rw [abs_le] <;> omega

def rotate (L : ℤ) (p : Point) : Point := (p.2,3*L-p.1-p.2)

private theorem cyclic_pose (g : Pose) : ∃ h : Pose, ∀ p : Point,
    orient h p = ((orient g p).2, -(orient g p).1-(orient g p).2) := by
  obtain ⟨i,b⟩ := g
  refine ⟨(⟨(i.val+4)%6,Nat.mod_lt _ (by decide)⟩,b),?_⟩
  intro p
  fin_cases i <;> cases b <;> ext <;> simp [orient,turn,Function.iterate_succ_apply'] <;> ring

theorem rotate_tile (L : ℤ) (g : Pose) (d : Point) : ∃ h e,
    (tile g d).image (rotate L) = tile h e := by
  obtain ⟨h,hh⟩ := cyclic_pose g
  refine ⟨h,(d.2,L-d.1-d.2),?_⟩
  rw [tile, Finset.image_image]
  apply Finset.image_congr
  intro p _
  ext <;> simp [rotate,move,hh]
  ring

theorem rotate_mem_frame {n : ℕ} {p : Point} :
    rotate ((n:ℤ)+12) p ∈ frame n ↔ p ∈ frame n := by
  rw [mem_frame_iff, mem_frame_iff]
  dsimp [rotate]
  have hr : p.1%3=0 ∨ p.1%3=1 ∨ p.1%3=2 := by omega
  have hs : p.2%3=0 ∨ p.2%3=1 ∨ p.2%3=2 := by omega
  rcases hr with hr|hr|hr <;> rcases hs with hs|hs|hs <;> omega
end KnechtGeometry


namespace KnechtGeometry
open OMA.S_oeis_a366704

def Phase (p : Point) := p.1%3
def Side (n : ℕ) : ℤ := (n:ℤ)+12

theorem cell_coords {p : Point} {n : ℕ} (hp : p ∈ frame n) :
    0 ≤ U p ∧ 0 ≤ V p ∧ 0 ≤ W (Side n) p ∧ 1 ≤ Phase p ∧ Phase p ≤ 2 ∧
    U p + V p + W (Side n) p + Phase p = Side n ∧
    (U p < 4 ∨ V p < 4 ∨ W (Side n) p < 4) := by
  obtain ⟨a,b,c,d,e,f⟩ := (mem_frame_iff ..).mp hp
  dsimp [U,V,W,Side,Phase]
  have h : p.1%3=1 ∨ p.1%3=2 := by omega
  rcases h with h|h <;> omega

theorem neighbors_one_side {n : ℕ} {t : Finset Point} (ht : t ∈ KnechtCover.placements n)
    {p q : Point} (hp : p ∈ t) (hq : q ∈ t) (h : straight (Side n) (U p) (V p)) :
    V q < 4 ∧ 10 ≤ U q ∧ 6 ≤ W (Side n) q := by
  obtain ⟨sub,g,d,rfl⟩ := (mem_placements_iff ..).mp ht
  obtain ⟨u,v,w,e,ee,eq,thin⟩ := cell_coords (sub hp)
  obtain ⟨u',v',w',e',ee',eq',thin'⟩ := cell_coords (sub hq)
  obtain ⟨a,b,c⟩ := tile_spans hp hq (Side n)
  rw [abs_le] at a b c
  unfold straight at h
  omega

theorem cannot_touch_two_corners {n : ℕ} (hn : 20 ≤ n) {t : Finset Point}
    (ht : t ∈ KnechtCover.placements n) {p q : Point} (hp : p ∈ t) (hq : q ∈ t)
    (i j : Fin 3) (hc : atRegion n p ⟨3+i.val,by omega⟩)
    (hd : atRegion n q ⟨3+j.val,by omega⟩) : i=j := by
  obtain ⟨sub,g,d,rfl⟩ := (mem_placements_iff ..).mp ht
  obtain ⟨u,v,w,e,ee,eq,_⟩ := cell_coords (sub hp)
  obtain ⟨u',v',w',e',ee',eq',_⟩ := cell_coords (sub hq)
  obtain ⟨a,b,c⟩ := tile_spans hp hq (Side n)
  rw [abs_le] at a b c
  change region (Side n) (U p) (V p) (W (Side n) p) (Phase p) _ at hc
  change region (Side n) (U q) (V q) (W (Side n) q) (Phase q) _ at hd
  have big : 32 ≤ Side n := by unfold Side; omega
  fin_cases i <;> fin_cases j <;> simp [region,corner] at hc hd ⊢ <;> omega

def stripPoint (c b : ℕ) : Point :=
  (3*((c:ℤ)+12)+((b:ℤ)%2+1),3*((b:ℤ)/2)+((b:ℤ)%2+1))

private theorem strip_point_mem {n c b : ℕ} (hc : c<n-12) (hb : b<8) (hn : 20≤n) :
    stripPoint c b ∈ frame n ∧ straight (Side n) (U (stripPoint c b)) (V (stripPoint c b)) := by
  rw [mem_frame_iff]
  dsimp [U,V,straight,Side,stripPoint]
  have h : (b:ℤ)%2=0 ∨ (b:ℤ)%2=1 := by omega
  rcases h with h|h <;> omega

def stripEquiv (n : ℕ) (hn : 20 ≤ n) : Fin (n-12) × Fin 8 ≃
    {p : Point // p ∈ frame n ∧ straight (Side n) (U p) (V p)} where
  toFun q := ⟨stripPoint q.1.val q.2.val,strip_point_mem q.1.isLt q.2.isLt hn⟩
  invFun p := (
    ⟨((U p.val)-12).toNat,by have h := p.property.2; unfold straight Side at h; omega⟩,
    ⟨(2*V p.val+Phase p.val-1).toNat,by
      obtain ⟨_,hv,_,he,he',_⟩ := cell_coords p.property.1
      have h := p.property.2; unfold straight at h; omega⟩)
  left_inv q := by
    rcases q with ⟨⟨c,hc⟩,⟨b,hb⟩⟩
    apply Prod.ext <;> apply Fin.ext <;> dsimp [U,V,Phase,stripPoint] <;> omega
  right_inv p := by
    obtain ⟨p,hp,h⟩ := p
    have h' := (mem_frame_iff ..).mp hp
    obtain ⟨hu,hv,hw,he,he',_⟩ := cell_coords hp
    have hU : 12 ≤ p.1/3 := h.2.1
    have hV : 0 ≤ p.2/3 := hv
    have rr : p.1%3 = p.2%3 := h'.2.2.1
    have phase : p.1%3=1 ∨ p.1%3=2 := by change 1 ≤ p.1%3 at he; omega
    apply Subtype.ext
    dsimp [stripPoint,U,V,Phase] at *
    apply Prod.ext <;> dsimp <;> rcases phase with ph|ph <;> omega

end KnechtGeometry

namespace KnechtGeometry
open OMA.S_oeis_a366704 KnechtCover Finset

noncomputable def zone (n : ℕ) (i : Fin 3) : Finset Point := by
  classical
  exact (frame n).filter fun p => atRegion n p ⟨i.val,by omega⟩

def longitudinal (n : ℕ) (p : Point) : Fin 3 → ℤ := ![U p,V p,W (Side n) p]

noncomputable def middle (n : ℕ) (i : Fin 3) : Finset (Finset Point) := by
  classical
  exact (placements n).filter fun t => t ⊆ zone n i ∧ ∃ p ∈ t, longitudinal n p i < Side n-14

noncomputable def middles (n : ℕ) := middle n 0 ∪ (middle n 1 ∪ middle n 2)
noncomputable def zones (n : ℕ) := zone n 0 ∪ (zone n 1 ∪ zone n 2)
noncomputable def boundary (n : ℕ) := placements n \ middles n

theorem zone_sep {n : ℕ} (hn : 20 ≤ n) {i j : Fin 3} (ne : i ≠ j) :
    Disjoint (zone n i) (zone n j) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hi hj
  obtain ⟨hf,hi⟩ := mem_filter.mp hi
  obtain ⟨_,hj⟩ := mem_filter.mp hj
  obtain ⟨k,_,uniq⟩ := frame_partition hn hf
  have a := (uniq _ hi).trans (uniq _ hj).symm
  exact ne (Fin.ext (congrArg (fun v : Fin 6 => v.val) a))

theorem middle_in {n : ℕ} {i : Fin 3} {t : Finset Point} (ht : t ∈ middle n i) :
    t ⊆ zone n i := (mem_filter.mp ht).2.1

theorem middle_sep {n : ℕ} (hn : 20 ≤ n) {i j : Fin 3} (ne : i ≠ j) :
    Disjoint (middle n i) (middle n j) := by
  classical
  apply Finset.disjoint_left.mpr
  intro t ht hj
  obtain ⟨p,hp,_⟩ := (mem_filter.mp ht).2.2
  exact Finset.disjoint_left.mp (zone_sep hn ne) (middle_in ht hp) (middle_in hj hp)

theorem middles_sub (n : ℕ) : middles n ⊆ placements n := by
  apply union_subset (filter_subset ..)
  exact union_subset (filter_subset ..) (filter_subset ..)

theorem cut_frame (n : ℕ) (hn : 20 ≤ n) :
    a n = ∑ u ∈ partials (boundary n) (frame n),
      let R := frame n \ u.biUnion id
      if R ⊆ zones n then
        (family (middle n 0) (R∩zone n 0)).card *
        ((family (middle n 1) (R∩zone n 1)).card * (family (middle n 2) (R∩zone n 2)).card)
      else 0 := by
  classical
  rw [source_count]
  have split : boundary n ∪ middles n = placements n := sdiff_union_of_subset (middles_sub n)
  conv_lhs => rw [←split]
  have sep : Disjoint (boundary n) (middles n) := Finset.disjoint_left.mpr (fun _ ht hi => (mem_sdiff.mp ht).2 hi)
  rw [cut_count _ _ _ sep]
  apply sum_congr rfl
  intro u _
  dsimp only
  split_ifs with h
  · apply three_supports
    · exact middle_sep hn (by decide)
    · exact middle_sep hn (by decide)
    · exact middle_sep hn (by decide)
    · exact zone_sep hn (by decide)
    · exact zone_sep hn (by decide)
    · exact zone_sep hn (by decide)
    · exact fun _ ht => middle_in ht
    · exact fun _ ht => middle_in ht
    · exact fun _ ht => middle_in ht
    · exact h
  · by_contra nz
    apply h
    apply board_support (A := middles n) _ (Finset.card_pos.mp (Nat.pos_of_ne_zero nz))
    intro t ht
    rcases mem_union.mp ht with h₀|h'
    · exact (middle_in h₀).trans subset_union_left
    rcases mem_union.mp h' with h₁|h₂
    · exact (middle_in h₁).trans (subset_union_left.trans subset_union_right)
    · exact (middle_in h₂).trans (subset_union_right.trans subset_union_right)

end KnechtGeometry


namespace KnechtSphinx
open Finset

/-- A choice retains the order of the input list of physical tile masks. -/
def groups : List ℕ → ℕ → List (List ℕ × ℕ)
  | [],s => [([],s)]
  | a::ts,s => groups ts s ++ if (s &&& a)=0 then
      (groups ts (s ||| a)).map (fun z => (a::z.1,z.2)) else []

theorem complete_groups {ts xs : List ℕ} (sub : xs.Sublist ts)
    (pair : xs.Pairwise (fun a b => a &&& b = 0))
    (s : ℕ) (free : ∀ a ∈ xs, s &&& a = 0) :
    (xs,xs.foldl (· ||| ·) s) ∈ groups ts s := by
  induction sub generalizing s with
  | slnil => simp [groups]
  | cons a sub ih => exact List.mem_append_left _ (ih pair s free)
  | cons_cons a sub ih =>
    rw [List.pairwise_cons] at pair
    simp only [groups, free a List.mem_cons_self, if_true, List.foldl_cons, List.mem_append, List.mem_map]
    right
    exact ⟨_, ih pair.2 (s ||| a) (fun b hb => by
      rw [Nat.and_or_distrib_right,free b (List.mem_cons_of_mem _ hb),pair.1 b hb,Nat.zero_or]),rfl⟩

theorem sound_groups {ts xs : List ℕ} {s u : ℕ} (h : (xs,u) ∈ groups ts s) :
    xs.Sublist ts ∧ xs.Pairwise (fun a b => a &&& b=0) ∧
    (∀ a ∈ xs, s &&& a=0) ∧ u=xs.foldl (· ||| ·) s := by
  induction ts generalizing s xs u with
  | nil =>
    simp [groups] at h
    obtain ⟨rfl,rfl⟩ := h
    simp
  | cons a ts ih =>
    rw [groups,List.mem_append] at h
    rcases h with h|h
    · obtain ⟨subl,pair,free,un⟩ := ih h
      exact ⟨subl.cons a,pair,free,un⟩
    · split at h
      next ha =>
        obtain ⟨⟨l,v⟩,hm,eq⟩ := List.mem_map.mp h
        simp only [Prod.mk.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        obtain ⟨subl,pair,free,un⟩ := ih hm
        have hh (b) (hb : b∈l) : s &&& b=0 ∧ a &&& b=0 := by
          have e := free b hb
          rwa [Nat.and_or_distrib_right, Nat.or_eq_zero_iff] at e
        refine ⟨subl.cons_cons a,List.pairwise_cons.mpr ⟨fun b hb => (hh b hb).2,pair⟩,?_,un⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · exact ha
        · exact (hh b hb).1
      next => simp at h

/-- Tiles starting in either of the two columns immediately preceding the cut and reaching it.
Column indices −2,−1,0,1 are stored locally as 0,1,2,3. -/
def incomingTiles : List ℕ :=
  (compactTiles.filter (· ≥ 65536)) ++ ((compactTiles.map (· * 256)).filter (· ≥ 65536))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem incoming_table :
    ((groups incomingTiles 0).map (fun z => z.2 / 65536)).toFinset = Finset.univ.image mask := by
  decide +kernel

theorem entrance_iff (m : ℕ) : (∃ s : State, mask s=m) ↔
    ∃ xs : List ℕ, xs.Sublist incomingTiles ∧ xs.Pairwise (fun a b => a &&& b=0) ∧
      xs.foldl (· ||| ·) 0 / 65536=m := by
  have eq := Finset.ext_iff.mp incoming_table m
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and] at eq
  constructor
  · intro h
    obtain ⟨⟨xs,v⟩,hm,rfl⟩ := eq.mpr h
    obtain ⟨sub,pair,_,rfl⟩ := sound_groups hm
    exact ⟨xs,sub,pair,rfl⟩
  · rintro ⟨xs,sub,pair,rfl⟩
    apply eq.mp
    exact ⟨_,complete_groups sub pair 0 (by simp),rfl⟩

end KnechtSphinx


namespace KnechtSphinx
open Finset

def exits (s : ℕ) : Finset (List ℕ × ℕ) :=
  (((groups compactTiles s).filter (fun z => z.2%256=255)).map (fun z => (z.1,z.2/256))).toFinset

theorem exit_iff (b : List ℕ) (s t : ℕ) : (b,t) ∈ exits s ↔
    b.Sublist compactTiles ∧ b.Pairwise (fun a c => a &&& c=0) ∧
    (∀ a ∈ b, s &&& a=0) ∧ (b.foldl (· ||| ·) s)%256=255 ∧
    (b.foldl (· ||| ·) s)/256=t := by
  simp only [exits, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a,v,⟨hm,full⟩,rfl,rfl⟩
    obtain ⟨sub,pair,free,rfl⟩ := sound_groups hm
    exact ⟨sub,pair,free,full,rfl⟩
  · rintro ⟨sub,pair,free,full,rfl⟩
    exact ⟨_,_,⟨complete_groups sub pair _ free,full⟩,rfl,rfl⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem exit_transfer : ∀ s : State,
    (exits (mask s)).val.map Prod.snd = ((↑(neighbors s):Multiset State).map mask) := by decide +kernel

def routes : ℕ → ℕ → ℕ → Finset (List (List ℕ))
  | 0,s,t => if s=t then {[]} else ∅
  | k+1,s,t => (exits s).biUnion fun e => (routes k e.2 t).image (e.1::·)

theorem routes_cons (k s t : ℕ) (b : List ℕ) (xs : List (List ℕ)) :
    b::xs ∈ routes (k+1) s t ↔ ∃ u, (b,u) ∈ exits s ∧ xs ∈ routes k u t := by
  simp [routes,Prod.exists]

theorem route_step (k s t : ℕ) : (routes (k+1) s t).card =
    ∑ e ∈ exits s, (routes k e.2 t).card := by
  rw [routes,card_biUnion]
  · apply sum_congr rfl
    intro e _
    apply card_image_of_injective
    exact List.cons_injective (a:=e.1)
  · rintro ⟨a,i⟩ ha ⟨b,j⟩ hb ne
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    obtain ⟨v,_,rfl⟩ := mem_image.mp h₁
    obtain ⟨w,_,eq⟩ := mem_image.mp h₂
    have ab : b=a := (List.cons.inj eq).1
    subst b
    have hi := ((exit_iff a s i).mp ha).2.2.2.2
    have hj := ((exit_iff a s j).mp hb).2.2.2.2
    exact ne (Prod.ext rfl (hi.symm.trans hj))

private theorem push (s : State) (v : ℕ → ℤ) :
    (∑ e ∈ exits (mask s), v e.2) = advance (v ∘ mask) s := by
  have h := congrArg (fun m : Multiset ℕ => (m.map v).sum) (exit_transfer s)
  simpa only [Multiset.map_map,advance,Finset.sum_map_val,Function.comp_apply] using h

theorem route_walk (k : ℕ) (s t : State) :
    ((routes k (mask s) (mask t)).card : ℤ) = physicalWalk k (mask s) (mask t) := by
  rw [physical_agrees]
  induction k generalizing s with
  | zero =>
    rw [← physical_agrees]
    by_cases h : mask s=mask t <;> simp [routes,physicalWalk,h]
  | succ k ih =>
    rw [route_step,Nat.cast_sum,push s (fun u => ((routes k u (mask t)).card:ℤ))]
    have he : ((fun u : ℕ => ((routes k u (mask t)).card:ℤ)) ∘ mask) = fun u => walk k u t :=
      funext ih
    rw [he]
    exact (congrFun (Function.iterate_succ_apply' advance k (fun u => if u=t then (1:ℤ) else 0)) s).symm

end KnechtSphinx


namespace KnechtGeometry
open Finset KnechtCover OMA.S_oeis_a366704

def localView (L : ℤ) (p : Point) : Fin 3 → Point := ![p,rotate L p,rotate L (rotate L p)]
def pad (p : Point) : Prop :=
  (V p < 4 ∧ U p < 14) ∨ (U p < 4 ∧ U p + V p ≤ 14 - Phase p)
def terminal (p : Point) : Prop := U p < 4 ∧ 12 < U p + V p + Phase p ∧ U p + V p + Phase p ≤ 14
def central (p : Point) : Prop := corner (U p) (V p) (Phase p)
def cornerRule (t : Finset Point) : Prop :=
  (∀ p ∈ t, pad p) ∧ ((∃ p ∈ t, central p) ∨ (∀ p ∈ t, terminal p))

private theorem cyclic_coords (L : ℤ) (p : Point) :
    U (rotate L p)=V p ∧ V (rotate L p)=W L p ∧ W L (rotate L p)=U p := by
  dsimp [U,V,W,rotate]; omega
private theorem cyclic_phase {n : ℕ} {p : Point} (hp : p ∈ frame n) :
    Phase (rotate (Side n) p)=Phase p := ((mem_frame_iff ..).mp hp).2.2.1.symm

def Rgn (n : ℕ) (i : Fin 3) (p : Point) : Prop := atRegion n p ⟨i.val,by omega⟩
def Crn (n : ℕ) (i : Fin 3) (p : Point) : Prop := atRegion n p ⟨3+i.val,by omega⟩
theorem zone_iff {n i p} : p ∈ zone n i ↔ p ∈ frame n ∧ Rgn n i p := by classical exact mem_filter

private theorem as_cases {n p} (hp : p ∈ frame n) (hn : 20 ≤ n) :
    (∃ i, Rgn n i p) ∨ ∃ i, Crn n i p := by
  obtain ⟨k,hk,_⟩ := frame_partition hn hp
  fin_cases k
  · exact Or.inl ⟨0,hk⟩
  · exact Or.inl ⟨1,hk⟩
  · exact Or.inl ⟨2,hk⟩
  · exact Or.inr ⟨0,hk⟩
  · exact Or.inr ⟨1,hk⟩
  · exact Or.inr ⟨2,hk⟩

theorem same_strip {n t} (ht : t ∈ placements n)
    {p q : Point} (hp : p ∈ t) (hq : q ∈ t) (i j : Fin 3)
    (hi : Rgn n i p) (hj : Rgn n j q) : i=j := by
  obtain ⟨sub,g,d,rfl⟩ := (mem_placements_iff ..).mp ht
  obtain ⟨hu,hv,hw,he,hh,eq,_⟩ := cell_coords (sub hp)
  obtain ⟨hu',hv',hw',he',hh',eq',_⟩ := cell_coords (sub hq)
  obtain ⟨a,b,c⟩ := tile_spans hp hq (Side n)
  rw [abs_le] at a b c
  change region (Side n) (U p) (V p) (W (Side n) p) (Phase p) ⟨i.val,by omega⟩ at hi
  change region (Side n) (U q) (V q) (W (Side n) q) (Phase q) ⟨j.val,by omega⟩ at hj
  fin_cases i <;> fin_cases j <;> simp [region,straight] at hi hj ⊢ <;> omega

theorem view_frame {n p} (i : Fin 3) (h : p ∈ frame n) : localView (Side n) p i ∈ frame n := by
  fin_cases i
  · exact h
  · exact rotate_mem_frame.mpr h
  · exact rotate_mem_frame.mpr (rotate_mem_frame.mpr h)

theorem view_central {n p} (hp : p∈frame n) (i : Fin 3) :
    Crn n i p ↔ central (localView (Side n) p i) := by
  have c := cyclic_coords (Side n) p
  have d := cyclic_coords (Side n) (rotate (Side n) p)
  have e := cyclic_phase hp
  have f := cyclic_phase (p := rotate (Side n) p) (rotate_mem_frame.mpr hp)
  change region (Side n) (U p) (V p) (W (Side n) p) (Phase p) ⟨3+i.val,by omega⟩ ↔ central (localView (Side n) p i)
  fin_cases i <;> simp [region,central,localView,c.1,c.2.1,c.2.2,d.1,d.2.1,e,f]

theorem central_neighbors {n t} (hn : 20 ≤ n) (ht : t ∈ placements n)
    {p q : Point} (hp : p ∈ t) (hq : q ∈ t) (i : Fin 3) (hi : Crn n i p) :
    pad (localView (Side n) q i) := by
  obtain ⟨sub,g,d,rfl⟩ := (mem_placements_iff ..).mp ht
  obtain ⟨hu,hv,hw,he,hh,eq,_⟩ := cell_coords (sub hp)
  obtain ⟨hu',hv',hw',he',hh',eq',thin⟩ := cell_coords (sub hq)
  obtain ⟨a,b,c⟩ := tile_spans hp hq (Side n)
  rw [abs_le] at a b c
  have big : 32 ≤ Side n := by unfold Side; omega
  have cq := cyclic_coords (Side n) q
  have dq := cyclic_coords (Side n) (rotate (Side n) q)
  have eq₁ := cyclic_phase (sub hq)
  have eq₂ := cyclic_phase (p := rotate (Side n) q) (rotate_mem_frame.mpr (sub hq))
  change region (Side n) (U p) (V p) (W (Side n) p) (Phase p) ⟨3+i.val,by omega⟩ at hi
  fin_cases i <;> simp [region,corner] at hi <;>
    simp [localView,pad,cq.1,cq.2.1,cq.2.2,dq.1,dq.2.1,eq₁,eq₂] <;> omega


def prev (i : Fin 3) : Fin 3 := ⟨(i.val+2)%3,by omega⟩
def next (i : Fin 3) : Fin 3 := ⟨(i.val+1)%3,by omega⟩

theorem view_terminal {n p} (hn : 20≤n) (hp : p∈frame n) (i : Fin 3) :
    terminal (localView (Side n) p i) ↔
      Rgn n (prev i) p ∧ Side n-14 ≤ longitudinal n p (prev i) := by
  obtain ⟨u,v,w,e,f,eq,_⟩ := cell_coords hp
  have big : 32≤Side n := by unfold Side; omega
  have c := cyclic_coords (Side n) p
  have d := cyclic_coords (Side n) (rotate (Side n) p)
  have ee := cyclic_phase hp
  have ff := cyclic_phase (p := rotate (Side n) p) (rotate_mem_frame.mpr hp)
  change _ ↔ region (Side n) (U p) (V p) (W (Side n) p) (Phase p) ⟨(prev i).val,by omega⟩ ∧ _
  fin_cases i <;> simp [prev,terminal,region,straight,longitudinal,localView,c.1,c.2.1,c.2.2,d.1,d.2.1,ee,ff] <;> omega

private theorem prev_next (i : Fin 3) : prev (next i)=i := by fin_cases i <;> decide

theorem boundary_iff {n : ℕ} (hn : 20≤n) {t : Finset Point} (ht : t ∈ placements n) :
    t ∈ boundary n ↔ ∃ i : Fin 3, cornerRule (t.image (fun p => localView (Side n) p i)) := by
  classical
  have sub := ((mem_placements_iff ..).mp ht).1
  have non : t.Nonempty := by obtain ⟨_,g,d,rfl⟩ := (mem_placements_iff ..).mp ht; exact ⟨_,anchor_mem g d⟩
  have middle_iff (i : Fin 3) : t ∈ middle n i ↔
      (∀ p∈t, Rgn n i p) ∧ ∃ p∈t, longitudinal n p i < Side n-14 := by
    rw [middle,mem_filter]
    constructor
    · rintro ⟨_,h,f⟩
      exact ⟨fun p hp => (zone_iff.mp (h hp)).2,f⟩
    · rintro ⟨h,f⟩
      exact ⟨ht, fun p hp => zone_iff.mpr ⟨sub hp,h p hp⟩,f⟩
  have stays : t ∈ middles n ↔ ∃ i, t∈middle n i := by
    simp only [middles,mem_union]
    constructor
    · rintro (h|h|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    · rintro ⟨i,h⟩
      fin_cases i
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  simp only [boundary,mem_sdiff,ht,true_and,stays]
  constructor
  · intro no
    by_cases cornerHit : ∃ i p, p∈t ∧ Crn n i p
    · obtain ⟨i,p,hp,hi⟩ := cornerHit
      refine ⟨i,?_, Or.inl ⟨_,mem_image_of_mem _ hp,(view_central (sub hp) i).mp hi⟩⟩
      intro v hv
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
      exact central_neighbors hn ht hp hq i hi
    · have allR (p) (hp : p∈t) : ∃ i, Rgn n i p :=
        (as_cases (sub hp) hn).resolve_right (fun ⟨i,hi⟩ => cornerHit ⟨i,p,hp,hi⟩)
      obtain ⟨p,hp⟩ := non
      obtain ⟨i,hi⟩ := allR p hp
      have whole (q) (hq : q∈t) : Rgn n i q := by
        obtain ⟨j,hj⟩ := allR q hq
        rw [same_strip ht hp hq i j hi hj]
        exact hj
      have low (q) (hq : q∈t) : Side n-14 ≤ longitudinal n q i :=
        le_of_not_gt (fun h => no ⟨i,(middle_iff i).mpr ⟨whole,q,hq,h⟩⟩)
      have tail (x) (hx : x∈t.image (fun p => localView (Side n) p (next i))) : terminal x := by
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
        apply (view_terminal hn (sub hq) (next i)).mpr
        rw [prev_next]; exact ⟨whole q hq,low q hq⟩
      exact ⟨next i,fun x hx => Or.inr ⟨(tail x hx).1,by have e := (tail x hx).2.2; omega⟩,Or.inr tail⟩
  · rintro ⟨i,_,hit|tail⟩ ⟨j,hj⟩
    · obtain ⟨x,hx,hc⟩ := hit
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      have hc' := (view_central (sub hp) i).mpr hc
      have hs := ((middle_iff j).mp hj).1 p hp
      obtain ⟨k,_,uniq⟩ := frame_partition hn (sub hp)
      have eq := (uniq _ hc').trans (uniq _ hs).symm
      have z := congrArg (fun k : Fin 6 => k.val) eq
      change 3+i.val=j.val at z
      omega
    · obtain ⟨whole,p,hp,lp⟩ := (middle_iff j).mp hj
      obtain ⟨rp,ge⟩ := (view_terminal hn (sub hp) i).mp (tail _ (mem_image_of_mem _ hp))
      have ij := same_strip ht hp hp _ _ rp (whole p hp)
      rw [ij] at ge; omega

end KnechtGeometry

namespace KnechtGeometry
open Finset KnechtCover OMA.S_oeis_a366704

def opposite (i : Fin 3) : Fin 3 := ⟨(3-i.val)%3,by omega⟩

theorem reverse_view (L : ℤ) (p : Point) (i : Fin 3) :
    localView L (localView L p i) (opposite i)=p := by
  fin_cases i <;> apply Prod.ext <;> simp [localView,opposite,rotate] <;> ring

theorem opposite_twice (i : Fin 3) : opposite (opposite i)=i := by fin_cases i <;> decide

def viewEquiv (n : ℕ) (i : Fin 3) : Point ≃ Point where
  toFun p := localView (Side n) p i
  invFun p := localView (Side n) p (opposite i)
  left_inv p := reverse_view .. 
  right_inv p := by simpa only [opposite_twice] using reverse_view (Side n) p (opposite i)

def readTile (n : ℕ) (i : Fin 3) (t : Finset Point) :=
  t.image (fun p => localView (Side n) p i)

theorem tile_recover (n : ℕ) (i : Fin 3) (t : Finset Point) :
    readTile n (opposite i) (readTile n i t)=t := by
  simp [readTile,Finset.image_image,Function.comp_def,reverse_view]

theorem read_placement {n t} (ht : t∈placements n) (i : Fin 3) :
    readTile n i t ∈ placements n := by
  obtain ⟨sub,g,d,rfl⟩ := (mem_placements_iff ..).mp ht
  apply (mem_placements_iff ..).mpr
  constructor
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact view_frame i (sub hp)
  · obtain ⟨a,b,h⟩ := rotate_tile (Side n) g d
    obtain ⟨c,e,j⟩ := rotate_tile (Side n) a b
    fin_cases i
    · exact ⟨g,d,by simp [readTile,localView]⟩
    · exact ⟨a,b,h⟩
    · refine ⟨c,e,?_⟩
      change (tile g d).image (fun p => rotate (Side n) (rotate (Side n) p))=tile c e
      rw [←j,←h,Finset.image_image]; rfl

theorem view_membership (n : ℕ) (i : Fin 3) (t : Finset Point) :
    readTile n i t ∈ placements n ↔ t ∈ placements n := by
  refine ⟨fun h => ?_,fun h => read_placement h i⟩
  simpa only [tile_recover] using read_placement h (opposite i)

theorem padded_frame {n m : ℕ} (hn : 20 ≤ n) (hm : 20 ≤ m) {p : Point} (h : pad p) :
    p∈frame n ↔ p∈frame m := by
  rw [mem_frame_iff,mem_frame_iff]
  dsimp [pad,U,V,Phase] at h
  constructor <;> rintro ⟨a,b,c,d,e,f⟩ <;> refine ⟨a,b,c,d,?_,?_⟩ <;> omega

/-- Any sufficiently large reference frame supplies the same corner catalogue. -/
class FrameReference where
  width : ℕ
  large : 20 ≤ width

variable [refWidth : FrameReference]

noncomputable def catalogue : Finset (Finset Point) := by classical exact (placements refWidth.width).filter cornerRule

set_option maxRecDepth 4000 in
theorem catalogue_iff {n : ℕ} (hn : 20 ≤ n) {t : Finset Point} :
    t∈catalogue ↔ t∈placements n ∧ cornerRule t := by
  classical
  have changeN {i j : ℕ} (hi : 20 ≤ i) (hj : 20 ≤ j) (h : t∈placements i) (rule : cornerRule t) :
      t∈placements j := by
    obtain ⟨sub,pose⟩ := (mem_placements_iff ..).mp h
    exact (mem_placements_iff ..).mpr ⟨fun p hp => (padded_frame hi hj (rule.1 p hp)).mp (sub hp),pose⟩
  simp only [catalogue,mem_filter]
  exact ⟨fun ⟨h,c⟩ => ⟨changeN (i := refWidth.width) (j := n) refWidth.large hn h c,c⟩, fun ⟨h,c⟩ => ⟨changeN (i := n) (j := refWidth.width) hn refWidth.large h c,c⟩⟩

set_option maxRecDepth 4000 in
theorem boundary_as_charts (n : ℕ) (hn : 20 ≤ n) :
    boundary n = (univ : Finset (Fin 3)).biUnion (fun i => catalogue.image (readTile n (opposite i))) := by
  classical
  ext t
  simp only [mem_biUnion,mem_univ,true_and,mem_image]
  constructor
  · intro h
    have place := (mem_sdiff.mp h).1
    obtain ⟨i,rule⟩ := (boundary_iff hn place).mp h
    exact ⟨i,readTile n i t,(catalogue_iff hn).mpr ⟨read_placement (t := t) place i,rule⟩,tile_recover ..⟩
  · rintro ⟨i,v,hv,rfl⟩
    obtain ⟨place,rule⟩ := (catalogue_iff hn).mp hv
    apply (boundary_iff hn (read_placement (t := v) place (opposite i))).mpr
    refine ⟨i,?_⟩
    change cornerRule (readTile n i (readTile n (opposite i) v))
    have e := tile_recover n (opposite i) v
    rw [opposite_twice] at e
    rwa [e]

end KnechtGeometry


namespace KnechtGeometry
variable [refWidth : FrameReference]
open Finset KnechtCover OMA.S_oeis_a366704

def chartCell (n : ℕ) (i : Fin 3) (p : Point) := localView (Side n) p (opposite i)
def chartTile (n : ℕ) (i : Fin 3) (t : Finset Point) := readTile n (opposite i) t
def chartSet (n : ℕ) (i : Fin 3) (s : Finset (Finset Point)) := s.image (chartTile n i)

theorem read_chart (n : ℕ) (i : Fin 3) (t : Finset Point) :
    readTile n i (chartTile n i t)=t := by
  simpa only [chartTile,opposite_twice] using tile_recover n (opposite i) t

theorem chartCell_inj (n : ℕ) (i : Fin 3) : Function.Injective (chartCell n i) :=
  (viewEquiv n i).symm.injective

theorem chartTile_inj (n : ℕ) (i : Fin 3) : Function.Injective (chartTile n i) :=
  Function.LeftInverse.injective (read_chart n i)

theorem chart_mem_iff {n i p t} : chartCell n i p∈chartTile n i t ↔ p∈t := by
  change chartCell n i p ∈ t.image (chartCell n i) ↔ p∈t
  exact (chartCell_inj n i).mem_finset_image

theorem chart_tile_disjoint (n : ℕ) (i : Fin 3) (s t : Finset Point) :
    Disjoint (chartTile n i s) (chartTile n i t) ↔ Disjoint s t := by
  exact Finset.disjoint_image (chartCell_inj n i)

theorem pads_separate {n : ℕ} (hn : 20 ≤ n) {p : Point} (hp : p∈frame n)
    {i j : Fin 3} (ne : i≠j) (hi : pad (localView (Side n) p i)) (hj : pad (localView (Side n) p j)) : False := by
  obtain ⟨u,v,w,e,f,eq,_⟩ := cell_coords hp
  have big : 32≤Side n := by unfold Side; omega
  have third : (rotate (Side n) (rotate (Side n) p)).2=p.1 := by simp [rotate]
  have e₁ : Phase (rotate (Side n) p)=Phase p := ((mem_frame_iff ..).mp hp).2.2.1.symm
  have e₂ : Phase (rotate (Side n) (rotate (Side n) p))=Phase (rotate (Side n) p) :=
    ((mem_frame_iff ..).mp (show rotate (Side n) p ∈ frame n from rotate_mem_frame.mpr hp)).2.2.1.symm
  have a : U (rotate (Side n) p)=V p := rfl
  have b : V (rotate (Side n) p)=W (Side n) p := rfl
  have c : U (rotate (Side n) (rotate (Side n) p))=W (Side n) p := rfl
  have d : V (rotate (Side n) (rotate (Side n) p))=U p := by unfold V U; rw [third]
  fin_cases i <;> fin_cases j <;> first
    | exact ne rfl
    | (simp [localView,pad,a,b,c,d,e₁,e₂] at hi hj; omega)


theorem cross_disjoint {n : ℕ} (hn : 20 ≤ n) {i j : Fin 3} (ne : i≠j)
    {s t : Finset Point} (hs : s∈catalogue) (ht : t∈catalogue) :
    Disjoint (chartTile n i s) (chartTile n j t) := by
  apply Finset.disjoint_left.mpr
  intro p hi hj
  have gs := (catalogue_iff hn).mp hs
  have gt := (catalogue_iff hn).mp ht
  have state := read_placement gs.1 (opposite i)
  have pframe := ((mem_placements_iff ..).mp state).1 hi
  apply pads_separate hn pframe ne
  · apply gs.2.1
    rw [←read_chart n i s]
    exact mem_image_of_mem _ hi
  · apply gt.2.1
    rw [←read_chart n j t]
    exact mem_image_of_mem _ hj

end KnechtGeometry


namespace KnechtGeometry
variable [refWidth : FrameReference]
open Finset KnechtCover OMA.S_oeis_a366704

noncomputable def cornerOptions := partials catalogue (frame refWidth.width)
abbrev OptionChoice := ↥cornerOptions
abbrev Configuration := Fin 3 → OptionChoice
def assembled (n : ℕ) (s : Configuration) : Finset (Finset Point) :=
  Finset.univ.biUnion (fun i => chartSet n i (s i).val)

theorem assembled_iff {n s t} : t∈assembled n s ↔ ∃ i v, v∈(s i).val ∧ chartTile n i v=t := by
  simp [assembled,chartSet]

private theorem option_sub (c : OptionChoice) : c.val ⊆ catalogue :=
  (mem_partials.mp c.property).1

theorem chart_eq {n : ℕ} (hn : 20 ≤ n) {i j : Fin 3} {s t : Finset Point}
    (hs : s∈catalogue) (ht : t∈catalogue) (eq : chartTile n i s=chartTile n j t) : i=j ∧ s=t := by
  have ij : i=j := by
    by_contra ne
    have dis := cross_disjoint hn ne hs ht
    obtain ⟨_,g,d,gs⟩ := (mem_placements_iff n s).mp ((catalogue_iff hn).mp hs).1
    have pt : move g d (1,1) ∈ s := gs ▸ anchor_mem g d
    have mem := (chart_mem_iff (n:=n) (i:=i)).mpr pt
    exact Finset.disjoint_left.mp dis mem (eq ▸ mem)
  subst j
  exact ⟨rfl,chartTile_inj n i eq⟩

theorem chart_in_assembled {n : ℕ} (hn : 20 ≤ n) (s : Configuration) {i : Fin 3}
    {t : Finset Point} (ht : t∈catalogue) : chartTile n i t∈assembled n s ↔ t∈(s i).val := by
  constructor
  · rintro h
    obtain ⟨j,v,hv,eq⟩ := assembled_iff.mp h
    obtain ⟨rfl,rfl⟩ := chart_eq hn (option_sub _ hv) ht eq
    exact hv
  · exact fun h => assembled_iff.mpr ⟨i,t,h,rfl⟩

theorem assembly_valid (n : ℕ) (hn : 20 ≤ n) (s : Configuration) :
    assembled n s ∈ partials (boundary n) (frame n) := by
  apply mem_partials.mpr
  have sub : assembled n s ⊆ boundary n := by
    intro t ht
    obtain ⟨i,v,hv,rfl⟩ := assembled_iff.mp ht
    rw [boundary_as_charts n hn]
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (option_sub _ hv)⟩
  refine ⟨sub,?_,?_⟩
  · intro p hp
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp hp
    exact ((mem_placements_iff ..).mp (mem_sdiff.mp (sub ht)).1).1 pt
  · intro a ha b hb ne
    obtain ⟨i,v,hv,rfl⟩ := assembled_iff.mp ha
    obtain ⟨j,w,hw,rfl⟩ := assembled_iff.mp hb
    by_cases e : i=j
    · subst j
      apply (chart_tile_disjoint n i v w).mpr
      exact (mem_partials.mp (s i).property).2.2 _ hv _ hw (fun h => ne (h ▸ rfl))
    · exact cross_disjoint hn e (option_sub _ hv) (option_sub _ hw)

noncomputable def extract (n : ℕ) (s : Finset (Finset Point)) (i : Fin 3) :=
  catalogue.filter (fun t => chartTile n i t ∈ s)

theorem extract_valid {n : ℕ} (s : Finset (Finset Point)) (hs : s∈partials (boundary n) (frame n))
    (i : Fin 3) : extract n s i∈cornerOptions := by
  apply mem_partials.mpr
  refine ⟨filter_subset ..,?_,?_⟩
  · intro p hp
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp hp
    exact ((mem_placements_iff refWidth.width t).mp ((catalogue_iff (n:=refWidth.width) refWidth.large).mp (mem_filter.mp ht).1).1).1 pt
  · intro a ha b hb ne
    apply (chart_tile_disjoint n i a b).mp
    exact (mem_partials.mp hs).2.2 _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2 ((chartTile_inj n i).ne ne)

noncomputable def choicesEquiv (n : ℕ) (hn : 20 ≤ n) :
    Configuration ≃ ↥(partials (boundary n) (frame n)) where
  toFun s := ⟨assembled n s,assembly_valid n hn s⟩
  invFun s i := ⟨extract n s.val i,extract_valid _ s.property i⟩
  left_inv s := by
    funext i
    apply Subtype.ext
    ext t
    change (t ∈ extract n (assembled n s) i) ↔ t ∈ (s i).val
    rw [extract,mem_filter]
    exact ⟨fun ⟨ht,h⟩ => (chart_in_assembled hn s ht).mp h,fun h =>
      ⟨option_sub _ h,(chart_in_assembled hn s (option_sub _ h)).mpr h⟩⟩
  right_inv s := by
    apply Subtype.ext
    ext t
    rw [show t∈(⟨assembled n (fun i => ⟨extract n s.val i,extract_valid _ s.property i⟩),_⟩ :
      ↥(partials (boundary n) (frame n))).val ↔ _ from assembled_iff]
    constructor
    · rintro ⟨i,v,hv,rfl⟩
      exact (mem_filter.mp hv).2
    · intro ht
      have hb := (mem_partials.mp s.property).1 ht
      rw [boundary_as_charts n hn] at hb
      obtain ⟨i,_,v,hv,rfl⟩ := by simpa only [mem_biUnion,mem_image] using hb
      exact ⟨i,v,mem_filter.mpr ⟨hv,ht⟩,rfl⟩

end KnechtGeometry

namespace KnechtGeometry
variable [refWidth : FrameReference]
open OMA.S_oeis_a366704 KnechtCover Finset

def completeCorners (s : Configuration) : Prop := ∀ i : Fin 3, ∀ p ∈ frame refWidth.width,
  central p → p ∈ (s i).val.biUnion id

theorem central_pad {p : Point} (h : central p) : pad p := by
  unfold central corner at h
  unfold pad
  omega

theorem ink_iff {n : ℕ} (hn : 20 ≤ n) (s : Configuration) (i : Fin 3) {p : Point}
    (hp : p∈frame n) (hpad : pad (localView (Side n) p i)) :
    p ∈ (assembled n s).biUnion id ↔ localView (Side n) p i ∈ (s i).val.biUnion id := by
  have inv : chartCell n i (localView (Side n) p i)=p := reverse_view ..
  constructor
  · intro h
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp h
    obtain ⟨j,v,hv,rfl⟩ := assembled_iff.mp ht
    have p' : localView (Side n) p j ∈ v := by
      rw [←read_chart n j v]
      exact mem_image_of_mem _ pt
    have pad' := ((catalogue_iff hn).mp ((mem_partials.mp (s j).property).1 hv)).2.1 _ p'
    have same : i=j := by by_contra ne; exact pads_separate hn hp ne hpad pad'
    subst j
    exact mem_biUnion.mpr ⟨v,hv,p'⟩
  · intro h
    obtain ⟨v,hv,pt⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨chartTile n i v,assembled_iff.mpr ⟨i,v,hv,rfl⟩,inv ▸ (chart_mem_iff.mpr pt)⟩

private theorem in_zones {n p} (hf : p∈frame n) : p∈zones n ↔ ∃ i, Rgn n i p := by
  simp only [zones,mem_union,zone_iff,hf,true_and]
  constructor
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨i,h⟩
    fin_cases i
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

private theorem off_zones {n p} (hn : 20 ≤ n) (hp : p∈frame n) :
    p∉zones n ↔ ∃ i, Crn n i p := by
  rw [in_zones hp]
  obtain ⟨k,hk,uniq⟩ := frame_partition hn hp
  constructor
  · intro none
    fin_cases k
    · exact (none ⟨0,hk⟩).elim
    · exact (none ⟨1,hk⟩).elim
    · exact (none ⟨2,hk⟩).elim
    · exact ⟨0,hk⟩
    · exact ⟨1,hk⟩
    · exact ⟨2,hk⟩
  · rintro ⟨i,hi⟩ ⟨j,hj⟩
    have eq := congrArg (fun k : Fin 6 => k.val) ((uniq _ hi).trans (uniq _ hj).symm)
    change 3+i.val=j.val at eq
    omega

theorem fixed_guard {n : ℕ} (hn : 20 ≤ n) (s : Configuration) :
    (frame n \ (assembled n s).biUnion id ⊆ zones n) ↔ completeCorners s := by
  classical
  constructor
  · intro sub i p hp centralp
    let q := chartCell n i p
    have eq : localView (Side n) q i=p := (viewEquiv n i).apply_symm_apply _
    have pq : p∈frame n := (padded_frame refWidth.large hn (central_pad centralp)).mp hp
    have qf : q∈frame n := view_frame (opposite i) pq
    have c : central (localView (Side n) q i) := eq.symm ▸ centralp
    have off := (off_zones hn qf).mpr ⟨i,(view_central qf i).mpr c⟩
    have ink : q∈(assembled n s).biUnion id := by
      by_contra h
      exact off (sub (mem_sdiff.mpr ⟨qf,h⟩))
    exact eq ▸ ((ink_iff hn s i qf (central_pad c)).mp ink)
  · intro fixed p hp
    obtain ⟨hf,no⟩ := mem_sdiff.mp hp
    by_contra outside
    obtain ⟨i,ci⟩ := (off_zones hn hf).mp outside
    have c := (view_central hf i).mp ci
    have pad' := central_pad c
    have ref := (padded_frame hn refWidth.large pad').mp (view_frame i hf)
    exact no ((ink_iff hn s i hf pad').mpr (fixed i _ ref c))

noncomputable def residual (n : ℕ) (s : Configuration) := frame n \ (assembled n s).biUnion id
noncomputable def factor (n : ℕ) (s : Configuration) (i : Fin 3) :=
  (family (middle n i) (residual n s ∩ zone n i)).card

open scoped Classical in
theorem fixed_cut (n : ℕ) (hn : 20 ≤ n) : a n =
    ∑ s : Configuration, if completeCorners s then factor n s 0 * (factor n s 1 * factor n s 2) else 0 := by
  classical
  let F (u : Finset (Finset Point)) :=
    let R := frame n \ u.biUnion id
    if R⊆zones n then (family (middle n 0) (R∩zone n 0)).card *
      ((family (middle n 1) (R∩zone n 1)).card*(family (middle n 2) (R∩zone n 2)).card) else 0
  rw [cut_frame n hn]
  change (∑ u ∈ partials (boundary n) (frame n), F u)=_
  rw [←Finset.sum_attach]
  change (∑ u : ↥(partials (boundary n) (frame n)), F u.val)=_
  rw [←(choicesEquiv n hn).sum_comp (fun u => F u.val)]
  apply sum_congr rfl
  intro s _
  change F (assembled n s)=_
  simp only [F,fixed_guard hn,factor,residual]

end KnechtGeometry

namespace KnechtSphinx
def occ : List ℕ → ℕ
  | [] => 0
  | a::as => a ||| occ as

def line (a : ℕ) := 256*a
def flat : List (List ℕ) → List ℕ
  | [] => []
  | g::gs => g ++ (flat gs).map line

def desired : ℕ → ℕ → ℕ
  | 0,t => t
  | k+1,t => 255 + line (desired k t)

private theorem fold_occ (l : List ℕ) (s : ℕ) : l.foldl (· ||| ·) s = s ||| occ l := by
  induction l generalizing s with
  | nil => simp [occ]
  | cons a as ih => rw [List.foldl_cons,ih,occ,Nat.or_assoc]

private theorem div_or (a b : ℕ) : (a ||| b)/256=a/256 ||| b/256 :=
  Nat.or_div_two_pow (n:=8)
private theorem mod_or (a b : ℕ) : (a ||| b)%256=a%256 ||| b%256 :=
  Nat.or_mod_two_pow (n:=8)
private theorem div_and (a b : ℕ) : (a &&& b)/256=a/256 &&& b/256 :=
  Nat.and_div_two_pow (n:=8)
private theorem mod_and (a b : ℕ) : (a &&& b)%256=a%256 &&& b%256 :=
  Nat.and_mod_two_pow (n:=8)

private theorem line_div (b : ℕ) : line b / 256=b := by simp [line]
private theorem line_mod (b : ℕ) : line b % 256=0 := by simp [line]

private theorem dis_lift (a b : ℕ) : a &&& line b=0 ↔ a/256 &&& b=0 := by
  have ad := div_and a (line b)
  have am := mod_and a (line b)
  simp only [line_div,line_mod,Nat.and_zero] at ad am
  omega

private theorem occ_append (a b : List ℕ) : occ (a++b)=occ a ||| occ b := by
  induction a with
  | nil => simp [occ]
  | cons x xs ih => simp [occ,ih,Nat.or_assoc]

private theorem occ_map (a : List ℕ) : occ (a.map line)=line (occ a) := by
  have hh (a b : ℕ) : line (a ||| b) = line a ||| line b := by
    simpa only [line,Nat.shiftLeft_eq,Nat.mul_comm,show 2^8=256 by decide] using
      (Nat.shiftLeft_or_distrib (a:=a) (b:=b) (i:=8))
  induction a with
  | nil => simp [occ,line]
  | cons x xs ih => simp only [List.map_cons,occ,ih,hh]

private theorem free_occ (s b : ℕ) (g : List ℕ) :
    (s ||| occ g) &&& b=0 ↔ s &&& b=0 ∧ ∀ a∈g, a &&& b=0 := by
  induction g generalizing s with
  | nil => simp [occ]
  | cons a as ih => rw [occ,←Nat.or_assoc,ih,Nat.and_or_distrib_right,Nat.or_eq_zero_iff]; simp [and_assoc]

private theorem cover_step (a b c : ℕ) :
    a ||| line b=255+line c ↔ a%256=255 ∧ a/256 ||| b=c := by
  have ad := div_or a (line b)
  have am := mod_or a (line b)
  simp [line] at ad am ⊢
  omega

def packed (k s t : ℕ) (xs : List (List ℕ)) : Prop :=
  xs.length=k ∧ (∀ g∈xs, g.Sublist compactTiles) ∧
  (flat xs).Pairwise (fun a b => a &&& b=0) ∧ (∀ a∈flat xs, s &&& a=0) ∧
  (s ||| occ (flat xs)) = desired k t

theorem routes_iff_packed (k s t : ℕ) (xs : List (List ℕ)) :
    xs ∈ routes k s t ↔ packed k s t xs := by
  induction k generalizing s xs with
  | zero =>
    cases xs with
    | nil => by_cases h : s=t <;> simp [routes,packed,flat,occ,desired,h]
    | cons g gs => by_cases h : s=t <;> simp [routes,packed,h]
  | succ k ih =>
    cases xs with
    | nil => simp [packed,routes]
    | cons g gs =>
      rw [routes_cons]
      simp only [exit_iff,fold_occ,ih,packed,List.length_cons,Nat.succ.injEq,
        List.forall_mem_cons,flat,List.pairwise_append,List.pairwise_map,List.forall_mem_append,
        List.forall_mem_map,occ_append,occ_map,←Nat.or_assoc,desired,cover_step]
      simp only [dis_lift,line_div]
      constructor
      · rintro ⟨u,⟨sub,pair,free,full,rfl⟩,len,subs,ps,freeS,covered⟩
        have h := fun b hb => (free_occ s (line b) g).mp ((dis_lift ..).mpr (freeS b hb))
        exact ⟨len,⟨sub,subs⟩,⟨pair,ps,fun a ha b hb => (dis_lift ..).mp ((h b hb).2 a ha)⟩,
          ⟨free,fun b hb => (dis_lift ..).mp (h b hb).1⟩,full,covered⟩
      · rintro ⟨len,⟨sub,subs⟩,⟨pair,ps,mix⟩,⟨free,fr⟩,full,covered⟩
        refine ⟨_,⟨sub,pair,free,full,rfl⟩,len,subs,ps,?_,covered⟩
        intro b hb
        apply (dis_lift ..).mp
        exact (free_occ s (line b) g).mpr ⟨(dis_lift ..).mpr (fr b hb),fun a ha => (dis_lift ..).mpr (mix a ha b hb)⟩

end KnechtSphinx

namespace KnechtSphinx
open Finset

def codes : ℕ → Finset ℕ
  | 0 => ∅
  | k+1 => compactTiles.toFinset ∪ (codes k).image line
def wellRows (k : ℕ) (xs : List (List ℕ)) := xs.length=k ∧ ∀ g∈xs, g.Sublist compactTiles

set_option maxRecDepth 2000 in
theorem touches_col : ∀ a∈compactTiles, a%256≠0 := by decide +kernel
theorem opts_nodup : compactTiles.Nodup := by decide +kernel
theorem line_inj : Function.Injective line := by intro x y h; unfold line at h; omega
theorem base_ne_line {a : ℕ} (ha : a∈compactTiles) (b : ℕ) : a≠line b := by
  intro eq
  exact touches_col a ha (by simp [eq,line])

def unfoldRows : ℕ → Finset ℕ → List (List ℕ)
  | 0,_ => []
  | k+1,S => compactTiles.filter (fun a=>a∈S) :: unfoldRows k ((codes k).filter (fun b=>line b∈S))

theorem unfold_well (k : ℕ) (S : Finset ℕ) : wellRows k (unfoldRows k S) := by
  induction k generalizing S with
  | zero => simp [wellRows,unfoldRows]
  | succ k ih =>
    obtain ⟨len,sub⟩ := ih ((codes k).filter (fun b=>line b∈S))
    exact ⟨by simp [unfoldRows,len],List.forall_mem_cons.mpr ⟨List.filter_sublist,sub⟩⟩

theorem unfold_flat (k : ℕ) {S : Finset ℕ} (hs : S⊆codes k) : (flat (unfoldRows k S)).toFinset=S := by
  induction k generalizing S with
  | zero => exact (Finset.subset_empty.mp hs).symm
  | succ k ih =>
    have eq := ih (Finset.filter_subset (fun b=>line b∈S) (codes k))
    ext a
    simp only [unfoldRows,flat,List.mem_toFinset,List.mem_append,List.mem_filter,decide_eq_true_eq,List.mem_map]
    constructor
    · rintro (⟨_,h⟩|⟨b,hb,rfl⟩)
      · exact h
      · exact (mem_filter.mp (show b∈(codes k).filter (fun q=>line q∈S) from eq ▸ List.mem_toFinset.mpr hb)).2
    · intro ha
      rcases mem_union.mp (hs ha) with ho|hi
      · exact Or.inl ⟨List.mem_toFinset.mp ho,ha⟩
      · obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
        exact Or.inr ⟨b,List.mem_toFinset.mp (eq.symm ▸ mem_filter.mpr ⟨hb,ha⟩),rfl⟩

private theorem filter_sublist_mem {α : Type*} [DecidableEq α] {s l : List α}
    (h : s.Sublist l) (nl : l.Nodup) (P : α → Bool) (iff : ∀ a∈l, P a = true ↔ a∈s) :
    l.filter P=s := by
  induction h with
  | slnil => rfl
  | @cons s l a h ih =>
    have ns := List.nodup_cons.mp nl
    have ha : P a=false := by
      apply Bool.eq_false_iff.mpr
      exact fun q => ns.1 (h.subset ((iff a List.mem_cons_self).mp q))
    simp only [List.filter_cons,ha,Bool.false_eq_true,↓reduceIte]
    exact ih ns.2 (fun b hb => iff b (List.mem_cons_of_mem _ hb))
  | @cons_cons s l a h ih =>
    have ns := List.nodup_cons.mp nl
    have ha := (iff a List.mem_cons_self).mpr List.mem_cons_self
    simp only [List.filter_cons,ha,↓reduceIte,List.cons.injEq,true_and]
    apply ih ns.2
    intro b hb
    have ne : b≠a := by rintro rfl; exact ns.1 hb
    simpa [ne] using iff b (List.mem_cons_of_mem _ hb)

theorem class_flat {k xs} (h : wellRows k xs) : (flat xs).toFinset⊆codes k ∧
    (flat xs).Nodup ∧ unfoldRows k (flat xs).toFinset=xs := by
  induction xs generalizing k with
  | nil =>
    obtain ⟨rfl,_⟩ := h
    simp [flat,codes,unfoldRows]
  | cons g gs ih =>
    obtain ⟨rfl,sub⟩ := h
    obtain ⟨gsub,gssub⟩ := List.forall_mem_cons.mp sub
    obtain ⟨sc,nc,dc⟩ := ih (k:=gs.length) ⟨rfl,gssub⟩
    have none (a) (ha : a∈compactTiles) (b) : a≠line b := base_ne_line ha b
    have raw (a) (ha : a∈compactTiles) : a∈(flat (g::gs)).toFinset ↔ a∈g := by
      simp only [flat,List.mem_toFinset,List.mem_append,List.mem_map]
      exact ⟨fun x => x.resolve_right (fun ⟨b,_,eq⟩ => none a ha b eq.symm),Or.inl⟩
    have rest (a) : line a∈(flat (g::gs)).toFinset ↔ a∈flat gs := by
      simp only [flat,List.mem_toFinset,List.mem_append,List.mem_map]
      refine ⟨?_,fun h => Or.inr ⟨a,h,rfl⟩⟩
      rintro (h|⟨b,hb,eq⟩)
      · exact (none _ (gsub.subset h) a rfl).elim
      · exact line_inj eq ▸ hb
    refine ⟨?_,?_,?_⟩
    · intro a ha
      rcases List.mem_append.mp (List.mem_toFinset.mp ha) with h|h
      · exact mem_union_left _ (List.mem_toFinset.mpr (gsub.subset h))
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
        exact mem_union_right _ (mem_image_of_mem _ (sc (List.mem_toFinset.mpr hb)))
    · rw [flat,List.nodup_append]
      refine ⟨gsub.nodup opts_nodup,nc.map line_inj,?_⟩
      intro a ha b hb eq
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
      exact none a (gsub.subset ha) v eq
    · have b : (codes gs.length).filter (fun q=>line q∈(flat (g::gs)).toFinset)=(flat gs).toFinset := by
        ext q
        simp only [mem_filter,rest,List.mem_toFinset]
        exact ⟨And.right,fun h => ⟨sc (List.mem_toFinset.mpr h),h⟩⟩
      change _ :: unfoldRows gs.length _ = g::gs
      congr 1
      · exact filter_sublist_mem gsub opts_nodup _ (fun a ha => by simp only [decide_eq_true_eq]; exact raw a ha)
      · rwa [b]

end KnechtSphinx


namespace SphinxSeed
open Finset KnechtCover

def support (n : ℕ) : Finset ℕ := n.bitIndices.toFinset

@[simp] theorem mem_support {i n : ℕ} : i ∈ support n ↔ n.testBit i := by
  simp [support]

theorem support_inj : Function.Injective support := by
  intro a b h
  apply Nat.eq_of_testBit_eq
  intro i
  have eqv : i ∈ support a ↔ i ∈ support b := by rw [h]
  simpa using eqv

theorem subset_mask {t b : ℕ} : support t ⊆ support b ↔ b &&& t = t := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land]
    by_cases ht : t.testBit i
    · have hb := mem_support.mp (h (mem_support.mpr ht))
      simp [hb,ht]
    · simp_all
  · intro h i hi
    have he := congrArg (fun n : ℕ => n.testBit i) h
    simp only [Nat.testBit_land] at he
    have ht := mem_support.mp hi
    simp [ht] at he
    exact mem_support.mpr he

theorem erase_mask {t b : ℕ} (h : b &&& t = t) : support (b ^^^ t) = support b \ support t := by
  ext i
  simp only [mem_support, Nat.testBit_xor, mem_sdiff]
  have imp : t.testBit i → b.testBit i := fun hi =>
    mem_support.mp (subset_mask.mpr h (mem_support.mpr hi))
  cases h₁ : b.testBit i <;> cases h₂ : t.testBit i <;> simp_all

def maskCount (A : Finset ℕ) (b : ℕ) : ℕ := (family (A.image support) (support b)).card

theorem mask_empty (A : Finset ℕ) (ha : 0 ∉ A) : maskCount A 0 = 1 := by
  have hz : support 0 = ∅ := by ext i; simp
  have hf : family (A.image support) ∅ = {∅} := by
    ext s
    rw [mem_singleton, mem_family]
    constructor
    · rintro ⟨hs,hb,_⟩
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨a,haa,rfl⟩ := mem_image.mp (hs ht)
      have h := subset_biUnion_of_mem (s:=s) id ht
      rw [hb] at h
      exact ha ((support_inj ((subset_empty.mp h).trans hz.symm)) ▸ haa)
    · rintro rfl; simp
  simp [maskCount,hz,hf]

theorem mask_step (A : Finset ℕ) {b i : ℕ} (hi : b.testBit i)
    (rows : List ℕ) (hn : rows.Nodup)
    (hc : ∀ t, (t ∈ rows ∧ b &&& t = t) ↔ (t ∈ A ∧ t.testBit i ∧ b &&& t=t)) :
    maskCount A b = ((rows.filter (fun t => b &&& t == t)).map fun t => maskCount A (b ^^^ t)).sum := by
  let chosen := rows.filter (fun t => b &&& t == t)
  have he : ((A.image support).filter (fun t => i ∈ t ∧ t ⊆ support b)) =
      chosen.toFinset.image support := by
    ext t
    simp only [mem_filter,mem_image,List.mem_toFinset]
    constructor
    · rintro ⟨⟨q,hq,rfl⟩,hip,hsub⟩
      have hh := (hc q).mpr ⟨hq,mem_support.mp hip,subset_mask.mp hsub⟩
      exact ⟨q, List.mem_filter.mpr ⟨hh.1, by simpa using hh.2⟩,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨hm,ha⟩ := List.mem_filter.mp hq
      have hh := (hc q).mp ⟨hm, by simpa using ha⟩
      exact ⟨⟨q,hh.1,rfl⟩,mem_support.mpr hh.2.1,subset_mask.mpr hh.2.2⟩
  change (family _ _).card = _
  rw [count_first _ _ i (mem_support.mpr hi),he,sum_image support_inj.injOn]
  rw [← List.sum_toFinset _ (hn.filter _)]
  apply sum_congr rfl
  intro t ht
  have hh := (List.mem_filter.mp (List.mem_toFinset.mp ht)).2
  rw [maskCount,erase_mask (by simpa using hh)]
end SphinxSeed

namespace SphinxSeed
open Finset KnechtCover
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem family_image (f : α ↪ β) (A : Finset (Finset α)) (B : Finset α) :
    (family (A.image (Finset.map f)) (B.map f)).card = (family A B).card := by
  have hi : Function.Injective (Finset.map f) := Finset.map_injective f
  let F (S : Finset (Finset α)) := S.image (Finset.map f)
  have hb (S : Finset (Finset α)) : (F S).biUnion id = (S.biUnion id).map f := by
    ext p
    simp only [F, mem_biUnion,mem_image, id_eq,mem_map]
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,hp⟩
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hp
      exact ⟨v,⟨u,hu,hv⟩,rfl⟩
    · rintro ⟨v,⟨u,hu,hv⟩,rfl⟩
      exact ⟨u.map f,⟨u,hu,rfl⟩,mem_map.mpr ⟨v,hv,rfl⟩⟩
  have mem_iff (S : Finset (Finset α)) :
      F S ∈ family (A.image (Finset.map f)) (B.map f) ↔ S ∈ family A B := by
    rw [mem_family, mem_family, hb]
    constructor
    · rintro ⟨sub,eq,dis⟩
      refine ⟨fun t ht => ?_, hi eq, ?_⟩
      · obtain ⟨u,hu,he⟩ := mem_image.mp (sub (mem_image_of_mem _ ht))
        exact hi he ▸ hu
      · intro t ht u hu ne
        have dd := dis _ (mem_image_of_mem _ ht) _ (mem_image_of_mem _ hu) (hi.ne ne)
        exact (Finset.disjoint_map f).mp dd
    · rintro ⟨sub,eq,dis⟩
      refine ⟨image_mono _ sub, congrArg _ eq, ?_⟩
      rintro _ hh _ hj ne
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hh
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
      exact (Finset.disjoint_map f).mpr (dis t ht u hu (fun h => ne (congrArg _ h)))
  have hset : family (A.image (Finset.map f)) (B.map f) = (family A B).image F := by
    ext U
    constructor
    · intro hU
      let T := A.filter fun t => t.map f ∈ U
      have he : F T = U := by
        ext v
        constructor
        · rintro hv
          obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
          exact (mem_filter.mp ht).2
        · intro hv
          obtain ⟨q,hq,rfl⟩ := mem_image.mp ((mem_family.mp hU).1 hv)
          exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,hv⟩,rfl⟩
      exact mem_image.mpr ⟨T,(mem_iff T).mp (he ▸ hU),he⟩
    · rintro h
      obtain ⟨T,hT,rfl⟩ := mem_image.mp h
      exact (mem_iff _).mpr hT
  rw [hset,card_image_of_injective]
  exact Finset.image_injective hi

def encode (s : Finset ℕ) := ∑ i ∈ s, 2^i

theorem support_encode (s : Finset ℕ) : support (encode s) = s := by
  exact Finset.equivBitIndices.apply_symm_apply s

theorem source_mask (f : OMA.S_oeis_a366704.Point ↪ ℕ) (n : ℕ) :
    OMA.S_oeis_a366704.a n =
      maskCount ((placements n).image (fun t => encode (t.map f))) (encode ((OMA.S_oeis_a366704.frame n).map f)) := by
  rw [source_count,maskCount,support_encode,Finset.image_image]
  simp only [Function.comp_def,support_encode]
  exact (family_image f _ _).symm
end SphinxSeed

namespace KnechtSphinx
open SphinxSeed KnechtCover Finset

theorem support_or (x y : ℕ) : support (x ||| y)=support x ∪ support y := by
  ext i
  simp [Nat.testBit_or]

theorem support_and (x y : ℕ) : support (x &&& y)=support x ∩ support y := by
  ext i
  simp [Nat.testBit_and]

theorem physically_disjoint (x y : ℕ) : x &&& y=0 ↔ Disjoint (support x) (support y) := by
  rw [←support_inj.eq_iff,support_and,Finset.disjoint_iff_inter_eq_empty]
  have z : support 0=∅ := by ext i; simp
  rw [z]

theorem support_occ (xs : List ℕ) : support (occ xs)=xs.toFinset.biUnion support := by
  induction xs with
  | nil => ext i; simp [occ]
  | cons x xs ih => simp [occ,support_or,ih]

theorem list_disjoint {xs : List ℕ} (hn : xs.Nodup) :
    xs.Pairwise (fun x y => x &&& y=0) ↔
    ∀ x∈xs, ∀ y∈xs, x≠y → Disjoint (support x) (support y) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.pairwise_cons,ih (List.nodup_cons.mp hn).2]
    constructor
    · rintro ⟨h,hh⟩ x hx y hy ne
      rcases List.mem_cons.mp hx with rfl|xs <;> rcases List.mem_cons.mp hy with rfl|ys
      · exact (ne rfl).elim
      · exact (physically_disjoint ..).mp (h y ys)
      · exact ((physically_disjoint ..).mp (h x xs)).symm
      · exact hh x xs y ys ne
    · intro ed
      refine ⟨fun y hy => (physically_disjoint ..).mpr (ed _ List.mem_cons_self y (List.mem_cons_of_mem _ hy) ?_),
        fun x hx y hy => ed x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
      rintro rfl
      exact (List.nodup_cons.mp hn).1 hy

def targetCells (k s t : ℕ) := support (desired k t) \ support s

theorem route_family {k s t : ℕ} (fits : support s⊆support (desired k t)) {xs : List (List ℕ)}
    (h : wellRows k xs) :
    xs∈routes k s t ↔ (flat xs).toFinset.image support ∈ family ((codes k).image support) (targetCells k s t) := by
  have facts := class_flat h
  have pool := Finset.image_mono support facts.1
  have nodup := facts.2.1
  have dis {P : Finset ℕ} :
      (∀ x∈P, ∀ y∈P, x≠y → Disjoint (support x) (support y)) ↔
      ∀ x∈P.image support, ∀ y∈P.image support, x≠y → Disjoint x y := by
    constructor
    · rintro hh a ha b hb ne
      obtain ⟨x,xa,rfl⟩ := mem_image.mp ha
      obtain ⟨y,yb,rfl⟩ := mem_image.mp hb
      exact hh x xa y yb (fun h => ne (h ▸ rfl))
    · intro hh x hx y hy ne
      exact hh _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) (support_inj.ne ne)
  have bi : ((flat xs).toFinset.image support).biUnion id = support (occ (flat xs)) := by
    ext i; simp [support_occ,mem_biUnion]
  rw [routes_iff_packed,packed,mem_family,bi,list_disjoint nodup,←dis]
  simp only [List.mem_toFinset,h.1,pool,true_and]
  constructor
  · rintro ⟨_,dj,fr,paint⟩
    refine ⟨?_,dj⟩
    have union := congrArg support paint
    rw [support_or] at union
    ext i
    rw [targetCells,mem_sdiff,←union,mem_union]
    constructor
    · intro hi
      refine ⟨Or.inr hi,?_⟩
      rw [support_occ] at hi
      obtain ⟨a,ha,ia⟩ := mem_biUnion.mp hi
      exact fun ins => Finset.disjoint_left.mp ((physically_disjoint ..).mp (fr _ (List.mem_toFinset.mp ha))) ins ia
    · exact fun h => h.1.resolve_left h.2
  · rintro ⟨area,dj⟩
    refine ⟨h.2,dj,?_,?_⟩
    · intro a ha
      apply (physically_disjoint ..).mpr
      apply Finset.disjoint_left.mpr
      intro i ins ina
      have ink : i∈support (occ (flat xs)) := by rw [support_occ]; exact mem_biUnion.mpr ⟨a,List.mem_toFinset.mpr ha,ina⟩
      exact (mem_sdiff.mp (area ▸ ink)).2 ins
    · apply support_inj
      rw [support_or,area,targetCells,union_sdiff_of_subset fits]


theorem routes_count (k s t : ℕ) (fit : support s ⊆ support (desired k t)) :
    (routes k s t).card=(family ((codes k).image support) (targetCells k s t)).card := by
  have valid (xs) (hx : xs∈routes k s t) : wellRows k xs :=
    ⟨((routes_iff_packed ..).mp hx).1,((routes_iff_packed ..).mp hx).2.1⟩
  apply Finset.card_bij (fun xs _ => (flat xs).toFinset.image support)
  · intro xs hx
    exact (route_family fit (valid _ hx)).mp hx
  · intro xs hx ys hy eq
    have eq' := Finset.image_injective support_inj eq
    have same := congrArg (unfoldRows k) eq'
    simpa only [(class_flat (valid _ hx)).2.2,(class_flat (valid _ hy)).2.2] using same
  · intro cover hc
    let S := (codes k).filter (fun a => support a∈cover)
    have sub : S⊆codes k := filter_subset ..
    have img : S.image support = cover := by
      ext a
      constructor
      · intro h
        obtain ⟨b,hb,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hb).2
      · intro h
        obtain ⟨b,hb,rfl⟩ := mem_image.mp ((mem_family.mp hc).1 h)
        exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,h⟩,rfl⟩
    refine ⟨unfoldRows k S,?_,?_⟩
    · apply (route_family fit (unfold_well ..)).mpr
      rwa [unfold_flat k sub,img]
    · rw [unfold_flat k sub,img]

theorem physical_covers (k : ℕ) (s t : State) (fit : support (mask s) ⊆ support (desired k (mask t))) :
    ((family ((codes k).image support) (targetCells k (mask s) (mask t))).card : ℤ) =
    physicalWalk k (mask s) (mask t) := by
  rw [←routes_count k _ _ fit,route_walk]

end KnechtSphinx

namespace KnechtGeometry
variable [refWidth : FrameReference]
open OMA.S_oeis_a366704 KnechtCover KnechtSphinx SphinxSeed Finset

def shiftP (d : ℤ) (p : Point) : Point := (p.1+3*d,p.2)
def shiftT (d : ℤ) (t : Finset Point) := t.image (shiftP d)
def rawCell (i : ℕ) : Point :=
  (3*((i/8:ℕ):ℤ)+((i:ℤ)%2+1),3*(((i:ℤ)%8)/2)+((i:ℤ)%2+1))
def unpack (m : ℕ) := (support m).image rawCell
def stock := compactTiles.toFinset.image unpack

theorem rawCell_inj : Function.Injective rawCell := by
  intro a b eq
  have ex := congrArg Prod.fst eq
  have ey := congrArg Prod.snd eq
  dsimp [rawCell] at ex ey
  omega

theorem shift_combine (d f : ℤ) (t : Finset Point) : shiftT d (shiftT f t)=shiftT (d+f) t := by
  simp only [shiftT,image_image]
  apply image_congr; intro p _; apply Prod.ext <;> dsimp [shiftP]; ring

theorem shift_zero (t : Finset Point) : shiftT 0 t=t := by
  have h : shiftP 0 = id := by funext p; simp [shiftP]
  simp [shiftT,h]
theorem shift_inj (d : ℤ) : Function.Injective (shiftP d) := by rintro ⟨a,b⟩ ⟨c,f⟩ e; simpa [shiftP] using e

theorem shift_pose (d : ℤ) (g : Pose) (b : Point) :
    shiftT d (tile g b)=tile g (b.1+d,b.2) := by
  simp only [tile,shiftT,image_image]
  apply image_congr; intro p _; apply Prod.ext <;> dsimp [move,shiftP]; ring

def baseSize (t : Finset Point) : Prop :=
  (∀ p∈t, 0≤p.1 ∧ p.1<9 ∧ 0≤p.2 ∧ p.2<12) ∧ ∃ p∈t, p.1<3
instance (t : Finset Point) : Decidable (baseSize t) := inferInstanceAs (Decidable (_∧_))

private theorem anchor_small : ∀ g : Pose, |(orient g (1,1)).1|≤2 ∧ |(orient g (1,1)).2|≤2 := by decide +kernel

set_option maxRecDepth 3000 in
private theorem stock_table :
    (∀ g : Pose, ∀ i : Fin 4, ∀ j : Fin 5, baseSize (tile g (i.val,j.val)) → tile g (i.val,j.val)∈stock) ∧
    (∀ t∈stock, baseSize t ∧ ∃ g : Pose, ∃ i : Fin 4, ∃ j : Fin 5, t=tile g (i.val,j.val)) := by decide +kernel

theorem stock_spec (t : Finset Point) : t∈stock ↔ baseSize t ∧ ∃ g d, t=tile g d := by
  constructor
  · intro ht
    obtain ⟨size,g,i,j,eq⟩ := stock_table.2 t ht
    exact ⟨size,g,_,eq⟩
  · rintro ⟨size,g,⟨x,y⟩,rfl⟩
    obtain ⟨a,b,c,d⟩ := size.1 _ (anchor_mem g (x,y))
    obtain ⟨hx,hy⟩ := anchor_small g
    dsimp [move] at a b c d
    rw [abs_le] at hx hy
    let i : Fin 4 := ⟨x.toNat,by omega⟩
    let j : Fin 5 := ⟨y.toNat,by omega⟩
    have ix : (i.val:ℤ)=x := Int.toNat_of_nonneg (by omega)
    have jy : (j.val:ℤ)=y := Int.toNat_of_nonneg (by omega)
    rw [←ix,←jy] at size ⊢
    exact stock_table.1 g i j size

theorem support_line (m : ℕ) : support (line m) = (support m).image (·+8) := by
  ext i
  simp only [mem_support,mem_image]
  change (2^8*m).testBit i = true ↔ _
  rw [Nat.testBit_two_pow_mul]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨le,h⟩
    exact ⟨i-8,h,by omega⟩
  · rintro ⟨a,h,rfl⟩
    exact ⟨by omega,by simpa using h⟩

theorem unpack_line (m : ℕ) : unpack (line m)=shiftT 1 (unpack m) := by
  simp only [unpack,support_line,shiftT,image_image]
  apply image_congr
  intro i _
  apply Prod.ext <;> dsimp [rawCell,shiftP] <;> omega

theorem codes_catalog (k : ℕ) : (codes k).image unpack =
    (range k).biUnion (fun c => stock.image (shiftT (c:ℤ))) := by
  ext t
  induction k generalizing t with
  | zero => simp [codes]
  | succ k ih =>
    have step : (codes (k+1)).image unpack = stock ∪ ((codes k).image unpack).image (shiftT 1) := by
      simp only [codes,image_union,image_image,stock]
      apply congrArg _
      apply image_congr; intro x _; exact unpack_line x
    rw [step,mem_union]
    simp only [mem_image,mem_biUnion,mem_range]
    constructor
    · rintro (hs|⟨v,hv,rfl⟩)
      · exact ⟨0,by omega,t,hs,by simp [shift_zero]⟩
      · obtain ⟨c,hc,s,hs,rfl⟩ := by simpa only [mem_biUnion,mem_range,mem_image] using (ih v).mp (mem_image.mpr hv)
        exact ⟨c+1,by omega,s,hs,by rw [shift_combine]; simp [add_comm]⟩
    · rintro ⟨_|c,hc,s,hs,rfl⟩
      · exact Or.inl (by simpa [shift_zero] using hs)
      · refine Or.inr ⟨shiftT (c:ℤ) s,mem_image.mp ((ih _).mpr (mem_biUnion.mpr ⟨c,mem_range.mpr (by omega),mem_image_of_mem _ hs⟩)),?_⟩
        rw [shift_combine]; simp [add_comm]

end KnechtGeometry

namespace KnechtGeometry
variable [refWidth : FrameReference]
open KnechtSphinx KnechtCover SphinxSeed OMA.S_oeis_a366704 Finset

theorem rectangle (n : ℕ) (p : Point) : p∈zone n 0 ↔
     0 ≤ p.2 ∧ p.2<12 ∧ 36≤p.1 ∧ p.1<3*(n:ℤ) ∧ p.1%3=p.2%3 ∧ p.1%3≠0 := by
  rw [zone_iff,mem_frame_iff]
  change _ ∧ straight (Side n) (U p) (V p) ↔ _
  dsimp [straight,Side,U,V]
  omega

private theorem valid_phase : ∀ g : Pose, ∀ p∈sphinx,
    (orient g p).1%3=(orient g p).2%3 ∧ (orient g p).1%3≠0 := by decide +kernel

theorem tile_phase {g d p} (hp : p∈tile g d) : p.1%3=p.2%3 ∧ p.1%3≠0 := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  obtain ⟨a,b⟩ := valid_phase g q hq
  dsimp [move]; omega

theorem middle_stock (n : ℕ) (hn : 20 ≤ n) : middle n 0 =
    (range (n-14)).biUnion (fun c => stock.image (shiftT ((c:ℤ)+12))) := by
  classical
  ext t
  simp only [mem_biUnion,mem_range,mem_image]
  constructor
  · intro ht
    obtain ⟨place,sub,p,hp,low⟩ := mem_filter.mp ht
    obtain ⟨_,g,d,rfl⟩ := (mem_placements_iff ..).mp place
    let cols := (tile g d).image U
    have ex : cols.Nonempty := ⟨U p,mem_image_of_mem _ hp⟩
    let m := cols.min' ex
    have mem : m∈cols := min'_mem .. 
    obtain ⟨q,hq,eq⟩ := mem_image.mp mem
    have lt (v) (hv : v∈tile g d) : m≤U v := min'_le _ _ (mem_image_of_mem U hv)
    have qcoord := (rectangle ..).mp (sub hq)
    have mlow : 12 ≤ m := by rw [←eq]; dsimp [U]; omega
    have mhigh := lt p hp
    change U p < (n:ℤ)+12-14 at low
    let c := (m-12).toNat
    have cm : (c:ℤ)+12=m := by dsimp [c]; omega
    refine ⟨c,by omega,shiftT (-m) (tile g d),?_,by rw [cm,shift_combine,add_neg_cancel,shift_zero]⟩
    apply (stock_spec _).mpr
    refine ⟨⟨?_,?_⟩,g,_,shift_pose ..⟩
    · intro r hr
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hr
      have rect := (rectangle ..).mp (sub hv)
      have hmin := lt v hv
      obtain ⟨span,_,_⟩ := tile_spans hv hq (Side n)
      rw [abs_le,eq] at span
      dsimp [shiftP,U] at hmin span ⊢
      omega
    · exact ⟨_,mem_image_of_mem _ hq,by dsimp [shiftP]; dsimp [U] at eq; omega⟩
  · rintro ⟨c,hc,s,hs,rfl⟩
    obtain ⟨size,g,d,rfl⟩ := (stock_spec _).mp hs
    let b := (c:ℤ)+12
    have all (p) (hp : p∈shiftT b (tile g d)) : p∈zone n 0 := by
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
      obtain ⟨x,xx,y,yy⟩ := size.1 v hv
      obtain ⟨eq,ne⟩ := tile_phase hv
      apply (rectangle ..).mpr
      dsimp [shiftP,b]
      omega
    apply mem_filter.mpr
    refine ⟨(mem_placements_iff ..).mpr ⟨fun p hp => (zone_iff.mp (all p hp)).1,g,_,shift_pose ..⟩,
      fun p hp => all p hp,?_⟩
    obtain ⟨p,hp,small⟩ := size.2
    have ps := size.1 p hp
    refine ⟨shiftP b p,mem_image_of_mem _ hp,?_⟩
    change (p.1+3*b)/3 < (n:ℤ)+12-14
    dsimp [b]
    omega

end KnechtGeometry

namespace KnechtGeometry
variable [refWidth : FrameReference]
open KnechtSphinx KnechtCover OMA.S_oeis_a366704 SphinxSeed Finset

def localPlot (x : ℕ) := shiftP 12 (rawCell x)
def chartPlot (n : ℕ) (i : Fin 3) : ℕ ↪ Point where
  toFun x := chartCell n i (localPlot x)
  inj' := (chartCell_inj n i).comp ((shift_inj 12).comp rawCell_inj)

theorem view_side {n p} (i : Fin 3) :
    Rgn n i p ↔ straight (Side n) (U (localView (Side n) p i)) (V (localView (Side n) p i)) := by
  change region (Side n) (U p) (V p) (W (Side n) p) (Phase p) ⟨i.val,by omega⟩ ↔ _
  fin_cases i <;> simp [region,localView,U,V,W,rotate]

theorem view_long (n : ℕ) (p : Point) (i : Fin 3) :
    longitudinal n p i = U (localView (Side n) p i) := by
  fin_cases i <;> rfl

theorem in_chart_zone {n i p} : chartCell n i p∈zone n i ↔ p∈zone n 0 := by
  rw [zone_iff,zone_iff,view_side,view_side]
  change _ ∧ straight (Side n) (U ((viewEquiv n i) ((viewEquiv n i).symm p))) (V ((viewEquiv n i) ((viewEquiv n i).symm p))) ↔ p∈frame n ∧ straight (Side n) (U p) (V p)
  rw [Equiv.apply_symm_apply]
  refine and_congr_left' ⟨fun h => ?_,view_frame (opposite i)⟩
  have h' := view_frame i h
  change (viewEquiv n i) ((viewEquiv n i).symm p) ∈ frame n at h'
  rwa [Equiv.apply_symm_apply] at h'

theorem middle_interchange (n : ℕ) (i : Fin 3) (t : Finset Point) :
    chartTile n i t∈middle n i ↔ t∈middle n 0 := by
  classical
  simp only [middle,mem_filter,chartTile,view_membership]
  congr! 1
  constructor
  · rintro ⟨sub,p,hp,hl⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    refine ⟨fun x hx => in_chart_zone.mp (sub ((chart_mem_iff.mpr hx):chartCell n i x ∈ _)),v,hv,?_⟩
    rw [view_long] at hl
    change U ((viewEquiv n i) ((viewEquiv n i).symm v)) < _ at hl
    rwa [Equiv.apply_symm_apply] at hl
  · rintro ⟨sub,p,hp,hl⟩
    refine ⟨?_,chartCell n i p,chart_mem_iff.mpr hp,?_⟩
    · intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact in_chart_zone.mpr (sub hx)
    · rw [view_long]
      change U ((viewEquiv n i) ((viewEquiv n i).symm p))<_
      rw [Equiv.apply_symm_apply]; exact hl

theorem middle_chart (n : ℕ) (i : Fin 3) : middle n i = (middle n 0).image (chartTile n i) := by
  ext t
  constructor
  · intro ht
    have eq : chartTile n i (readTile n i t)=t := tile_recover ..
    exact mem_image.mpr ⟨_,(middle_interchange ..).mp (eq.symm ▸ ht), eq⟩
  · intro ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    exact (middle_interchange ..).mpr hv

theorem plot_catalog {n : ℕ} (hn : 20 ≤ n) (i : Fin 3) :
    ((codes (n-14)).image support).image (Finset.map (chartPlot n i))=middle n i := by
  rw [middle_chart n i,middle_stock n hn]
  have shift : (fun s => (s.image support).image (Finset.map (chartPlot n i))) =
      fun s : Finset ℕ => ((s.image unpack).image (shiftT 12)).image (chartTile n i) := by
    funext s
    simp only [image_image]
    apply image_congr
    intro v _
    change (support v).map (chartPlot n i) = chartTile n i (shiftT 12 (unpack v))
    simp only [Finset.map_eq_image,shiftT,chartTile,readTile,unpack,image_image]
    rfl
  rw [congrFun shift (codes (n-14)),codes_catalog]
  apply congrArg (image (chartTile n i))
  ext t
  simp only [mem_image,mem_biUnion,mem_range]
  constructor
  · rintro ⟨v,⟨c,hc,s,hs,rfl⟩,rfl⟩
    exact ⟨c,hc,s,hs,by rw [shift_combine,add_comm]⟩
  · rintro ⟨c,hc,s,hs,rfl⟩
    exact ⟨_,⟨c,hc,s,hs,rfl⟩,by rw [shift_combine,add_comm]⟩

end KnechtGeometry

namespace KnechtGeometry
variable [refWidth : FrameReference]
open KnechtSphinx KnechtCover OMA.S_oeis_a366704 SphinxSeed Finset

def rightPoint (x : ℕ) : Point := ((rawCell x).2,42-(rawCell x).1-(rawCell x).2)
def inPort (c : OptionChoice) : Finset ℕ := (range 16).filter fun j => localPlot j ∈ c.val.biUnion id
def outPort (c : OptionChoice) : Finset ℕ := (range 16).filter fun j => rightPoint j ∉ c.val.biUnion id

theorem plot_mem (n : ℕ) (i : Fin 3) (x : ℕ) : chartPlot n i x∈zone n i ↔ x<8*(n-12) := by
  change chartCell n i _∈zone n i ↔ _
  rw [in_chart_zone,rectangle]
  dsimp [localPlot,shiftP,rawCell]
  omega

theorem plot_zone (n : ℕ) (hn : 20 ≤ n) (i : Fin 3) :
    (range (8*(n-12))).map (chartPlot n i)=zone n i := by
  ext p
  constructor
  · intro hp
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hp
    exact (plot_mem ..).mpr (mem_range.mp hx)
  · intro hp
    let q := localView (Side n) p i
    have ep : chartCell n i q=p := reverse_view ..
    have qz : q∈zone n 0 := in_chart_zone.mp (ep.symm ▸ hp)
    obtain ⟨hf,hr⟩ := zone_iff.mp qz
    obtain ⟨⟨c,b⟩,eq⟩ := (stripEquiv n hn).surjective ⟨q,hf,hr⟩
    have val := congrArg Subtype.val eq
    change stripPoint c.val b.val=q at val
    let x := 8*c.val+b.val
    have eqx : localPlot x=stripPoint c.val b.val := by
      apply Prod.ext <;> dsimp [localPlot,rawCell,shiftP,stripPoint,x] <;> omega
    exact mem_map.mpr ⟨x,mem_range.mpr (by dsimp [x]; omega),by change chartCell n i (localPlot x)=_; rw [eqx,val,ep]⟩

theorem view_here (n : ℕ) (i : Fin 3) (x : ℕ) :
    localView (Side n) (chartPlot n i x) i=localPlot x := (viewEquiv n i).apply_symm_apply _

theorem view_next (n : ℕ) (i : Fin 3) (x : ℕ) :
    localView (Side n) (chartPlot n i x) (next i)=rotate (Side n) (localPlot x) := by
  fin_cases i <;> apply Prod.ext <;> simp [chartPlot,chartCell,opposite,next,localView,rotate]
  ring

theorem view_prev (n : ℕ) (i : Fin 3) (x : ℕ) :
    localView (Side n) (chartPlot n i x) (prev i)=rotate (Side n) (rotate (Side n) (localPlot x)) := by
  fin_cases i <;> apply Prod.ext <;> simp [chartPlot,chartCell,opposite,prev,localView,rotate]

theorem right_local {n x : ℕ} (hn : 20 ≤ n) (hx : 8*(n-14)≤x) :
    rotate (Side n) (localPlot x) = rightPoint (x-8*(n-14)) := by
  apply Prod.ext <;> dsimp [rotate,localPlot,Side,rightPoint,rawCell,shiftP] <;> omega

theorem port_pads {n x : ℕ} (hn : 20 ≤ n) (hx : x<8*(n-12)) (i : Fin 3) :
    (pad (localView (Side n) (chartPlot n i x) i) ↔ x<16) ∧
    (pad (localView (Side n) (chartPlot n i x) (next i)) ↔ 8*(n-14)≤x) ∧
    ¬pad (localView (Side n) (chartPlot n i x) (prev i)) := by
  rw [view_here,view_next,view_prev]
  let col := x/8
  let bit : Fin 8 := ⟨x%8,by omega⟩
  have rep : x=8*col+bit.val := by dsimp [bit,col]; omega
  generalize col=cc at rep
  generalize bit=bb at rep
  clear_value bit col
  rw [rep] at hx ⊢
  fin_cases bb <;> dsimp [pad,U,V,Phase,rotate,Side,rawCell,shiftP,localPlot] <;> omega

theorem either_side (i j : Fin 3) : j=i ∨ j=next i ∨ j=prev i := by
  fin_cases i <;> fin_cases j <;> decide

theorem strip_ink {n x : ℕ} (hn : 20 ≤ n) (hx : x<8*(n-12)) (s : Configuration) (i : Fin 3) :
    chartPlot n i x ∈ (assembled n s).biUnion id ↔
      x∈inPort (s i) ∨ (8*(n-14)≤x ∧ x-8*(n-14)∉outPort (s (next i))) := by
  classical
  have hf := (zone_iff.mp ((plot_mem n i x).mpr hx)).1
  obtain ⟨left,right,prevN⟩ := port_pads hn hx i
  by_cases lx : x<16
  · have out : ¬8*(n-14)≤x := by omega
    simp only [out,false_and,or_false,inPort,mem_filter,mem_range,lx,true_and]
    rw [ink_iff hn s i hf (left.mpr lx),view_here]
  · by_cases rx : 8*(n-14)≤x
    · have short : x-8*(n-14)<16 := by omega
      simp only [inPort,outPort,mem_filter,mem_range,lx,false_and,false_or,rx,true_and,short,not_not]
      rw [ink_iff hn s (next i) hf (right.mpr rx),view_next,right_local hn rx]
    · simp only [inPort,mem_filter,mem_range,lx,false_and,rx,or_self]
      apply iff_false_intro
      intro mem
      obtain ⟨t,ht,pt⟩ := mem_biUnion.mp mem
      obtain ⟨j,v,hv,rfl⟩ := assembled_iff.mp ht
      have here : localView (Side n) (chartPlot n i x) j ∈ v := by rw [←read_chart n j v]; exact mem_image_of_mem _ pt
      have hpad := ((catalogue_iff hn).mp ((mem_partials.mp (s j).property).1 hv)).2.1 _ here
      rcases either_side i j with rfl|rfl|rfl
      · exact lx (left.mp hpad)
      · exact rx (right.mp hpad)
      · exact prevN hpad

end KnechtGeometry

namespace KnechtGeometry
variable [refWidth : FrameReference]
open KnechtSphinx KnechtCover OMA.S_oeis_a366704 SphinxSeed Finset

def crossCode (m : ℕ) := shiftT 10 (unpack m)
def across (t : Finset Point) : Prop := (∀ p∈t, 30≤p.1 ∧ p.1<48 ∧ 0≤p.2 ∧ p.2<12) ∧
    (∃ p∈t, p.1<36) ∧ ∃ p∈t, 36≤p.1
instance (t : Finset Point) : Decidable (across t) := inferInstanceAs (Decidable (_∧_))

private theorem offsets : ∀ g : Pose, |(orient g (1,1)).1|≤2 ∧ |(orient g (1,1)).2|≤2 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem port_table : ∀ g : Pose, ∀ a : Fin 8, ∀ b : Fin 5,
    let t := tile g (a.val+9,b.val)
    across t → t∈incomingTiles.toFinset.image crossCode := by decide +kernel

theorem entry_code {t : Finset Point} (ht : t∈catalogue) {x : ℕ} (hx : x<16) (hit : localPlot x∈t) :
    ∃ m ∈ incomingTiles, crossCode m=t := by
  obtain ⟨placement,rule⟩ := (catalogue_iff (n:=refWidth.width) refWidth.large).mp ht
  have width_large := refWidth.large
  have st : straight (Side refWidth.width) (U (localPlot x)) (V (localPlot x)) := by dsimp [straight,Side,U,V,localPlot,shiftP,rawCell]; omega
  have xr : 36≤(localPlot x).1 ∧ (localPlot x).1<42 := by dsimp [localPlot,shiftP,rawCell]; omega
  have ac : across t := by
    obtain ⟨sub,g,d,te⟩ := (mem_placements_iff ..).mp placement
    refine ⟨?_,?_,⟨_,hit,xr.1⟩⟩
    · intro p hp
      have z := (mem_frame_iff ..).mp (sub hp)
      have nv := (neighbors_one_side placement hit hp st).1
      have span := (tile_spans (te ▸ hp) (te ▸ hit) (Side refWidth.width)).1
      rw [abs_le] at span
      dsimp [U,V] at span nv
      omega
    · obtain ⟨p,hp,cen⟩ | tail := rule.2
      · exact ⟨p,hp,by dsimp [central,corner,U] at cen; omega⟩
      · have se := (tail _ hit).1
        dsimp [U] at se; omega
  obtain ⟨_,g,⟨a,b⟩,rfl⟩ := (mem_placements_iff ..).mp placement
  obtain ⟨x₁,x₂,y₁,y₂⟩ := ac.1 _ (anchor_mem g (a,b))
  obtain ⟨o₁,o₂⟩ := offsets g
  dsimp [move] at x₁ x₂ y₁ y₂
  rw [abs_le] at o₁ o₂
  let A : Fin 8 := ⟨(a-9).toNat,by omega⟩
  let B : Fin 5 := ⟨b.toNat,by omega⟩
  have aa : (A.val:ℤ)+9=a := by dsimp [A]; omega
  have bb : (B.val:ℤ)=b := by dsimp [B]; omega
  have h := port_table g A B
  rw [aa,bb] at h
  simpa using h ac

theorem cross_inj : Function.Injective crossCode := (Finset.image_injective (shift_inj 10)).comp
  ((Finset.image_injective rawCell_inj).comp support_inj)

private theorem high_cells (m i : ℕ) : localPlot i∈crossCode m ↔ i+16∈support m := by
  have eq : localPlot i = shiftP 10 (rawCell (i+16)) := by
    apply Prod.ext <;> dsimp [localPlot,shiftP,rawCell] <;> omega
  rw [eq]
  change shiftP 10 _∈((support m).image rawCell).image (shiftP 10) ↔ _
  rw [(shift_inj 10).mem_finset_image,rawCell_inj.mem_finset_image]

private theorem incoming_bounded : ∀ m∈incomingTiles, ∀ j∈support m, j<32 := by decide +kernel
private theorem incoming_nodup : incomingTiles.Nodup := by decide +kernel

def picked (c : OptionChoice) := incomingTiles.filter (fun m => crossCode m∈c.val)

private theorem picked_free (c : OptionChoice) : (picked c).Pairwise (fun a b => a &&& b=0) := by
  apply (list_disjoint (incoming_nodup.filter _)).mpr
  intro x hx y hy ne
  have eq : Disjoint (crossCode x) (crossCode y) := (mem_partials.mp c.property).2.2 _ (by simpa [picked] using (List.mem_filter.mp hx).2) _
    (by simpa [picked] using (List.mem_filter.mp hy).2) (cross_inj.ne ne)
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact Finset.disjoint_left.mp eq (mem_image_of_mem _ (mem_image_of_mem _ hi)) (mem_image_of_mem _ (mem_image_of_mem _ hj))

private theorem fold_ink (xs : List ℕ) : xs.foldl (· ||| ·) 0 = occ xs := by
  have aux (s) : xs.foldl (· ||| ·) s = s ||| occ xs := by
    induction xs generalizing s with
    | nil => simp [occ]
    | cons x xs ih => rw [List.foldl_cons,ih,occ,Nat.or_assoc]
  simpa using aux 0

theorem in_state (c : OptionChoice) : ∃ s : State, mask s=encode (inPort c) := by
  apply (entrance_iff _).mpr
  refine ⟨picked c,List.filter_sublist,picked_free c,?_⟩
  apply support_inj
  rw [support_encode,fold_ink]
  ext i
  rw [mem_support]
  change ((occ (picked c)) / 2^16).testBit i = true ↔ _
  rw [Nat.testBit_div_two_pow]
  rw [←mem_support]
  rw [support_occ,mem_biUnion]
  constructor
  · rintro ⟨m,hm,hi⟩
    obtain ⟨inc,member⟩ := List.mem_filter.mp (List.mem_toFinset.mp hm)
    have bound := incoming_bounded m inc _ hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),mem_biUnion.mpr ⟨crossCode m,of_decide_eq_true member,(high_cells m i).mpr hi⟩⟩
  · intro h
    obtain ⟨bound,covered⟩ := mem_filter.mp h
    obtain ⟨t,ht,hit⟩ := mem_biUnion.mp covered
    obtain ⟨m,inc,rfl⟩ := entry_code ((mem_partials.mp c.property).1 ht) (mem_range.mp bound) hit
    exact ⟨m,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨inc,by simpa using ht⟩),(high_cells ..).mp hit⟩

end KnechtGeometry

namespace KnechtSphinx
open Finset SphinxSeed

theorem desired_mem (k t x : ℕ) : x∈support (desired k t) ↔ x<8*k ∨ (8*k≤x ∧ x-8*k∈support t) := by
  induction k generalizing x with
  | zero => simp [desired]
  | succ k ih =>
    rw [mem_support]
    change (255+2^8*desired k t).testBit x = true ↔ _
    rw [Nat.add_comm,Nat.testBit_two_pow_mul_add _ (by decide : 255 < 2^8)]
    by_cases hx : x<8
    · rw [if_pos hx]
      have h : Nat.testBit (2^8-1) x = true := by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hx
      change Nat.testBit 255 x = true at h
      simp only [h,true_iff]; left; omega
    · rw [if_neg hx]
      rw [←mem_support]
      rw [ih]
      have eq : x-8-8*k=x-8*(k+1) := by omega
      rw [eq,show x-8<8*k ↔ x<8*(k+1) by omega,show 8*k≤x-8 ↔ 8*(k+1)≤x by omega]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem closed_exits : ∀ s : State, ∀ u∈exits (mask s), u.2∈(univ : Finset State).image mask := by decide +kernel


private theorem endpoint_of_mask (k b t : ℕ) (xs : List (List ℕ))
    (start : ∃ v : State, mask v=b) (path : xs∈routes k b t) : ∃ v : State, mask v=t := by
  induction k generalizing xs b with
  | zero =>
    by_cases e : b=t
    · exact e ▸ start
    · simp [routes,e] at path
  | succ k ih =>
    cases xs with
    | nil =>
      rw [routes,mem_biUnion] at path
      obtain ⟨e,_,member⟩ := path
      obtain ⟨ys,_,eq⟩ := mem_image.mp member
      cases eq
    | cons row rest =>
      have step : ∃ u, (row,u) ∈ exits b ∧ rest ∈ routes k u t := by
        with_reducible exact (routes_cons k b t row rest).mp path
      obtain ⟨u,eu,rs⟩ := step
      obtain ⟨v,hv⟩ := start
      have allowed : (row,u) ∈ exits (mask v) := hv.symm ▸ eu
      obtain ⟨w,_,eq⟩ := mem_image.mp (closed_exits v (row,u) allowed)
      exact ih u rest ⟨w,eq⟩ rs

theorem endpoint_state (k : ℕ) (s : State) {t xs} (h : xs∈routes k (mask s) t) :
    ∃ v : State, mask v=t := endpoint_of_mask k (mask s) t xs ⟨s,rfl⟩ h

end KnechtSphinx
namespace KnechtGeometry
variable [refWidth : FrameReference]
open KnechtSphinx KnechtCover OMA.S_oeis_a366704 SphinxSeed Finset

def sourcePort (s : Configuration) (i : Fin 3) := encode (inPort (s i))
def destPort (s : Configuration) (i : Fin 3) := encode (outPort (s (next i)))

theorem port_fits {n : ℕ} (hn : 20≤n) (s : Configuration) (i : Fin 3) :
    support (sourcePort s i) ⊆ support (desired (n-14) (destPort s i)) := by
  rw [sourcePort,support_encode]
  intro x hx
  apply (desired_mem ..).mpr
  left; have b := mem_range.mp (mem_filter.mp hx).1; omega

theorem strip_cells {n : ℕ} (hn : 20≤n) (s : Configuration) (i : Fin 3) :
    (targetCells (n-14) (sourcePort s i) (destPort s i)).map (chartPlot n i) = residual n s ∩ zone n i := by
  have mem (x : ℕ) : x∈targetCells (n-14) (sourcePort s i) (destPort s i) ↔
      x<8*(n-12) ∧ chartPlot n i x∉(assembled n s).biUnion id := by
    simp only [targetCells,mem_sdiff,desired_mem,sourcePort,destPort,support_encode]
    have len (j) (h : j∈outPort (s (next i))) := mem_range.mp (mem_filter.mp h).1
    by_cases inRange : x<8*(n-12)
    · rw [strip_ink hn inRange s i]
      by_cases h : x<8*(n-14)
      · have q : ¬8*(n-14)≤x := by omega
        simp [inRange,h,q]
      · have q : 8*(n-14)≤x := by omega
        simp [inRange,h,q,and_comm]
    · have high : ¬x<8*(n-14) := by omega
      have notLast : x-8*(n-14)∉outPort (s (next i)) := fun h => by have := len _ h; omega
      simp [inRange,high,notLast]
  ext p
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_map.mp h
    obtain ⟨b,free⟩ := (mem x).mp hx
    have z := (plot_mem n i x).mpr b
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨(zone_iff.mp z).1,free⟩,z⟩
  · intro h
    obtain ⟨r,z⟩ := mem_inter.mp h
    rw [←plot_zone n hn i] at z
    obtain ⟨x,hx,rfl⟩ := mem_map.mp z
    exact mem_map.mpr ⟨x,(mem x).mpr ⟨mem_range.mp hx,(mem_sdiff.mp r).2⟩,rfl⟩

theorem factor_routes {n : ℕ} (hn : 20≤n) (s : Configuration) (i : Fin 3) :
    factor n s i = (routes (n-14) (sourcePort s i) (destPort s i)).card := by
  rw [routes_count _ _ _ (port_fits hn s i)]
  have eq := family_image (chartPlot n i) ((codes (n-14)).image support) (targetCells (n-14) (sourcePort s i) (destPort s i))
  rw [plot_catalog hn i,strip_cells hn s i] at eq
  exact eq

end KnechtGeometry


namespace KnechtGeometry
variable [refWidth : FrameReference]
open KnechtSphinx KnechtCover OMA.S_oeis_a366704 SphinxSeed Finset

def admissible (s : Configuration) := completeCorners s ∧ ∀ i, ∃ t : State, mask t=destPort s i

noncomputable def headState (s : Configuration) (i : Fin 3) : State := (in_state (s i)).choose
theorem head_spec (s : Configuration) (i : Fin 3) : mask (headState s i)=sourcePort s i := (in_state (s i)).choose_spec

noncomputable def termFor (s : Configuration) : Term := by
  classical
  exact if hg : admissible s then
    ⟨1,headState s 0,(hg.2 0).choose,headState s 1,(hg.2 1).choose,headState s 2,(hg.2 2).choose⟩
    else ⟨0,0,0,0,0,0,0⟩

private theorem zero_corner_product (f : Fin 3 → ℕ) (i : Fin 3) (h : f i=0) :
    f 0*(f 1*f 2)=0 := by
  fin_cases i <;> simp_all

open scoped Classical in
theorem term_value {n : ℕ} (hn : 20 ≤ n) (s : Configuration) :
    ((if completeCorners s then factor n s 0*(factor n s 1*factor n s 2) else 0 : ℕ):ℤ) =
    value (termFor s) (n-14) := by
  classical
  by_cases good : admissible s
  · simp only [termFor,dif_pos good,value,Nat.cast_one,one_mul,if_pos good.1,Nat.cast_mul]
    have f (i : Fin 3) : (factor n s i:ℤ)=physicalWalk (n-14) (mask (headState s i)) (mask ((good.2 i).choose)) := by
      rw [factor_routes hn,←route_walk,head_spec,(good.2 i).choose_spec]
    rw [f 0,f 1,f 2,mul_assoc]
  · simp only [termFor,dif_neg good,value,Nat.cast_zero,zero_mul]
    by_cases corners : completeCorners s
    · obtain ⟨i,hi⟩ : ∃ i, ¬∃ t : State, mask t=destPort s i := by
        by_contra! all
        exact good ⟨corners,all⟩
      have z : factor n s i=0 := by
        rw [factor_routes hn,card_eq_zero,eq_empty_iff_forall_notMem]
        intro xs hx
        apply hi
        rw [←head_spec] at hx
        exact endpoint_state _ _ hx
      rw [if_pos corners,zero_corner_product (factor n s) i z,Nat.cast_zero]
    · simp only [if_neg corners,Nat.cast_zero]

omit refWidth in
theorem geometry : contraction := by
  letI : FrameReference := ⟨20,by decide⟩
  classical
  let e := Fintype.equivFin Configuration
  refine ⟨_,fun j => termFor (e.symm j),?_⟩
  intro n hn
  rw [fixed_cut n hn,Nat.cast_sum]
  rw [←e.sum_comp (fun j => value (termFor (e.symm j)) (n-14))]
  simp only [Equiv.symm_apply_apply]
  exact sum_congr rfl (fun s _ => term_value hn s)

theorem source_from_small
    (one : ∀ k : ℕ, k ≤ 22 → a (3*k+1)=180*k+216)
    (two : ∀ k : ℕ, k ≤ 21 → a (3*k+2)=144) :
    (∀ k : ℕ, a (3*k+2)=144) ∧ (∀ k : ℕ, a (3*k+1)=180*k+216) :=
  source_of_frames geometry one two

end KnechtGeometry

namespace KnechtGeometry
variable [refWidth : FrameReference]
open KnechtSphinx OMA.S_oeis_a366704

theorem source_contraction :
    ∃ d : ℕ, ∃ w : Fin d → ℕ, ∃ l r : Fin d → Fin 3 → Fin 343, ∀ n : ℕ, 20 ≤ n →
      (a n : ℤ) = ∑ t, (w t : ℤ) * (physicalWalk (n-14) (mask (l t 0)) (mask (r t 0)) *
        physicalWalk (n-14) (mask (l t 1)) (mask (r t 1)) *
        physicalWalk (n-14) (mask (l t 2)) (mask (r t 2))) := by
  obtain ⟨d,E,h⟩ := geometry
  exact ⟨d,fun t => (E t).multiplicity,fun t => ![(E t).left₁,(E t).left₂,(E t).left₃],
    fun t => ![(E t).right₁,(E t).right₂,(E t).right₃],h⟩
end KnechtGeometry

namespace KnechtSphinx
open OMA.S_oeis_a366704

theorem source_recurrence (n : ℕ) (hn : 20 ≤ n) :
    ∀ k : ℕ, ∑ i : Fin 17, coeff i * (a (n+3*(k+i.val)) : ℤ) = 0 := by
  obtain ⟨d, e, eq⟩ := KnechtGeometry.geometry
  have h := long_products (fun t => ((e t).multiplicity : ℤ))
    (fun t k => walk ((n-14)+3*k) (e t).left₁ (e t).right₁)
    (fun t k => walk ((n-14)+3*k) (e t).left₂ (e t).right₂)
    (fun t k => walk ((n-14)+3*k) (e t).left₃ (e t).right₃)
    (fun t => walk_short _ _ _ (by omega))
    (fun t => walk_short _ _ _ (by omega))
    (fun t => walk_short _ _ _ (by omega))
  change Long (fun j => (a (n+3*j):ℤ))
  convert h using 1
  funext j
  rw [eq _ (by omega)]
  rw [show n+3*j-14 = n-14+3*j by omega]
  simp only [value, physical_agrees]

end KnechtSphinx


theorem OMA.solution : OMA.R_oeis_a366704_R1.H1 := KnechtSphinx.source_recurrence
