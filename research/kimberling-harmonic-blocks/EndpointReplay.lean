import EndpointSigns
import RegisteredGrowth
/-! STATUS: PARTIAL. A replay of integer certificates determines the registered endpoints.
Earlier small comparisons can be decided exactly over the rationals. -/
namespace HarmonicBlocks
open Finset
private theorem mass_mono (v : ℕ) {j k : ℕ} (hj : j ≤ k) : mass v j ≤ mass v k := by
  unfold mass
  apply sum_le_sum_of_subset_of_nonneg
  · exact Ioc_subset_Ioc_right hj
  · intros; positivity

theorem Chain.next_of_test {u : ℕ → ℕ} (h : Chain u) (n v w z : ℕ)
    (huv : u n = v) (huw : u (n+1) = w) (hz : 0 < z)
    (hs : mass v w < mass w z) (hp : mass w (z-1) ≤ mass v w) : u (n+2) = z := by
  rw [h.next,block,huv,huw]
  let S := {k : ℕ | mass v w < mass w k}
  have hm : z ∈ S := hs
  have hle := Nat.sInf_le hm
  have hmem := Nat.sInf_mem (Set.nonempty_of_mem hm)
  change mass v w < mass w (sInf S) at hmem
  change sInf S = z
  by_contra! hne
  have hl := mass_mono w (show sInf S ≤ z-1 by omega)
  linarith

def checkStep (v w z : ℕ) : Bool :=
  decide (0 < v ∧ v ≤ w ∧ w < z ∧
    prodMiddle w*v^2+prodOuter v z < prodOuter v z*v^2 ∧
    prodOuter v (z-1)*v^2+prodMiddle w < prodMiddle w*v^2)

theorem Chain.checked_step {u : ℕ → ℕ} (h : Chain u) {n v w z : ℕ}
    (hv : u n = v) (hw : u (n+1) = w) (hc : checkStep v w z = true) : u (n+2) = z := by
  simp only [checkStep,decide_eq_true_eq] at hc
  obtain ⟨hp,hle,hlt,hs,hh⟩ := hc
  apply h.next_of_test n v w z hv hw (by omega)
  · exact (compare_blocks v w z hp hle hlt.le).1 hs
  · exact ((compare_blocks v w (z-1) hp hle (by omega)).2 hh).le

theorem Chain.rational_step {u : ℕ → ℕ} (h : Chain u) {n v w z : ℕ}
    (hv : u n = v) (hw : u (n+1) = w) (hz : 0 < z)
    (hi : qmass 0 v w < qmass 0 w z) (lo : qmass 0 w (z-1) ≤ qmass 0 v w) : u (n+2) = z := by
  apply h.next_of_test n v w z hv hw hz
  · change mass (v+0) (w+0) < mass (w+0) (z+0)
    rw [←cast_qmass,←cast_qmass]; exact_mod_cast hi
  · change mass (w+0) ((z-1)+0) ≤ mass (v+0) (w+0)
    rw [←cast_qmass,←cast_qmass]; exact_mod_cast lo

/-- The centered quadratic estimate proposes the next endpoint. Each accepted step
carries both harmonic comparisons, independently of how the candidate was selected. -/
def predict (v w : ℕ) : ℕ := ((2*w+1)^2-(2*v+1))/(2*(2*v+1))+1

def advance (v w : ℕ) : Option ℕ :=
  let z := predict v w
  if checkStep v w z then some z else
  if checkStep v w (z+1) then some (z+1) else
  if checkStep v w (z-1) then some (z-1) else none

def replayN : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, v, w => some (v,w)
  | k+1, v, w => (advance v w).bind (fun z => replayN k w z)

private theorem advance_ok {v w z : ℕ} (ht : advance v w = some z) : checkStep v w z = true := by
  simp only [advance] at ht
  split at ht <;> rename_i h
  · simpa using Option.some.inj ht ▸ h
  · split at ht <;> rename_i h'
    · simpa using Option.some.inj ht ▸ h'
    · split at ht <;> rename_i h''
      · simpa using Option.some.inj ht ▸ h''
      · contradiction

theorem Chain.replayN_sound {u : ℕ → ℕ} (h : Chain u) (k : ℕ) {n v w : ℕ}
    (hv : u n = v) (hw : u (n+1) = w) {final : ℕ × ℕ} (hc : replayN k v w = some final) :
    (u (n+k),u (n+k+1)) = final := by
  induction k generalizing n v w with
  | zero => simpa [replayN,hv,hw] using hc
  | succ k ih =>
    cases he : advance v w with
    | none => simp [replayN,he] at hc
    | some z =>
      have hn := h.checked_step hv hw (advance_ok he)
      have ht : replayN k w z = some final := by simpa [replayN,he] using hc
      simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ih (n:=n+1) hw hn ht

theorem first_least_eq (c k : ℕ) (hk : 0 < k) (hi : 1 < qmass c 1 k)
    (lo : qmass c 1 (k-1) ≤ 1) : sInf {j : ℕ | 1 < qmass c 1 j} = k := by
  let S := {j : ℕ | 1 < qmass c 1 j}
  have hmem : k ∈ S := hi
  have hs := Nat.sInf_le hmem
  have hspec := Nat.sInf_mem (Set.nonempty_of_mem hmem)
  change sInf S = k
  by_contra! hne
  have hx : sInf S + c ≤ k-1+c := by omega
  have hh := mass_mono (1+c) hx
  rw [←cast_qmass,←cast_qmass] at hh
  have hq : qmass c 1 (sInf S) ≤ qmass c 1 (k-1) := by exact_mod_cast hh
  exact (not_lt_of_ge (hq.trans lo)) hspec

end HarmonicBlocks
#print axioms HarmonicBlocks.Chain.replayN_sound
