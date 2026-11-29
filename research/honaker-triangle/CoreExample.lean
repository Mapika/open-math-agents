import ArbitraryCore

namespace HonakerCoreExample
open HonakerExtension OMA.S_oeis_a047837

/-- A long-row core of size twelve outside the one-outlier hypothesis of #74764. -/
def rows (i : ℕ) : Finset ℕ := ([ [], [], [], [], [], [45, 58, 62, 63, 66], [35, 40, 47, 51, 57, 64], [15, 22, 36, 37, 59, 60, 65], [2, 14, 28, 30, 42, 53, 54, 71], [4, 10, 18, 25, 38, 39, 49, 50, 61], [1, 6, 12, 20, 24, 31, 41, 48, 55, 56], [5, 8, 11, 13, 17, 23, 32, 43, 44, 46, 52], [3, 7, 9, 16, 19, 21, 26, 27, 29, 33, 34, 70] ] : List (List ℕ))[i]!.toFinset

theorem checked : Family 12 (A047873 12) 4 rows ∧
    (∀ K e : ℕ, 4*K+16 < A047873 12 → ¬(used 12 4 rows ⊆ (Finset.Icc 1 K ∪ {K+e}))) ∧
    ∃ G, Family 12 (A047873 12) 0 G ∧ ∀ i, 4 < i → G i=rows i := by
  have hQ : A047873 12=294 := by rw [HonakerKeith.exact_max _ (by decide)]; norm_num [t]
  have data₁ : ∀ i : Fin 13, 4 < i.val → (rows i.val).card=i.val ∧
      (∑ x∈rows i.val,x)=294 ∧ ∀ x∈rows i.val, 0 < x := by decide +kernel
  have data₂ : ∀ i j : Fin 13, 4 < i.val → 4 < j.val → i≠j → Disjoint (rows i.val) (rows j.val) := by decide +kernel
  have get {i} (hi : i∈Finset.Ioc 4 12) := data₁ ⟨i,by have := Finset.mem_Ioc.mp hi; omega⟩ (Finset.mem_Ioc.mp hi).1
  have core : Family 12 (A047873 12) 4 rows := by
    rw [hQ]
    refine ⟨fun i hi => (get hi).1,fun i hi => (get hi).2.1,fun i hi => (get hi).2.2,?_⟩
    intro i hi j hj hij
    obtain ⟨hil,hih⟩ := Finset.mem_Ioc.mp hi
    obtain ⟨hjl,hjh⟩ := Finset.mem_Ioc.mp hj
    exact data₂ ⟨i,by omega⟩ ⟨j,by omega⟩ hil hjl (fun e => hij (congrArg Fin.val e))
  refine ⟨core,?_,complete_every_core 12 (by decide) rows core⟩
  intro K e hcap hsub
  have h70 := hsub (show 70∈used 12 4 rows by decide +kernel)
  have h71 := hsub (show 71∈used 12 4 rows by decide +kernel)
  simp only [Finset.mem_union,Finset.mem_Icc,Finset.mem_singleton] at h70 h71
  omega
end HonakerCoreExample
