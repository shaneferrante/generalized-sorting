import GeneralizedSorting.LocalCost

/-! Knowledge is truthful and monotone on every supported learner execution,
including executions on which statistical accuracy fails or the learner aborts.
-/

namespace GeneralizedSorting

open Finset

theorem localCharge_known {N m H : ℕ} (s : LocalState N m H) (Q : Finset (Fin N × Fin N)) :
    (localCharge s Q).known = Q := by unfold localCharge; split_ifs <;> rfl

theorem localReferenceResponse_known {N m H : ℕ} (s : LocalState N m H) (hr : s.row.val < N)
    (p : Fin m → Bool) (output : TestOutput N m) :
    (localReferenceResponse s hr p output).known = output.1 := by
  unfold localReferenceResponse
  cases output.2 <;> simp [localCharge_known]

theorem localReconcileResponse_known {N m H : ℕ} (s : LocalState N m H) (output : TestOutput N m) :
    (localReconcileResponse s output).known = output.1 := by
  unfold localReconcileResponse
  cases output.2 <;> simp [localCharge_known]

theorem localFinalize_known {N m H : ℕ} (s : LocalState N m H) :
    (localFinalize s).known = s.known := by unfold localFinalize; cases s.status <;> rfl

theorem localAfterPrediction_support_known {N m H : ℕ} {G : Input N}
    (edgeAt : Fin m → Query G) (rows : Fin N → Finset (Fin m)) (h : HiddenOrder G)
    (r confidence : ℕ) (s : LocalState N m H) (hQ : Compatible s.known h.rank)
    (p : Option (PairPrediction N)) (output : LocalState N m H)
    (ho : output ∈ ((localAfterPrediction edgeAt rows r confidence s p).law (fun q => q.answer h)).support) :
    s.known ⊆ output.known ∧ Compatible output.known h.rank := by
  cases p with
  | none =>
    rw [localAfterPrediction, QueryProgram.law, PMF.mem_support_pure_iff] at ho
    subst output
    exact ⟨Subset.rfl, hQ⟩
  | some p =>
    unfold localAfterPrediction at ho
    dsimp only at ho
    split_ifs at ho with hrow
    · rw [QueryProgram.law_map] at ho
      obtain ⟨testOutput, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
      rw [localReferenceResponse_known]
      exact subsetTest_support_sound _ _ h _ hQ _ _ _ testOutput ht
    · split at ho
      · rw [QueryProgram.law, PMF.mem_support_pure_iff] at ho
        subst output
        exact ⟨Subset.rfl, hQ⟩
      · rw [QueryProgram.law_map] at ho
        obtain ⟨testOutput, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
        rw [localReconcileResponse_known]
        exact subsetTest_support_sound _ _ h _ hQ _ _ _ testOutput ht

theorem localStep_support_known {N m H : ℕ} {G : Input N}
    (edgeAt : Fin m → Query G) (rows : Fin N → Finset (Fin m)) (h : HiddenOrder G)
    (r confidence : ℕ) (s : LocalState N m H) (hQ : Compatible s.known h.rank)
    (output : LocalState N m H)
    (ho : output ∈ ((localStep edgeAt rows r confidence s).law (fun q => q.answer h)).support) :
    s.known ⊆ output.known ∧ Compatible output.known h.rank := by
  unfold localStep at ho
  cases hs : s.status with
  | running =>
    rw [hs, QueryProgram.law_bind] at ho
    obtain ⟨p, _, hp⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
    exact localAfterPrediction_support_known edgeAt rows h r confidence s hQ p output hp
  | failed =>
    rw [hs, QueryProgram.law, PMF.mem_support_pure_iff] at ho
    subst output
    exact ⟨Subset.rfl, hQ⟩
  | finished p =>
    rw [hs, QueryProgram.law, PMF.mem_support_pure_iff] at ho
    subst output
    exact ⟨Subset.rfl, hQ⟩

theorem localIterate_support_known {N m H : ℕ} {G : Input N}
    (edgeAt : Fin m → Query G) (rows : Fin N → Finset (Fin m)) (h : HiddenOrder G)
    (r confidence fuel : ℕ) (s : LocalState N m H) (hQ : Compatible s.known h.rank)
    (output : LocalState N m H)
    (ho : output ∈ ((localIterate edgeAt rows r confidence fuel s).law (fun q => q.answer h)).support) :
    s.known ⊆ output.known ∧ Compatible output.known h.rank := by
  induction fuel generalizing s output with
  | zero =>
    rw [localIterate, QueryProgram.law, PMF.mem_support_pure_iff] at ho
    subst output
    exact ⟨Subset.rfl, hQ⟩
  | succ fuel ih =>
    rw [localIterate, QueryProgram.law_bind] at ho
    obtain ⟨next, hn, hout⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
    obtain ⟨hsub, htruth⟩ := localStep_support_known edgeAt rows h r confidence s hQ next hn
    obtain ⟨hsub', htruth'⟩ := ih next htruth output hout
    exact ⟨hsub.trans hsub', htruth'⟩

theorem localPredictProgram_support_known {N m : ℕ} {G : Input N}
    (edgeAt : Fin m → Query G) (rows : Fin N → Finset (Fin m)) (h : HiddenOrder G)
    (r accuracy : ℕ) (Q : Finset (Fin N × Fin N)) (hQ : Compatible Q h.rank)
    (output : LocalState N m (localMistakeCap N))
    (ho : output ∈ ((localPredictProgram edgeAt rows r accuracy Q).law (fun q => q.answer h)).support) :
    Q ⊆ output.known ∧ Compatible output.known h.rank := by
  rw [localPredictProgram, localLearnerProgram, QueryProgram.law_map] at ho
  obtain ⟨state, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  rw [localFinalize_known]
  exact localIterate_support_known edgeAt rows h r _ _ (localInitial Q) hQ state hs

end GeneralizedSorting
