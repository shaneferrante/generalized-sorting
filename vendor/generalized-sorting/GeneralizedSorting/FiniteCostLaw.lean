import GeneralizedSorting.QueryCost

namespace GeneralizedSorting

theorem pmf_map_congr_support {α β : Type*} (p : PMF α) (f g : α → β)
    (he : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  classical
  ext b
  simp only [PMF.map_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · simp only [he a ha]
  · simp [(p.apply_eq_zero_iff a).mpr ha]

def boundedCostValue {α : Type*} (B : ℕ) (out : α × ℕ) : α × Fin (B + 1) :=
  (out.1, ⟨min out.2 B, by omega⟩)

noncomputable def QueryProgram.boundedCostLaw {N : ℕ} {G : Input N} {α : Type*}
    (p : QueryProgram G α) (oracle : Query G → Bool) (B : ℕ) : PMF (α × Fin (B + 1)) :=
  (p.costLaw oracle).map (boundedCostValue B)

/-- The finite count representation is exact under the separately checked query
bound; the min operation is not used to discard costly supported paths. -/
theorem QueryProgram.boundedCostLaw_exact {N : ℕ} {G : Input N} {α : Type*}
    (p : QueryProgram G α) (oracle : Query G → Bool) (B : ℕ) (hb : p.queryCount ≤ B) :
    (p.boundedCostLaw oracle B).map (fun out => (out.1, out.2.val)) = p.costLaw oracle := by
  rw [boundedCostLaw, PMF.map_comp]
  calc
    _ = (p.costLaw oracle).map id := by
      apply pmf_map_congr_support
      intro out ho
      have hh := (p.costLaw_bound oracle out ho).trans hb
      simp [boundedCostValue, min_eq_left hh]
    _ = _ := PMF.map_id _

theorem QueryProgram.boundedCostLaw_value {N : ℕ} {G : Input N} {α : Type*}
    (p : QueryProgram G α) (oracle : Query G → Bool) (B : ℕ) :
    (p.boundedCostLaw oracle B).map Prod.fst = p.law oracle := by
  rw [boundedCostLaw, PMF.map_comp]
  exact p.costLaw_value oracle

theorem QueryProgram.boundedCostLaw_support {N : ℕ} {G : Input N} {α : Type*}
    (p : QueryProgram G α) (oracle : Query G → Bool) (B : ℕ) (hb : p.queryCount ≤ B)
    (out : α × Fin (B + 1)) (ho : out ∈ (p.boundedCostLaw oracle B).support) :
    (out.1, out.2.val) ∈ (p.costLaw oracle).support := by
  rw [← p.boundedCostLaw_exact oracle B hb]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨out, ho, rfl⟩

end GeneralizedSorting
