import GeneralizedSorting.QueryLimit

namespace GeneralizedSorting

theorem QueryProgram.costLaw_bound {N : ℕ} {G : Input N} {α : Type*}
    (p : QueryProgram G α) (oracle : Query G → Bool) (out : α × ℕ)
    (ho : out ∈ (p.costLaw oracle).support) : out.2 ≤ p.queryCount := by
  induction p generalizing out with
  | ret a =>
    rw [costLaw, PMF.support_pure, Set.mem_singleton_iff] at ho
    simp [ho, queryCount]
  | flip branch ih =>
    rw [costLaw] at ho
    obtain ⟨b, _, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
    have hb := ih b out ho
    have he : b = 0 ∨ b = 1 := by omega
    rcases he with rfl | rfl
    · exact hb.trans (le_max_left _ _)
    · exact hb.trans (le_max_right _ _)
  | ask q branch ih =>
    rw [costLaw] at ho
    obtain ⟨mid, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
    have hb := ih (oracle q) mid hm
    have he : (branch (oracle q)).queryCount ≤ max (branch false).queryCount (branch true).queryCount := by
      cases oracle q
      · exact le_max_left _ _
      · exact le_max_right _ _
    change mid.2 + 1 ≤ 1 + max _ _
    omega

theorem QueryProgram.costLaw_bind {N : ℕ} {G : Input N} {α β : Type*}
    (p : QueryProgram G α) (f : α → QueryProgram G β) (oracle : Query G → Bool) :
    (p.bind f).costLaw oracle = (p.costLaw oracle).bind (fun first =>
      ((f first.1).costLaw oracle).map (fun last => (last.1, first.2 + last.2))) := by
  induction p with
  | ret a =>
    simp only [bind, costLaw, PMF.pure_bind, Nat.zero_add]
    exact (PMF.map_id _).symm
  | flip branch ih => simp only [bind, costLaw, ih, PMF.bind_bind]
  | ask q branch ih =>
    simp only [bind, costLaw, ih, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    congr 1
    funext first
    congr 1
    funext last
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem QueryProgram.costLaw_map {N : ℕ} {G : Input N} {α β : Type*}
    (p : QueryProgram G α) (f : α → β) (oracle : Query G → Bool) :
    (p.map f).costLaw oracle = (p.costLaw oracle).map (fun out => (f out.1, out.2)) := by
  rw [map, costLaw_bind]
  simp only [costLaw, PMF.pure_map, Nat.add_zero]
  rfl

end GeneralizedSorting
