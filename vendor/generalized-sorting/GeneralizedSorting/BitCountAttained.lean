import GeneralizedSorting.BitTapeSemantics

namespace GeneralizedSorting

theorem BitProgram.bitCount_attained {α : Type*} (p : BitProgram α) (offset : ℕ) :
    ∃ tape, (p.run tape offset).2 = offset + p.bitCount := by
  induction p generalizing offset with
  | ret value => exact ⟨fun _ => 0, rfl⟩
  | flip branch ih =>
    have hm : ∃ b : Fin 2, (branch b).bitCount = max (branch 0).bitCount (branch 1).bitCount := by
      by_cases hh : (branch 0).bitCount ≤ (branch 1).bitCount
      · exact ⟨1, (max_eq_right hh).symm⟩
      · exact ⟨0, (max_eq_left (by omega)).symm⟩
    obtain ⟨b, hb⟩ := hm
    obtain ⟨tape, ht⟩ := ih b (offset + 1)
    let extended := Function.update tape offset b
    have he : (branch b).run extended (offset + 1) = (branch b).run tape (offset + 1) := by
      apply BitProgram.run_congr_prefix
      intro i hi _
      exact Function.update_of_ne (by omega : i ≠ offset) _ _
    refine ⟨extended, ?_⟩
    have hhead : extended offset = b := Function.update_self _ _ _
    simp only [run, hhead, he, ht, bitCount, hb, Nat.add_assoc]

theorem BitProgram.bitCount_le_of_run {α : Type*} (p : BitProgram α) (B offset : ℕ)
    (h : ∀ tape, (p.run tape offset).2 ≤ offset + B) : p.bitCount ≤ B := by
  obtain ⟨tape, ht⟩ := p.bitCount_attained offset
  have hh := h tape
  omega

end GeneralizedSorting
