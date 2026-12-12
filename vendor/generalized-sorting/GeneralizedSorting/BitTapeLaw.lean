import GeneralizedSorting.BitTapeSemantics

namespace GeneralizedSorting

/-- A sufficient finite fair prefix realizes the exact sequential bit-program
law, even when different branches consume different numbers of bits. -/
theorem BitProgram.fair_tape_law {α : Type*} (p : BitProgram α) (B : ℕ) (hB : p.bitCount ≤ B) :
    (fairBits B).map (fun digits => (p.run (tapeOfDigits digits) 0).1) = p.law := by
  induction p generalizing B with
  | ret value => exact PMF.map_const _ _
  | flip branch ih =>
    cases B with
    | zero => simp [bitCount] at hB
    | succ B =>
      have hbranch : ∀ b, (branch b).bitCount ≤ B := by
        intro b
        have hb := branch_bits_le branch b
        simp only [bitCount] at hB
        omega
      rw [fairBits, PMF.map_bind]
      simp_rw [PMF.map_comp]
      change (PMF.uniformOfFintype (Fin 2)).bind (fun b =>
        (fairBits B).map (fun digits => ((BitProgram.flip branch).run (tapeOfDigits (Fin.cons b digits)) 0).1)) = _
      simp_rw [flip_run_digits, ih _ _ (hbranch _)]
      rfl

theorem BitProgram.uniform_tape_law {α : Type*} (p : BitProgram α) (B : ℕ) (hB : p.bitCount ≤ B) :
    (PMF.uniformOfFintype (Fin B → Fin 2)).map (fun digits => (p.run (tapeOfDigits digits) 0).1) = p.law := by
  rw [← fairBits_uniform]
  exact p.fair_tape_law B hB

end GeneralizedSorting
