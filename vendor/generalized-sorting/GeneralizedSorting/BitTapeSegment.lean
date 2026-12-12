import GeneralizedSorting.BitProgramRun
import GeneralizedSorting.MachineBitValue

namespace GeneralizedSorting

/-- Finite input prefix; the infinite function is only its specification. -/
def bitSegment (tape : ℕ → Fin 2) (offset count : ℕ) : List (Fin 2) :=
  (List.range count).map (fun i => tape (offset + i))

theorem bitSegment_length (tape : ℕ → Fin 2) (offset count : ℕ) :
    (bitSegment tape offset count).length = count := by simp [bitSegment]

theorem bitSegment_ofFn (tape : ℕ → Fin 2) (offset count : ℕ) :
    bitSegment tape offset count = List.ofFn (fun i : Fin count => tape (offset + i.val)) := by
  apply List.ext_getElem
  · simp [bitSegment]
  · intro i hi hj
    simp [bitSegment]

theorem bitSegment_add (tape : ℕ → Fin 2) (offset a b : ℕ) :
    bitSegment tape offset (a + b) = bitSegment tape offset a ++ bitSegment tape (offset + a) b := by
  simp [bitSegment, List.range_add, List.map_map, Nat.add_assoc]

theorem bitSegment_split (tape : ℕ → Fin 2) (offset count finish : ℕ) (h : offset + count ≤ finish) :
    bitSegment tape offset (finish - offset) =
      bitSegment tape offset count ++ bitSegment tape (offset + count) (finish - (offset + count)) := by
  have he : finish - offset = count + (finish - (offset + count)) := by omega
  rw [he, bitSegment_add]

def retryTape (m : ℕ) : ℕ → (ℕ → Fin 2) → ℕ → Option (Fin m) × ℕ
  | 0, _, offset => (none, offset)
  | t + 1, tape, offset =>
      let z := acceptBelow m (binaryValue (fun i : Fin (rejectionBits m) => tape (offset + i.val)))
      match z with
      | none => retryTape m t tape (offset + rejectionBits m)
      | some value => (some value, offset + rejectionBits m)

theorem retryTape_eq_run (m t : ℕ) (tape : ℕ → Fin 2) (offset : ℕ) :
    retryTape m t tape offset = (boundedUniformProgram m t).run tape offset := by
  induction t generalizing offset with
  | zero => rfl
  | succ t ih =>
    rw [boundedUniformProgram, retryProgram, BitProgram.run_bind, trialProgram_run]
    simp only [retryTape]
    split <;> simp_all [BitProgram.run, boundedUniformProgram]

theorem retryTape_offset_bounds (m t : ℕ) (tape : ℕ → Fin 2) (offset : ℕ) :
    offset ≤ (retryTape m t tape offset).2 ∧
      (retryTape m t tape offset).2 ≤ offset + t * rejectionBits m := by
  rw [retryTape_eq_run]
  have hh := (boundedUniformProgram m t).run_bits_le tape offset
  exact ⟨hh.1, hh.2.trans (Nat.add_le_add_left (boundedUniformProgram_bits m t) offset)⟩

end GeneralizedSorting
