import GeneralizedSorting.BitTapeLaw
import GeneralizedSorting.BitTapeSegment

namespace GeneralizedSorting

def reverseDigits (B : ℕ) : (Fin B → Fin 2) ≃ (Fin B → Fin 2) where
  toFun digits i := digits i.rev
  invFun digits i := digits i.rev
  left_inv digits := by funext i; simp
  right_inv digits := by funext i; simp

theorem fairBits_reverse (B : ℕ) : (fairBits B).map (reverseDigits B) = fairBits B := by
  rw [fairBits_uniform]
  exact uniform_map_equiv _

theorem ofFn_reverseDigits {B : ℕ} (digits : Fin B → Fin 2) :
    List.ofFn (reverseDigits B digits) = (List.ofFn digits).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_ofFn, reverseDigits, Equiv.coe_fn_mk, List.getElem_reverse]
    congr 1
    apply Fin.ext
    simp only [Fin.rev, List.length_ofFn]
    omega

theorem bitSegment_digits {B : ℕ} (digits : Fin B → Fin 2) :
    bitSegment (tapeOfDigits digits) 0 B = List.ofFn digits := by
  rw [bitSegment_ofFn]
  congr 1
  funext i
  simpa using tapeOfDigits_at digits i

theorem BitProgram.reverse_fair_tape_law {α : Type*} (p : BitProgram α) (B : ℕ) (hB : p.bitCount ≤ B) :
    (fairBits B).map (fun digits => (p.run (tapeOfDigits (reverseDigits B digits)) 0).1) = p.law := by
  have hh := p.fair_tape_law B hB
  rw [← fairBits_reverse B, PMF.map_comp] at hh
  exact hh

end GeneralizedSorting
