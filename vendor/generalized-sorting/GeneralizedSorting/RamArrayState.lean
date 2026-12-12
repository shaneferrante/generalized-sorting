import GeneralizedSorting.RamWordExecution

namespace GeneralizedSorting.RAM

def bankIndex : Bank → Fin 2 | .left => 0 | .right => 1
theorem bankIndex_injective : Function.Injective bankIndex := by
  intro a b h
  cases a <;> cases b <;> simp_all [bankIndex]

/-- Array-backed bounded words, with exactly the same two addressed banks. -/
structure WordArrays (R w : ℕ) where
  regs : Vector (Word w) R
  banks : Vector (Vector (Word w) (2 ^ w)) 2

def WordArrays.decode {R w : ℕ} (s : WordArrays R w) : WordState R w where
  regs i := s.regs[i.val]
  memory bank a := s.banks[(bankIndex bank).val][a.val]

def WordArrays.ofWords {R w : ℕ} (s : WordState R w) : WordArrays R w where
  regs := Vector.ofFn s.regs
  banks := Vector.ofFn (fun b => Vector.ofFn (s.memory (if b.val = 0 then .left else .right)))

theorem WordArrays.decode_ofWords {R w : ℕ} (s : WordState R w) : (ofWords s).decode = s := by
  apply congrArg₂ WordState.mk
  · funext i
    simp [ofWords]
  · funext bank a
    cases bank <;> simp [ofWords, bankIndex]

def Op.arrayWordApply {R w : ℕ} : Op R → WordArrays R w → WordArrays R w
  | .zero d, s => { s with regs := s.regs.set d.val (wordOfNat w 0) }
  | .copy d a, s => { s with regs := s.regs.set d.val s.regs[a.val] }
  | .increment d a, s => { s with regs := s.regs.set d.val (wordOfNat w (s.regs[a.val].val + 1)) }
  | .load bank d a, s => { s with regs := s.regs.set d.val s.banks[(bankIndex bank).val][s.regs[a.val].val] }
  | .store bank a v, s =>
    { s with banks := s.banks.set (bankIndex bank).val (s.banks[(bankIndex bank).val].set s.regs[a.val].val s.regs[v.val]) }

theorem Op.arrayWordApply_decode {R w : ℕ} (op : Op R) (s : WordArrays R w) :
    (op.arrayWordApply s).decode = op.wordApply s.decode := by
  cases op <;> apply congrArg₂ WordState.mk
  all_goals
    repeat' (apply funext; intro _)
    simp [arrayWordApply, WordArrays.decode, Vector.getElem_set,
      Function.update_apply, Fin.ext_iff, eq_comm]
  rename_i bank a v other address
  cases bank <;> cases other <;> simp [bankIndex, Vector.getElem_set, Function.update_apply, Fin.ext_iff, eq_comm]

end GeneralizedSorting.RAM
