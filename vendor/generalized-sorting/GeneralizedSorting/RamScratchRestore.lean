import GeneralizedSorting.RandomRamMachine

namespace GeneralizedSorting.RAM

def clearThree {R : ℕ} (c x y : Fin R) : List (Op R) := [.zero c, .zero x, .zero y]

theorem clearThree_restore {R : ℕ} (initial after : State R) (c x y : Fin R)
    (hc : initial.regs c = 0) (hx : initial.regs x = 0) (hy : initial.regs y = 0)
    (hm : after.memory = initial.memory)
    (hf : ∀ i, i ≠ c → i ≠ x → i ≠ y → after.regs i = initial.regs i) :
    execute (clearThree c x y) after = initial := by
  apply congrArg₂ State.mk
  · funext i
    by_cases hi : i = c
    · subst i; simp [Op.apply, Function.update_apply, hc]
    · by_cases hj : i = x
      · subst i; simp [Op.apply, Function.update_apply, hx]
      · by_cases hk : i = y
        · subst i; simp [Op.apply, hy]
        · simp [Op.apply, hi, hj, hk, hf i hi hj hk]
  · exact hm

theorem clearThree_restore_bit {R : ℕ} (initial after : State R) (c x y r : Fin R)
    (hc : initial.regs c = 0) (hx : initial.regs x = 0) (hy : initial.regs y = 0)
    (hr : r ≠ c ∧ r ≠ x ∧ r ≠ y) (b : Fin 2) (hm : after.memory = initial.memory)
    (hf : ∀ i, i ≠ c → i ≠ x → i ≠ y → after.regs i = initial.regs i) :
    execute (clearThree c x y) (RandomRAM.writeBit r b after) = RandomRAM.writeBit r b initial := by
  apply clearThree_restore
  · simpa [RandomRAM.writeBit, hr.1.symm] using hc
  · simpa [RandomRAM.writeBit, hr.2.1.symm] using hx
  · simpa [RandomRAM.writeBit, hr.2.2.symm] using hy
  · exact hm
  · intro i hic hix hiy
    by_cases hir : i = r
    · simp [RandomRAM.writeBit, hir]
    · simpa [RandomRAM.writeBit, hir] using hf i hic hix hiy

end GeneralizedSorting.RAM
