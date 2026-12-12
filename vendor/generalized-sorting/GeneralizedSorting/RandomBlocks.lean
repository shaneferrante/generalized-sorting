import GeneralizedSorting.RandomRamTape
import GeneralizedSorting.MachineRename

/-! Compile-time blocks for RAND-RAM-001. A pure block retains a complete
Machine.Code and its charged execution certificate; it is inlined, never
executed as one primitive. Block costs are certificates for the flat compiler,
not an interpreter cost hidden behind a RAM instruction. -/

namespace GeneralizedSorting.RandomRAM

inductive Block (R : ℕ) where
  | pure : Machine.Code R → Block R
  | coin : Fin R → Block R
  | seq : Block R → Block R → Block R
  | branch : Fin R → Block R → Block R → Block R
  | loop : Fin R → Block R → Block R
  deriving DecidableEq, Repr

inductive BlockExec {R : ℕ} (tape : ℕ → Fin 2) :
    Block R → Machine.Store R → ℕ → Machine.Store R → ℕ → ℕ → Prop
  | pure {code s t cost} (he : Machine.Exec code s t cost) (offset) :
      BlockExec tape (.pure code) s offset t offset cost
  | coin (r : Fin R) (s : Machine.Store R) (offset : ℕ) :
      BlockExec tape (.coin r) s offset (Function.update s r (Machine.Data.unary (tape offset).val)) (offset + 1) 1
  | seq {a b s mid t oa ob oc ca cb}
      (ha : BlockExec tape a s oa mid ob ca) (hb : BlockExec tape b mid ob t oc cb) :
      BlockExec tape (.seq a b) s oa t oc (1 + ca + cb)
  | branch_nil {r a b s t oa ob cost} (hz : s r = .nil)
      (he : BlockExec tape a s oa t ob cost) : BlockExec tape (.branch r a b) s oa t ob (1 + cost)
  | branch_pair {r a b s t x y oa ob cost} (hz : s r = .pair x y)
      (he : BlockExec tape b s oa t ob cost) : BlockExec tape (.branch r a b) s oa t ob (1 + cost)
  | loop_nil {r body s offset} (hz : s r = .nil) : BlockExec tape (.loop r body) s offset s offset 1
  | loop_pair {r body s mid t x y oa ob oc cb ct} (hz : s r = .pair x y)
      (hb : BlockExec tape body s oa mid ob cb) (ht : BlockExec tape (.loop r body) mid ob t oc ct) :
      BlockExec tape (.loop r body) s oa t oc (1 + cb + ct)

def Block.writes {R : ℕ} : Block R → Finset (Fin R)
  | .pure code => code.writes
  | .coin r => {r}
  | .seq a b | .branch _ a b => a.writes ∪ b.writes
  | .loop _ body => body.writes

theorem BlockExec.frame {R : ℕ} {tape : ℕ → Fin 2} {code : Block R}
    {s t : Machine.Store R} {oa ob cost : ℕ} (he : BlockExec tape code s oa t ob cost)
    (r : Fin R) (hr : r ∉ code.writes) : t r = s r := by
  induction he with
  | pure he offset => exact he.frame r hr
  | coin d s offset =>
    have hn : r ≠ d := by simpa only [Block.writes, Finset.mem_singleton] using hr
    exact Function.update_of_ne hn _ _
  | seq ha hb iha ihb =>
    simp only [Block.writes, Finset.mem_union, not_or] at hr
    exact (ihb hr.2).trans (iha hr.1)
  | branch_nil hz he ih =>
    simp only [Block.writes, Finset.mem_union, not_or] at hr
    exact ih hr.1
  | branch_pair hz he ih =>
    simp only [Block.writes, Finset.mem_union, not_or] at hr
    exact ih hr.2
  | loop_nil => rfl
  | loop_pair hz hb ht ihb iht => exact (iht hr).trans (ihb hr)

theorem BlockExec.offset_bounds {R : ℕ} {tape : ℕ → Fin 2} {code : Block R}
    {s t : Machine.Store R} {oa ob cost : ℕ} (he : BlockExec tape code s oa t ob cost) :
    oa ≤ ob ∧ ob ≤ oa + cost := by
  induction he with
  | pure => omega
  | coin => omega
  | seq ha hb iha ihb => omega
  | branch_nil hz he ih => omega
  | branch_pair hz he ih => omega
  | loop_nil => omega
  | loop_pair hz hb ht ihb iht => omega

end GeneralizedSorting.RandomRAM
