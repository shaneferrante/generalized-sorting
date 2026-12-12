import GeneralizedSorting.QuerySourceCode

namespace GeneralizedSorting.QueryRAM

/-- Compile-time syntax. A base random/pure block is fully inlined. -/
inductive Block (R : ℕ) where
  | base : RandomRAM.Block R → Block R
  | ask : Fin R → Fin R → Fin R → Block R
  | seq : Block R → Block R → Block R
  | branch : Fin R → Block R → Block R → Block R
  | loop : Fin R → Block R → Block R
  deriving DecidableEq, Repr

/-- A source execution certificate. The ask constructor charges endpoint
lengths; the compiler proves at most eight machine instructions per unit.
Scratch/freshness premises are local and must be discharged by the caller. -/
inductive BlockExec {N R : ℕ} (G : Input N) (oracle : Query G → Bool) (tape : ℕ → Fin 2)
    (c x y : Fin R) : Block R → Machine.Store R → ℕ → ℕ → Machine.Store R → ℕ → ℕ → ℕ → Prop
  | base {code s t oa ob queries cost} (he : RandomRAM.BlockExec tape code s oa t ob cost) :
      BlockExec G oracle tape c x y (.base code) s oa queries t ob queries cost
  | ask (q : Query G) (u v r : Fin R) (s : Machine.Store R) (offset queries : ℕ)
      (hu : s u = Machine.Data.unary q.tail.val) (hv : s v = Machine.Data.unary q.head.val)
      (hz : s c = .nil ∧ s x = .nil ∧ s y = .nil)
      (hvs : v ≠ c ∧ v ≠ x) (hrs : r ≠ c ∧ r ≠ x ∧ r ≠ y) :
      BlockExec G oracle tape c x y (.ask u v r) s offset queries
        (Function.update s r (Machine.Data.bit (oracle q))) offset (queries + 1)
        (q.tail.val + q.head.val + 2)
  | seq {a b s mid t oa ob oc qa qb qc ca cb}
      (ha : BlockExec G oracle tape c x y a s oa qa mid ob qb ca)
      (hb : BlockExec G oracle tape c x y b mid ob qb t oc qc cb) :
      BlockExec G oracle tape c x y (.seq a b) s oa qa t oc qc (1 + ca + cb)
  | branch_nil {r a b s t oa ob qa qb cost} (hz : s r = .nil)
      (he : BlockExec G oracle tape c x y a s oa qa t ob qb cost) :
      BlockExec G oracle tape c x y (.branch r a b) s oa qa t ob qb (1 + cost)
  | branch_pair {r a b s t l d oa ob qa qb cost} (hz : s r = .pair l d)
      (he : BlockExec G oracle tape c x y b s oa qa t ob qb cost) :
      BlockExec G oracle tape c x y (.branch r a b) s oa qa t ob qb (1 + cost)
  | loop_nil {r body s offset queries} (hz : s r = .nil) :
      BlockExec G oracle tape c x y (.loop r body) s offset queries s offset queries 1
  | loop_pair {r body s mid t l d oa ob oc qa qb qc cb ct} (hz : s r = .pair l d)
      (hb : BlockExec G oracle tape c x y body s oa qa mid ob qb cb)
      (ht : BlockExec G oracle tape c x y (.loop r body) mid ob qb t oc qc ct) :
      BlockExec G oracle tape c x y (.loop r body) s oa qa t oc qc (1 + cb + ct)

def Block.writes {R : ℕ} : Block R → Finset (Fin R)
  | .base code => code.writes
  | .ask _ _ r => {r}
  | .seq a b | .branch _ a b => a.writes ∪ b.writes
  | .loop _ body => body.writes

theorem BlockExec.frame {N R : ℕ} {G : Input N} {oracle : Query G → Bool} {tape : ℕ → Fin 2}
    {c x y : Fin R} {code : Block R} {s t : Machine.Store R} {oa ob qa qb cost : ℕ}
    (he : BlockExec G oracle tape c x y code s oa qa t ob qb cost)
    (r : Fin R) (hr : r ∉ code.writes) : t r = s r := by
  induction he with
  | base he => exact he.frame r hr
  | ask q u v d s offset queries hu hv hz hvs hrs =>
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

theorem BlockExec.resource_bounds {N R : ℕ} {G : Input N} {oracle : Query G → Bool} {tape : ℕ → Fin 2}
    {c x y : Fin R} {code : Block R} {s t : Machine.Store R} {oa ob qa qb cost : ℕ}
    (he : BlockExec G oracle tape c x y code s oa qa t ob qb cost) :
    oa ≤ ob ∧ ob ≤ oa + cost ∧ qa ≤ qb ∧ qb ≤ qa + cost := by
  induction he with
  | base he => have hh := he.offset_bounds; omega
  | ask => omega
  | seq ha hb iha ihb => omega
  | branch_nil hz he ih => omega
  | branch_pair hz he ih => omega
  | loop_nil => omega
  | loop_pair hz hb ht ihb iht => omega

end GeneralizedSorting.QueryRAM
