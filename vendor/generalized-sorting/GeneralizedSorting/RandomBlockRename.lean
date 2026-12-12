import GeneralizedSorting.RandomBlocks


namespace GeneralizedSorting.Machine

theorem Op.rename_destination {R S : ℕ} (f : Fin R → Fin S) (op : Op R) :
    (op.rename f).destination = f op.destination := by cases op <;> rfl

theorem Code.rename_writes {R S : ℕ} (f : Fin R → Fin S) (code : Code R) :
    (code.rename f).writes = code.writes.image f := by
  induction code <;> simp_all [Code.rename, Code.writes, Op.rename_destination, Finset.image_union]

end GeneralizedSorting.Machine

namespace GeneralizedSorting.RandomRAM

def Block.rename {R S : ℕ} (f : Fin R → Fin S) : Block R → Block S
  | .pure code => .pure (code.rename f)
  | .coin r => .coin (f r)
  | .seq a b => .seq (a.rename f) (b.rename f)
  | .branch r a b => .branch (f r) (a.rename f) (b.rename f)
  | .loop r body => .loop (f r) (body.rename f)

theorem Block.rename_writes {R S : ℕ} (f : Fin R → Fin S) (code : Block R) :
    (code.rename f).writes = code.writes.image f := by
  induction code <;> simp_all [Block.rename, Block.writes, Machine.Code.rename_writes, Finset.image_union]

theorem BlockExec.rename {R S : ℕ} (f : Fin R → Fin S) (hf : Function.Injective f)
    {tape : ℕ → Fin 2} {code : Block R} {s t : Machine.Store R} {oa ob cost : ℕ}
    (he : BlockExec tape code s oa t ob cost) (big : Machine.Store S) (hs : big ∘ f = s) :
    ∃ out, BlockExec tape (code.rename f) big oa out ob cost ∧ out ∘ f = t := by
  induction he generalizing big with
  | pure he offset =>
    obtain ⟨out, ho, hp⟩ := he.rename f hf big hs
    exact ⟨out, BlockExec.pure ho offset, hp⟩
  | coin r s offset =>
    refine ⟨Function.update big (f r) (Machine.Data.unary (tape offset).val), BlockExec.coin _ _ _, ?_⟩
    funext i
    have hi : big (f i) = s i := congrFun hs i
    simp [Function.update_apply, hf.eq_iff, hi]
  | seq ha hb iha ihb =>
    obtain ⟨mid, hm, hp⟩ := iha big hs
    obtain ⟨out, ho, hq⟩ := ihb mid hp
    exact ⟨out, BlockExec.seq hm ho, hq⟩
  | @branch_nil r a b s t oa ob cost hr he ih =>
    obtain ⟨out, ho, hp⟩ := ih big hs
    exact ⟨out, BlockExec.branch_nil ((congrFun hs r).trans hr) ho, hp⟩
  | @branch_pair r a b s t x y oa ob cost hr he ih =>
    obtain ⟨out, ho, hp⟩ := ih big hs
    exact ⟨out, BlockExec.branch_pair ((congrFun hs r).trans hr) ho, hp⟩
  | @loop_nil r body s offset hr =>
    exact ⟨big, BlockExec.loop_nil ((congrFun hs r).trans hr), hs⟩
  | @loop_pair r body s mid t x y oa ob oc cb ct hr hb ht ihb iht =>
    obtain ⟨middle, hm, hp⟩ := ihb big hs
    obtain ⟨out, ho, hq⟩ := iht middle hp
    exact ⟨out, BlockExec.loop_pair ((congrFun hs r).trans hr) hm ho, hq⟩

end GeneralizedSorting.RandomRAM
