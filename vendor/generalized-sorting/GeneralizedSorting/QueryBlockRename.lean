import GeneralizedSorting.QueryTestEdge
import GeneralizedSorting.RandomBlockRename

namespace GeneralizedSorting.QueryRAM

def Block.rename {R S : ℕ} (f : Fin R → Fin S) : Block R → Block S
  | .base code => .base (code.rename f)
  | .ask u v r => .ask (f u) (f v) (f r)
  | .seq a b => .seq (a.rename f) (b.rename f)
  | .branch r a b => .branch (f r) (a.rename f) (b.rename f)
  | .loop r body => .loop (f r) (body.rename f)

theorem Block.rename_writes {R S : ℕ} (f : Fin R → Fin S) (code : Block R) :
    (code.rename f).writes = code.writes.image f := by
  induction code <;> simp_all [Block.rename, Block.writes, RandomRAM.Block.rename_writes, Finset.image_union]

theorem BlockExec.rename {N R S : ℕ} (f : Fin R → Fin S) (hf : Function.Injective f)
    {G : Input N} {oracle : Query G → Bool} {tape : ℕ → Fin 2} {c x y : Fin R}
    {code : Block R} {s t : Machine.Store R} {oa ob qa qb cost : ℕ}
    (he : BlockExec G oracle tape c x y code s oa qa t ob qb cost)
    (big : Machine.Store S) (hs : big ∘ f = s) :
    ∃ out, BlockExec G oracle tape (f c) (f x) (f y) (code.rename f) big oa qa out ob qb cost ∧
      out ∘ f = t := by
  induction he generalizing big with
  | base he =>
    obtain ⟨out, ho, hp⟩ := he.rename f hf big hs
    exact ⟨out, BlockExec.base ho, hp⟩
  | ask q u v r s offset queries hu hv hz hvs hrs =>
    refine ⟨Function.update big (f r) (Machine.Data.bit (oracle q)), ?_, ?_⟩
    · exact BlockExec.ask q (f u) (f v) (f r) big offset queries
        ((congrFun hs u).trans hu) ((congrFun hs v).trans hv)
        ⟨(congrFun hs c).trans hz.1, (congrFun hs x).trans hz.2.1, (congrFun hs y).trans hz.2.2⟩
        ⟨hf.ne hvs.1, hf.ne hvs.2⟩ ⟨hf.ne hrs.1, hf.ne hrs.2.1, hf.ne hrs.2.2⟩
    · funext i
      have hi : big (f i) = s i := congrFun hs i
      simp [Function.update_apply, hf.eq_iff, hi]
  | seq ha hb iha ihb =>
    obtain ⟨mid, hm, hp⟩ := iha big hs
    obtain ⟨out, ho, hq⟩ := ihb mid hp
    exact ⟨out, BlockExec.seq hm ho, hq⟩
  | @branch_nil r a b s t oa ob qa qb cost hr he ih =>
    obtain ⟨out, ho, hp⟩ := ih big hs
    exact ⟨out, BlockExec.branch_nil ((congrFun hs r).trans hr) ho, hp⟩
  | @branch_pair r a b s t l d oa ob qa qb cost hr he ih =>
    obtain ⟨out, ho, hp⟩ := ih big hs
    exact ⟨out, BlockExec.branch_pair ((congrFun hs r).trans hr) ho, hp⟩
  | @loop_nil r body s offset queries hr =>
    exact ⟨big, BlockExec.loop_nil ((congrFun hs r).trans hr), hs⟩
  | @loop_pair r body s mid t l d oa ob oc qa qb qc cb ct hr hb ht ihb iht =>
    obtain ⟨middle, hm, hp⟩ := ihb big hs
    obtain ⟨out, ho, hq⟩ := iht middle hp
    exact ⟨out, BlockExec.loop_pair ((congrFun hs r).trans hr) hm ho, hq⟩

end GeneralizedSorting.QueryRAM
