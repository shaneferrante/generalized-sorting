import GeneralizedSorting.MachineData

namespace GeneralizedSorting.Machine

def Op.rename {R S : ℕ} (f : Fin R → Fin S) : Op R → Op S
  | .clear d => .clear (f d)
  | .copy d a => .copy (f d) (f a)
  | .pair d a b => .pair (f d) (f a) (f b)
  | .left d a => .left (f d) (f a)
  | .right d a => .right (f d) (f a)

def Code.rename {R S : ℕ} (f : Fin R → Fin S) : Code R → Code S
  | .skip => .skip
  | .op instruction => .op (instruction.rename f)
  | .seq a b => .seq (a.rename f) (b.rename f)
  | .branch r a b => .branch (f r) (a.rename f) (b.rename f)
  | .loop r body => .loop (f r) (body.rename f)

theorem Op.rename_projection {R S : ℕ} (f : Fin R → Fin S) (hf : Function.Injective f)
    (op : Op R) (s : Store S) : (op.rename f).apply s ∘ f = op.apply (s ∘ f) := by
  funext i
  cases op <;> simp [rename, apply, Function.comp_def, Function.update_apply, hf.eq_iff]

theorem Exec.rename {R S : ℕ} (f : Fin R → Fin S) (hf : Function.Injective f)
    {code : Code R} {s t : Store R} {cost : ℕ} (he : Exec code s t cost)
    (big : Store S) (hs : big ∘ f = s) :
    ∃ out, Exec (code.rename f) big out cost ∧ out ∘ f = t := by
  induction he generalizing big with
  | skip s => exact ⟨big, Exec.skip _, hs⟩
  | op op s =>
    refine ⟨(op.rename f).apply big, Exec.op _ _, ?_⟩
    rw [op.rename_projection f hf, hs]
  | seq ha hb iha ihb =>
    obtain ⟨mid, hm, hms⟩ := iha big hs
    obtain ⟨out, ho, hos⟩ := ihb mid hms
    exact ⟨out, Exec.seq hm ho, hos⟩
  | @branch_nil r a b s t c hr h ih =>
    obtain ⟨out, ho, hos⟩ := ih big hs
    refine ⟨out, Exec.branch_nil ?_ ho, hos⟩
    exact (congrFun hs r).trans hr
  | @branch_pair r a b s t x y c hr h ih =>
    obtain ⟨out, ho, hos⟩ := ih big hs
    refine ⟨out, Exec.branch_pair (x := x) (y := y) ?_ ho, hos⟩
    exact (congrFun hs r).trans hr
  | @loop_nil r body s hr =>
    refine ⟨big, Exec.loop_nil ?_, hs⟩
    exact (congrFun hs r).trans hr
  | @loop_pair r body s t u x y cb ct hr hb ht ihb iht =>
    obtain ⟨mid, hm, hms⟩ := ihb big hs
    obtain ⟨out, ho, hos⟩ := iht mid hms
    refine ⟨out, Exec.loop_pair (x := x) (y := y) ?_ hm ho, hos⟩
    exact (congrFun hs r).trans hr

def Op.destination {R : ℕ} : Op R → Fin R
  | .clear d | .copy d _ | .pair d _ _ | .left d _ | .right d _ => d

def Code.writes {R : ℕ} : Code R → Finset (Fin R)
  | .skip => ∅
  | .op instruction => {instruction.destination}
  | .seq a b | .branch _ a b => a.writes ∪ b.writes
  | .loop _ body => body.writes

theorem Op.frame {R : ℕ} (op : Op R) (s : Store R) (i : Fin R) (hi : i ≠ op.destination) :
    op.apply s i = s i := by
  cases op <;> simp_all [destination, apply]

theorem Exec.frame {R : ℕ} {code : Code R} {s t : Store R} {cost : ℕ}
    (he : Exec code s t cost) (i : Fin R) (hi : i ∉ code.writes) : t i = s i := by
  induction he with
  | skip => rfl
  | op op s => exact op.frame s i (by simpa [Code.writes] using hi)
  | seq ha hb iha ihb =>
    simp only [Code.writes, Finset.mem_union, not_or] at hi
    exact (ihb hi.2).trans (iha hi.1)
  | branch_nil hr h ih =>
    simp only [Code.writes, Finset.mem_union, not_or] at hi
    exact ih hi.1
  | branch_pair hr h ih =>
    simp only [Code.writes, Finset.mem_union, not_or] at hi
    exact ih hi.2
  | loop_nil => rfl
  | loop_pair hr hb ht ihb iht =>
    exact (iht hi).trans (ihb hi)

end GeneralizedSorting.Machine
