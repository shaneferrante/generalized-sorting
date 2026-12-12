import OptimalSorting.StageArithmetic

namespace OptimalSorting.ParameterProgram
open GeneralizedSorting.Machine StageArithmetic
variable {r : ℕ}

structure Instruction (r : ℕ) where
  op : Operator
  dst : Fin r
  lhs : Fin r
  rhs : Fin r

abbrev Values (r : ℕ) := Fin r → ℕ
def slot (j : Fin r) : Fin (30+r) := ⟨30+j.val,Nat.add_lt_add_left j.isLt _⟩
def scratch : Fin 30 → Fin (30+r) := Fin.castLE (Nat.le_add_right ..)
theorem scratch_inj : Function.Injective (scratch (r:=r)) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin (30+r) => j.val) e)
theorem slot_inj : Function.Injective (slot (r:=r)) := by
  intro i j h
  have hh := congrArg Fin.val h
  simp only [slot,Nat.add_right_inj] at hh
  exact Fin.ext hh

def Represents (s : Store (30+r)) (a : Values r) := ∀ j, s (slot j) = Data.unary (a j)
def Instruction.output (p : Instruction r) (a : Values r) := p.op.value (a p.lhs) (a p.rhs)
def Instruction.update (p : Instruction r) (a : Values r) : Values r := fun j =>
  if j=p.dst then p.output a else a j
def Instruction.load (p : Instruction r) : List (Op (30+r)) := [.copy (scratch 0) (slot p.lhs),.copy (scratch 1) (slot p.rhs)]
def Instruction.code (p : Instruction r) := Code.seq (opsCode p.load) (.seq (p.op.code.rename scratch) (.op (.copy (slot p.dst) (scratch 4))))
def Instruction.cost (p : Instruction r) (a : Values r) := bound (a p.lhs) (a p.rhs) (p.output a)+8

private theorem disjoint (j : Fin r) (k : Fin 30) : slot j ≠ scratch k := by
  intro h; have hh := congrArg Fin.val h
  change 30+j.val=k.val at hh
  omega

theorem Instruction.exec (p : Instruction r) (s : Store (30+r)) (a : Values r) (hs : Represents s a) :
    ∃ t c, Exec p.code s t c ∧ c ≤ p.cost a ∧ Represents t (p.update a) := by
  let d := opsRun p.load s
  have hd : Exec (opsCode p.load) s d 5 := opsCode_exec ..
  have keep (j : Fin r) : d (slot j) = s (slot j) := by
    simp [d,Instruction.load,opsRun,Op.apply,disjoint]
  obtain ⟨u,c,hu,hc,u4⟩ := p.op.exec (a p.lhs) (a p.rhs) (d ∘ scratch)
    (by simpa [d,Instruction.load,opsRun,Op.apply,scratch,Function.comp_apply] using hs p.lhs)
    (by change d (scratch 1) = _; simpa [d,Instruction.load,opsRun,Op.apply,disjoint] using hs p.rhs)
  obtain ⟨g,hg,rep⟩ := hu.rename _ scratch_inj d rfl
  let out := (Op.copy (slot p.dst) (scratch 4)).apply g
  have ho : Exec (.op (.copy (slot p.dst) (scratch 4))) g out 1 := .op _ _
  refine ⟨out,_,Exec.seq hd (Exec.seq hg ho),by unfold cost output; omega,?_⟩
  intro j
  by_cases eq : j=p.dst
  · subst j
    simpa [out,Op.apply,update,output,Function.comp_apply] using (congrFun rep 4).trans u4
  · have ne : slot j ≠ slot p.dst := fun h => eq (slot_inj h)
    have frame : slot j ∉ (p.op.code.rename scratch).writes := by
      rw [Code.rename_writes]
      rintro hm
      obtain ⟨k,_,eq⟩ := Finset.mem_image.mp hm
      exact disjoint j k eq.symm
    simpa [out,Op.apply,ne,update,eq] using (hg.frame _ frame).trans ((keep j).trans (hs j))

def run (a : Values r) : List (Instruction r) → Values r
  | [] => a
  | p::ps => run (p.update a) ps

def code : List (Instruction r) → Code (30+r)
  | [] => .skip
  | p::ps => .seq p.code (code ps)

def cost (a : Values r) : List (Instruction r) → ℕ
  | [] => 1
  | p::ps => 1+p.cost a+cost (p.update a) ps

theorem code_exec (ps : List (Instruction r)) (a : Values r) (s : Store (30+r)) (hs : Represents s a) :
    ∃ t c, Exec (code ps) s t c ∧ c≤cost a ps ∧ Represents t (run a ps) := by
  induction ps generalizing a s with
  | nil => exact ⟨s,1,.skip _,le_rfl,hs⟩
  | cons p ps ih =>
    obtain ⟨u,c,hu,hc,hs'⟩ := p.exec s a hs
    obtain ⟨t,k,ht,hk,hr⟩ := ih _ u hs'
    exact ⟨t,_,.seq hu ht,by dsimp only [cost]; omega,hr⟩

end OptimalSorting.ParameterProgram
