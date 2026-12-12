import OptimalSorting.VectorDraw
import GeneralizedSorting.MachineLookup
import GeneralizedSorting.MachineStraightLine

namespace OptimalSorting.VectorMachine
open GeneralizedSorting GeneralizedSorting.Machine GeneralizedSorting.RandomRAM UniformDrawMachine VectorDraw
open SampleCount

def items {d k : ℕ} (f : Fin d → Data) (w : Tape k (Fin d)) := List.ofFn fun j => f (w j)

def onSuccess : Code 26 := .seq (opsCode [.left 0 10,.copy 1 14]) (.seq (lookupCode.rename (small (by decide)))
  (opsCode [.pair 17 2 17,.pair 15 19 15,.right 16 16]))

def onFailure : Code 26 := opsCode [.clear 16,.clear 18]

theorem success_exec {d} (f : Fin d → Data) (x : Fin d) (acc : List Data) (k cap : ℕ) (s : Store 26)
    (h10 : s 10 = Data.optionUnary (some x.val)) (h14 : s 14 = Data.list (List.ofFn f))
    (h17 : s 17 = Data.list acc) (h15 : s 15 = Data.unary cap)
    (h16 : s 16 = Data.unary (k+1)) (h19 : s 19 = .nil) :
    ∃ t, Exec onSuccess s t (4*x.val+17) ∧ t 17 = Data.list (f x :: acc) ∧
      t 15 = Data.unary (cap+1) ∧ t 16 = Data.unary k := by
  let ops : List (Op 26) := [.left 0 10,.copy 1 14]
  let a := opsRun ops s
  have ha : Exec (opsCode ops) s a 5 := opsCode_exec ..
  obtain ⟨u,hu,hu2,_,_⟩ := lookupCode_exec x.val (List.ofFn f) (a ∘ small (by decide))
    (by simp [a,ops,opsRun,Op.apply,h10,Data.optionUnary,Data.left,small,Function.comp_apply])
    (by simp [a,ops,opsRun,Op.apply,h14,small,Function.comp_apply])
  obtain ⟨b,hb,hr⟩ := hu.rename _ (small_inj _) a rfl
  have hb2 : b 2 = f x := (congrFun hr 2).trans (by simpa [List.getElem?_eq_getElem (by simp : x.val < (List.ofFn f).length)] using hu2)
  have hb15 := (hb.frame 15 (by decide)).trans ((ha.frame 15 (by decide)).trans h15)
  have hb16 := (hb.frame 16 (by decide)).trans ((ha.frame 16 (by decide)).trans h16)
  have hb17 := (hb.frame 17 (by decide)).trans ((ha.frame 17 (by decide)).trans h17)
  have hb19 := (hb.frame 19 (by decide)).trans ((ha.frame 19 (by decide)).trans h19)
  let ops' : List (Op 26) := [.pair 17 2 17,.pair 15 19 15,.right 16 16]
  let t := opsRun ops' b
  have ht : Exec (opsCode ops') b t 7 := opsCode_exec ..
  refine ⟨t,?_,by simp [t,ops',opsRun,Op.apply,hb2,hb17,Data.list],
    by simp [t,ops',opsRun,Op.apply,hb15,hb19,Data.unary],
    by simp [t,ops',opsRun,Op.apply,hb16,Data.unary,Data.right]⟩
  have h := Exec.seq ha (Exec.seq hb ht)
  convert h using 1
  omega

def attempt : Block 26 := .seq (.pure (.op (.copy 12 15))) draw
def body : Block 26 := .seq attempt (.branch 10 (.pure onFailure) (.pure onSuccess))
def loop : Block 26 := .loop 16 body
def unitCost (d T : ℕ) := UniformDrawMachine.budget d T + 4*d+22

theorem attempt_exec (d cap : ℕ) (s : Store 26) (h7 : s 7 = Data.unary d) (h15 : s 15 = Data.unary cap)
    (tape : ℕ → Fin 2) (i : ℕ) :
    let r := (boundedUniformProgram d cap).run tape i
    ∃ t c, BlockExec tape attempt s i t r.2 c ∧ c ≤ UniformDrawMachine.budget d cap+2 ∧
      t 10 = Data.optionUnary (r.1.map Fin.val) := by
  let a := (Op.copy (12 : Fin 26) 15).apply s
  have ha : Exec (.op (.copy 12 15)) s a 1 := Exec.op _ _
  obtain ⟨t,c,ht,hc,ho⟩ := draw_exec d cap a ((ha.frame 7 (by decide)).trans h7)
    (by simpa [a,Op.apply] using h15) tape i
  exact ⟨t,_,BlockExec.seq (.pure ha _) ht,by omega,ho⟩

theorem loop_exec {d : ℕ} (f : Fin d → Data) (tape : ℕ → Fin 2) (k cap T i : ℕ) (hT : cap+k ≤ T)
    (acc : List Data) (s : Store 26) (h7 : s 7 = Data.unary d) (h14 : s 14 = Data.list (List.ofFn f))
    (h15 : s 15 = Data.unary cap) (h16 : s 16 = Data.unary k) (h17 : s 17 = Data.list acc)
    (h18 : s 18 = Data.bit true) (h19 : s 19 = .nil) :
    let r := choices d tape k cap i
    ∃ out c, BlockExec tape loop s i out r.next c ∧ c ≤ k*unitCost d T+1 ∧
      out 15 = Data.unary r.cap ∧ out 18 = Data.bit r.value.isSome ∧
      ∀ w, r.value = some w → out 17 = Data.list ((items f w).reverse ++ acc) := by
  induction k generalizing i cap s acc with
  | zero =>
    refine ⟨s,1,BlockExec.loop_nil h16,by simp,h15,h18,?_⟩
    intro w _; simpa [items] using h17
  | succ k ih =>
    let r := (boundedUniformProgram d cap).run tape i
    obtain ⟨b,c,hb,hc,h10⟩ := attempt_exec d cap s h7 h15 tape i
    have hB : UniformDrawMachine.budget d cap ≤ UniformDrawMachine.budget d T := by
      unfold UniformDrawMachine.budget
      gcongr
      omega
    have hb15 := (hb.frame 15 (by decide)).trans h15
    cases hv : r.1 with
    | none =>
      let t := opsRun ([.clear (16 : Fin 26),.clear 18]) b
      have ht : Exec onFailure b t 5 := opsCode_exec .. 
      have hb10 : b 10 = .nil := by change b 10 = Data.optionUnary (r.1.map Fin.val) at h10; simpa [hv,Data.optionUnary] using h10
      have he : BlockExec tape body s i t r.2 (1+c+(1+5)) :=
        BlockExec.seq hb (BlockExec.branch_nil hb10 (.pure ht _))
      have hh : t 16 = .nil := by simp [t,opsRun,Op.apply]
      simp only [choices,← show r = (boundedUniformProgram d cap).run tape i from rfl,hv]
      refine ⟨t,_,BlockExec.loop_pair h16 he (BlockExec.loop_nil hh),?_,(ht.frame 15 (by decide)).trans hb15,?_,?_⟩
      · rw [Nat.succ_mul k (unitCost d T)]; unfold unitCost; omega
      · rfl
      · simp
    | some x =>
      have hb10 : b 10 = Data.optionUnary (some x.val) := by change b 10 = Data.optionUnary (r.1.map Fin.val) at h10; simpa [hv] using h10
      obtain ⟨t,ht,h17',h15',h16'⟩ := success_exec f x acc k cap b hb10 ((hb.frame 14 (by decide)).trans h14)
        ((hb.frame 17 (by decide)).trans h17) hb15 ((hb.frame 16 (by decide)).trans h16) ((hb.frame 19 (by decide)).trans h19)
      have he : BlockExec tape body s i t r.2 (1+c+(1+(4*x.val+17))) :=
        BlockExec.seq hb (BlockExec.branch_pair hb10 (.pure ht _))
      obtain ⟨out,z,hz,hcost,ho15,ho18,ho17⟩ := ih (cap+1) r.2 (by omega) _ t
        ((he.frame 7 (by decide)).trans h7) ((he.frame 14 (by decide)).trans h14)
        h15' h16' h17' ((ht.frame 18 (by decide)).trans ((hb.frame 18 (by decide)).trans h18))
        ((he.frame 19 (by decide)).trans h19)
      simp only [choices,← show r = (boundedUniformProgram d cap).run tape i from rfl,hv]
      refine ⟨out,_,BlockExec.loop_pair h16 he hz,?_,ho15,by simpa using ho18,?_⟩
      · rw [Nat.succ_mul k (unitCost d T)]; unfold unitCost at *; have := x.isLt; omega
      · intro w hw
        obtain ⟨v,hv',rfl⟩ := Option.map_eq_some_iff.mp hw
        simpa [items,List.ofFn_succ] using ho17 v hv'

def restoreRegs : Fin 5 → Fin 26 := ![0,21,1,17,20]
theorem restore_inj : Function.Injective restoreRegs := by decide

def init : List (Op 26) := [.clear 17,.clear 19,.pair 18 19 19,.clear 21]
def block : Block 26 := .seq (.pure (opsCode init)) (.seq loop
  (.branch 18 (.pure .skip) (.pure (restoreLoop.rename restoreRegs))))

def budget (d k cap : ℕ) := k*(unitCost d (cap+k)+6)+14

theorem block_exec {d : ℕ} (f : Fin d → Data) (tape : ℕ → Fin 2) (k cap i : ℕ)
    (s : Store 26) (h7 : s 7 = Data.unary d) (h14 : s 14 = Data.list (List.ofFn f))
    (h15 : s 15 = Data.unary cap) (h16 : s 16 = Data.unary k) :
    let r := choices d tape k cap i
    ∃ out c, BlockExec tape block s i out r.next c ∧ c ≤ budget d k cap ∧
      out 15 = Data.unary r.cap ∧ out 18 = Data.bit r.value.isSome ∧
      ∀ w, r.value = some w → out 21 = Data.list (items f w) := by
  let a := opsRun init s
  have ha : Exec (opsCode init) s a 9 := opsCode_exec ..
  obtain ⟨b,c,hb,hc,hb15,hb18,hb17⟩ := loop_exec f tape k cap (cap+k) i le_rfl [] a
    ((ha.frame 7 (by decide)).trans h7) ((ha.frame 14 (by decide)).trans h14)
    ((ha.frame 15 (by decide)).trans h15) ((ha.frame 16 (by decide)).trans h16) rfl rfl rfl
  let r := choices d tape k cap i
  cases hv : r.value with
  | none =>
    have hn : b 18 = .nil := by change b 18 = Data.bit r.value.isSome at hb18; simpa [hv,Data.bit] using hb18
    refine ⟨b,_,BlockExec.seq (.pure ha i) (BlockExec.seq hb (BlockExec.branch_nil hn (.pure (Exec.skip b) _))),
      ?_,hb15,hb18,?_⟩
    · unfold budget; rw [Nat.mul_add]; omega
    · change ∀ w, r.value = some w → _; simp [hv]
  | some w =>
    have hr : b 17 = Data.list (items f w).reverse := by simpa using hb17 w hv
    have he : b 18 = .pair .nil .nil := by change b 18 = Data.bit r.value.isSome at hb18; simpa [hv,Data.bit] using hb18
    have hn : b 21 = .nil := (hb.frame 21 (by decide)).trans (by rfl)
    obtain ⟨u,hu,_,ho,_,_⟩ := restoreLoop_exec (items f w).reverse [] (b ∘ restoreRegs)
      (by simpa [restoreRegs] using hr) (by simpa [restoreRegs,Data.list] using hn)
    obtain ⟨out,ht,hrep⟩ := hu.rename _ restore_inj b rfl
    refine ⟨out,_,BlockExec.seq (.pure ha i) (BlockExec.seq hb (BlockExec.branch_pair he (.pure ht _))),?_,
      (ht.frame 15 (by decide)).trans hb15,(ht.frame 18 (by decide)).trans hb18,?_⟩
    · simp only [items,List.length_reverse,List.length_ofFn]; unfold budget; rw [Nat.mul_add]; omega
    · intro v h; have eq : w = v := Option.some.inj (hv.symm.trans h); subst v
      simpa using (congrFun hrep 1).trans ho

end OptimalSorting.VectorMachine
