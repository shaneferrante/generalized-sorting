import OptimalSorting.ColumnDraw
import OptimalSorting.VectorMachine

namespace OptimalSorting.ColumnSamplerMachine
open GeneralizedSorting GeneralizedSorting.Machine RandomRAM SampleCount VectorDraw ColumnDraw

def low : Fin 26 → Fin 30 := Fin.castLE (by decide)
theorem low_inj : Function.Injective low := by decide

def draw : Block 30 := .seq (.pure (.op (.copy 16 26))) (VectorMachine.block.rename low)
def keep : List (Op 30) := [.pair 28 21 28,.right 27 27]
def body : Block 30 := .seq draw (.branch 18 (.pure (.op (.clear 27))) (.pure (opsCode keep)))
def loop : Block 30 := .loop 27 body

def rowData {d k : ℕ} (f : Fin d → Data) (x : Tape k (Fin d)) := Data.list (VectorMachine.items f x)
def rowsData {d k m : ℕ} (f : Fin d → Data) (w : Tape m (Tape k (Fin d))) := List.ofFn (fun j => rowData f (w j))

theorem draw_exec {d : ℕ} (f : Fin d → Data) (tape : ℕ → Fin 2) (k cap i : ℕ) (s : Store 30)
    (h7 : s 7 = Data.unary d) (h14 : s 14 = Data.list (List.ofFn f)) (h15 : s 15 = Data.unary cap)
    (h26 : s 26 = Data.unary k) :
    let r := choices d tape k cap i
    ∃ out c, BlockExec tape draw s i out r.next c ∧ c ≤ VectorMachine.budget d k cap+2 ∧
      out 15 = Data.unary r.cap ∧ out 18 = Data.bit r.value.isSome ∧
      ∀ w, r.value = some w → out 21 = rowData f w := by
  let a := (Op.copy (16 : Fin 30) 26).apply s
  have ha : Exec (.op (.copy 16 26)) s a 1 := Exec.op _ _
  obtain ⟨u,c,hu,hc,h15',h18,h21⟩ := VectorMachine.block_exec f tape k cap i (a ∘ low)
    ((ha.frame 7 (by decide)).trans h7) ((ha.frame 14 (by decide)).trans h14)
    ((ha.frame 15 (by decide)).trans h15) (by simpa [low,Function.comp_apply,a,Op.apply] using h26)
  obtain ⟨out,ho,hr⟩ := hu.rename _ low_inj a rfl
  exact ⟨out,_,BlockExec.seq (.pure ha _) ho,by omega,(congrFun hr 15).trans h15',(congrFun hr 18).trans h18,
    fun w hw => (congrFun hr 21).trans (h21 w hw)⟩

def unitCost (d k T : ℕ) := VectorMachine.budget d k T+10

set_option maxRecDepth 10000 in
theorem loop_exec {d : ℕ} (f : Fin d → Data) (tape : ℕ → Fin 2) (k cap i T : ℕ) (ys acc : List Data)
    (hT : cap+ys.length*k ≤ T) (s : Store 30) (h7 : s 7 = Data.unary d) (h14 : s 14 = Data.list (List.ofFn f))
    (h15 : s 15 = Data.unary cap) (h26 : s 26 = Data.unary k) (h27 : s 27 = Data.list ys)
    (h28 : s 28 = Data.list acc) (h18 : s 18 = Data.bit true) :
    let v := groups d k tape ys.length cap i
    ∃ out c, BlockExec tape loop s i out v.next c ∧ c ≤ ys.length*unitCost d k T+1 ∧
      out 15 = Data.unary v.cap ∧ out 18 = Data.bit v.value.isSome ∧
      ∀ w, v.value = some w → out 28 = Data.list ((rowsData f w).reverse ++ acc) := by
  induction ys generalizing s cap i acc with
  | nil =>
    exact ⟨s,1,BlockExec.loop_nil h27,by simp,h15,h18,fun w _ => by simpa [rowsData] using h28⟩
  | cons y ys ih =>
    let r := choices d tape k cap i
    obtain ⟨b,c,hb,hc,hb15,hb18,hb21⟩ := draw_exec f tape k cap i s h7 h14 h15 h26
    change b 18 = Data.bit r.value.isSome at hb18
    have hm : VectorMachine.budget d k cap ≤ VectorMachine.budget d k T := by
      unfold VectorMachine.budget VectorMachine.unitCost UniformDrawMachine.budget
      gcongr; omega
    have hcap : r.cap ≤ cap+k := VectorDraw.cap_bound .. 
    simp only [List.length_cons,Nat.succ_mul] at hT
    cases hv : r.value with
    | none =>
      have hnil : b 18 = .nil := by simpa [hv,Data.bit] using hb18
      let g := (Op.clear (27 : Fin 30)).apply b
      have hg : Exec (.op (.clear 27)) b g 1 := Exec.op _ _
      have he : BlockExec tape body s i g r.next (1+c+2) :=
        BlockExec.seq hb (BlockExec.branch_nil hnil (.pure hg _))
      have hz : g 27 = .nil := by simp [g,Op.apply]
      simp only [List.length_cons,groups,← show r = choices d tape k cap i from rfl,hv]
      exact ⟨g,_,BlockExec.loop_pair h27 he (BlockExec.loop_nil hz),by rw [Nat.succ_mul]; unfold unitCost; omega,
        (hg.frame 15 (by decide)).trans hb15,(hg.frame 18 (by decide)).trans hnil,by simp⟩
    | some x =>
      let g := opsRun keep b
      have hg : Exec (opsCode keep) b g 5 := opsCode_exec ..
      have hok : b 18 = Data.bit true := by simpa [hv] using hb18
      have he : BlockExec tape body s i g r.next (1+c+6) :=
        BlockExec.seq hb (BlockExec.branch_pair hok (.pure hg _))
      have hb27 := (hb.frame 27 (by decide)).trans h27
      have hb28 := (hb.frame 28 (by decide)).trans h28
      have hg27 : g 27 = Data.list ys := by simp [g,keep,opsRun,Op.apply,hb27,Data.list,Data.right]
      have hg28 : g 28 = Data.list (rowData f x :: acc) := by simp [g,keep,opsRun,Op.apply,hb28,hb21 x hv,Data.list]
      obtain ⟨out,v,ho,hle,ho15,ho18,ho28⟩ := ih r.cap r.next _ (by omega) g
        ((he.frame 7 (by decide)).trans h7) ((he.frame 14 (by decide)).trans h14)
        ((hg.frame 15 (by decide)).trans hb15) ((he.frame 26 (by decide)).trans h26) hg27 hg28
        ((hg.frame 18 (by decide)).trans hok)
      simp only [List.length_cons,groups,← show r = choices d tape k cap i from rfl,hv]
      refine ⟨out,_,BlockExec.loop_pair h27 he ho,?_,ho15,by simpa using ho18,?_⟩
      · rw [Nat.succ_mul]; unfold unitCost at *; omega
      · intro w hw
        obtain ⟨v,hv',rfl⟩ := Option.map_eq_some_iff.mp hw
        simpa [rowsData,List.ofFn_succ] using ho28 v hv'

def restoreRegs : Fin 5 → Fin 30 := ![0,29,1,28,2]
theorem restore_inj : Function.Injective restoreRegs := by decide
def init : List (Op 30) := [.clear 28,.clear 29,.pair 18 29 29]
def block : Block 30 := .seq (.pure (opsCode init)) (.seq loop
  (.branch 18 (.pure .skip) (.pure (restoreLoop.rename restoreRegs))))
def budget (d k m cap : ℕ) := m*(unitCost d k (cap+m*k)+6)+12

set_option maxRecDepth 10000 in
theorem block_exec {d : ℕ} (f : Fin d → Data) (tape : ℕ → Fin 2) (k cap i : ℕ) (ys : List Data)
    (s : Store 30) (h7 : s 7 = Data.unary d) (h14 : s 14 = Data.list (List.ofFn f))
    (h15 : s 15 = Data.unary cap) (h26 : s 26 = Data.unary k) (h27 : s 27 = Data.list ys) :
    let v := groups d k tape ys.length cap i
    ∃ out c, BlockExec tape block s i out v.next c ∧ c ≤ budget d k ys.length cap ∧
      out 15 = Data.unary v.cap ∧ out 18 = Data.bit v.value.isSome ∧
      ∀ w, v.value = some w → out 29 = Data.list (rowsData f w) := by
  let a := opsRun init s
  have ha : Exec (opsCode init) s a 7 := opsCode_exec ..
  obtain ⟨b,c,hb,hc,h15',h18,h28⟩ := loop_exec f tape k cap i _ ys [] le_rfl a
    ((ha.frame 7 (by decide)).trans h7) ((ha.frame 14 (by decide)).trans h14)
    ((ha.frame 15 (by decide)).trans h15) ((ha.frame 26 (by decide)).trans h26)
    ((ha.frame 27 (by decide)).trans h27) rfl rfl
  let v := groups d k tape ys.length cap i
  change b 18 = Data.bit v.value.isSome at h18
  cases hv : v.value with
  | none =>
    have hn : b 18 = .nil := by simpa [hv,Data.bit] using h18
    exact ⟨b,_,BlockExec.seq (.pure ha _) (BlockExec.seq hb (BlockExec.branch_nil hn (.pure (Exec.skip b) _))),
      by unfold budget; rw [Nat.mul_add]; omega,h15',h18,by change ∀ w, v.value = some w → _; simp [hv]⟩
  | some w =>
    have hok : b 18 = Data.bit true := by simpa [hv] using h18
    have hnil : b 29 = .nil := (hb.frame 29 (by decide)).trans (by rfl)
    obtain ⟨u,hu,_,hu1,_,_⟩ := restoreLoop_exec (rowsData f w).reverse [] (b ∘ restoreRegs)
      (by simpa [restoreRegs] using h28 w hv) (by simpa [restoreRegs,Data.list] using hnil)
    obtain ⟨out,ho,hr⟩ := hu.rename _ restore_inj b rfl
    refine ⟨out,_,BlockExec.seq (.pure ha _) (BlockExec.seq hb (BlockExec.branch_pair hok (.pure ho _))),
      ?_,(ho.frame 15 (by decide)).trans h15',(ho.frame 18 (by decide)).trans h18,?_⟩
    · simp only [rowsData,List.length_reverse,List.length_ofFn]; unfold budget; rw [Nat.mul_add]; omega
    · intro z hz
      obtain rfl := Option.some.inj (hv.symm.trans hz)
      simpa using (congrFun hr 1).trans hu1

end OptimalSorting.ColumnSamplerMachine
