import OptimalSorting.DenseNodeSetup

namespace OptimalSorting.DenseNodeMachine
open Model Incidences Finset GeneralizedSorting.Machine
open CallTrace FiniteProgram Incidences.Array
variable {n : ℕ} {G : Graph n}

def restore : List (Op 76) := [.copy 0 1,.copy 1 72,.clear 2,.pair 2 2 2]
def selected : Code 76 := .seq (opsCode [.copy 72 1,.left 2 0,.copy 0 73])
  (.seq (DeferredListMachine.code.rename (low (by decide))) (opsCode restore))
def output : Code 76 := .branch 2 .skip (.branch 0 (.op (.copy 0 73)) selected)

structure Returned (v : Result (Finset (Edge G))) (s : Store 76) : Prop where
  cap : s 1=Data.unary v.cap
  success : s 2=Data.bit v.value.isSome
  value : ∀ F, v.value=some F → s 0=edges F

theorem selected_exec (F : Finset (Edge G)) (pred : Edge G → Bool) (D cap : ℕ) (U : Finset ℕ)
    (s : Store 76) (h73 : s 73=edges F)
    (h0 : s 0=SearchPassMachine.encode (predictArray F pred D) (some U)) (h1 : s 1=Data.unary cap) :
    let a := predictArray F pred D
    ∃ t c, Exec selected s t c ∧ c≤19*F.card+26 ∧ t 0=edges (DenseNode.hold a (some U)) ∧
      t 1=Data.unary cap ∧ t 2=Data.bit true := by
  let a := predictArray F pred D
  let ops : List (Op 76) := [.copy 72 1,.left 2 0,.copy 0 73]
  let d := opsRun ops s
  have hd : Exec (opsCode ops) s d 7 := opsCode_exec ..
  let drop := fun e : Edge G => decide (a.edges.idxOf e∈U)
  have data : d 0=CellScanMachine.listData OrderArcMachine.edgeData a.edges :=
    h73.trans ((edges_eq F).trans (PredictionOutputMachine.edge_data _))
  have mask : d 2=CellScanMachine.listData (fun e => Data.bit (drop e)) a.edges := by
    change (s 0).left=_
    rw [h0]; exact DeferredListMachine.edgeMask a U
  obtain ⟨u,c,hu,hc,u1⟩ := DeferredListMachine.code_exec OrderArcMachine.edgeData drop a.edges
    (d ∘ low (r:=8) (by decide)) data mask
  obtain ⟨b,hb,r⟩ := hu.rename _ (low_inj _) d rfl
  let t := opsRun restore b
  have ht : Exec (opsCode restore) b t 9 := opsCode_exec ..
  have hlen : a.edges.length=F.card := edgeList_length F
  have held : DenseNode.hold a (some U) = a.physicalSet (a.allSlots \ U) := by
    simp [DenseNode.hold,Partial.finish,restrictOutput,deferred]
  refine ⟨t,_,Exec.seq hd (Exec.seq hb ht),by omega,?_,(hb.frame 72 (by decide)).trans h1,rfl⟩
  rw [held,edges_eq,PredictionOutputMachine.edge_data,← DeferredListMachine.pending_list]
  exact (congrFun r 1).trans u1

theorem output_exec (F : Finset (Edge G)) (pred : Edge G → Bool) (D : ℕ) (v : Result (Option (Finset ℕ))) (s : Store 76)
    (hf : s 73=edges F)
    (h1 : s 1=Data.unary v.cap) (h2 : s 2=Data.bit v.value.isSome)
    (h0 : ∀ x, v.value=some x → s 0=SearchPassMachine.encode (predictArray F pred D) x) :
    ∃ t c, Exec output s t c ∧ c≤19*F.card+28 ∧ Returned (v.map (DenseNode.hold (predictArray F pred D))) t := by
  let a := predictArray F pred D
  cases hx : v.value with
  | none =>
    refine ⟨s,_,Exec.branch_nil (by simpa [hx,Data.bit] using h2) (.skip s),by omega,h1,?_,?_⟩
    · simpa [Result.map,hx] using h2
    · simp [Result.map,hx]
  | some x =>
    have hb : s 2=Data.bit true := by simpa [hx] using h2
    cases x with
    | none =>
      have he := Exec.branch_pair (a:=Code.skip) hb (Exec.branch_nil (b:=selected) (h0 _ hx) (Exec.op (.copy 0 73) s))
      refine ⟨_,_,he,by omega,h1,by simpa [Result.map,hx,Op.apply] using hb,?_⟩
      intro U hu
      have eq : U=F := by simpa [Result.map,hx,DenseNode.hold,restrictOutput,Partial.finish_failure] using hu.symm
      subst U; exact hf
    | some U =>
      obtain ⟨t,c,ht,hc,t0,t1,t2⟩ := selected_exec F pred D v.cap U s hf (h0 _ hx) h1
      have he := Exec.branch_pair (a:=Code.skip) hb (Exec.branch_pair (a:=.op (.copy 0 73)) (h0 _ hx) ht)
      refine ⟨t,_,he,by omega,t1,by simpa [Result.map,hx] using t2,?_⟩
      rintro Y hy
      obtain rfl : DenseNode.hold a (some U)=Y := by simpa [Result.map,hx] using hy
      exact t0

end OptimalSorting.DenseNodeMachine
