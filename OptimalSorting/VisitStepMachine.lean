import OptimalSorting.VisitStackMachine

namespace OptimalSorting.VisitStackMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open DenseNodeMachine (edges)
open CallTrace
set_option maxRecDepth 20000
variable {n : ℕ} {G : Graph n}

abbrev Segment (h : Hidden G) (bits : ℕ → Bool) := LoopSegment (Repair.graph G) (fun e => e.answer (Repair.hidden h))
  (SamplerWork.coinTape bits) 0 1 13 82 body

structure NodeSpec (S : Finset (Arc n)) (pred : Edge G → Bool) (cut M capMax qMax nodeCost : ℕ) (h : Hidden G) (bits : ℕ → Bool) : Prop where
  exec : ∀ F q cap i asks, q≤qMax → cap≤capMax → ∀ s, DenseNodeMachine.Inputs F S cut q M cap s →
    let v := DenseNodeMachine.result F pred cut q M cap i h bits
    Traces (DenseNode.nodeFilter pred cut q M F) h bits cap i v ∧ i≤v.next ∧
      ∃ t c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 DenseNodeMachine.code
        s i asks t v.next (asks+v.queries) c ∧ c≤nodeCost ∧ DenseNodeMachine.Returned v t

theorem preserve {j : Fin 88} (hj : 76≤j.val) : j∉(DenseNodeMachine.code.rename (low (by decide))).writes := by
  rw [Block.rename_writes]; intro hm; obtain ⟨v,_,rfl⟩ := mem_image.mp hm
  exact Nat.not_le_of_gt v.isLt hj

set_option maxRecDepth 15000 in
theorem public_writes (j : Fin 88) (hj : j=76 ∨ j=78 ∨ j=80 ∨ j=81) : j∉body.writes := by
  have safe : j∉(DenseNodeMachine.code.rename (low (by decide))).writes := preserve (by rcases hj with rfl|rfl|rfl|rfl <;> decide)
  simp only [body,active,Block.writes,RandomRAM.Block.writes,mem_union,not_or]
  rcases hj with rfl|rfl|rfl|rfl <;> exact ⟨by decide,⟨by decide,by decide,safe,by decide⟩,by decide⟩

theorem public_preserved (S : Finset (Arc n)) (cut M : ℕ) (h : Hidden G) (bits : ℕ → Bool)
    {s t : Store 88} {i j a b c : ℕ} (hp : Public S cut M s)
    (run : BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 body s i a t j b c) :
    Public S cut M t :=
  ⟨(run.frame 76 (public_writes _ (by simp))).trans hp.vertices,
   (run.frame 78 (public_writes _ (by simp))).trans hp.direction,
   (run.frame 80 (public_writes _ (by simp))).trans hp.cutoff,
   (run.frame 81 (public_writes _ (by simp))).trans hp.root⟩

theorem pop_exec (tag data rest : Data) (s : Store 88) (hs : s 82=.pair (.pair tag data) rest) :
    let d := opsRun pop s
    Exec (opsCode pop) s d 9 ∧ d 82=rest ∧ d 83=data ∧ d 84=tag := by
  exact ⟨opsCode_exec ..,by simp [pop,opsRun,Op.apply,hs,Data.right],
    by simp [pop,opsRun,Op.apply,hs,Data.left,Data.right],by simp [pop,opsRun,Op.apply,hs,Data.left]⟩

theorem leaf_exec (h : Hidden G) (bits : ℕ → Bool) (S : Finset (Arc n)) (cut M cap i asks : ℕ)
    (rest : Data) (s : Store 88) (pub : Public S cut M s) (hc : s 79=Data.unary cap) (hs : s 82=.pair (visit 0) rest) :
    ∃ t c, Segment h bits s i asks t i asks c ∧ c≤24 ∧ Public S cut M t ∧ t 77=edges (∅ : Finset (Edge G)) ∧
      t 79=Data.unary cap ∧ t 82=rest ∧ t 2=Data.bit true := by
  let d := opsRun pop s
  obtain ⟨hd,d82,d83,d84⟩ := pop_exec .nil .nil rest s hs
  let t := opsRun leaf d
  have ht : Exec (opsCode leaf) d t 7 := opsCode_exec ..
  have run : BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 body s i asks t i asks _ :=
    BlockExec.seq (.base (.pure hd i)) (BlockExec.branch_nil d84 (BlockExec.branch_nil d83 (.base (.pure ht i))))
  exact ⟨t,_,LoopSegment.single hs run,by decide,public_preserved S cut M h bits pub run,
    by simp [t,leaf,opsRun,Op.apply,edges,EdgeMatrixMachine.arcList,edgeList,Data.list],hc,d82,rfl⟩

set_option maxRecDepth 15000 in
theorem join_exec (F J B : Finset (Edge G)) (h : Hidden G) (bits : ℕ → Bool) (S : Finset (Arc n)) (cut M cap i asks : ℕ)
    (rest : Data) (s : Store 88) (pub : Public S cut M s) (hB : s 77=edges B) (hc : s 79=Data.unary cap)
    (hs : s 82=.pair (join F J) rest) :
    ∃ t c, Segment h bits s i asks t i asks c ∧ c≤PhysicalSetMachine.unionBudget n F.card J.card B.card+32 ∧ Public S cut M t ∧
      t 77=edges (F∩(J∪B)) ∧ t 79=Data.unary cap ∧ t 82=rest ∧ t 2=Data.bit true := by
  let d := opsRun pop s
  obtain ⟨hd,d82,d83,d84⟩ := pop_exec (Data.bit true) (.pair (edges F) (edges J)) rest s hs
  obtain ⟨t,c,ht,b,t77,t2⟩ := unite_exec F J B d pub.vertices hB d83
  have run : BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 body s i asks t i asks _ :=
    BlockExec.seq (.base (.pure hd i)) (BlockExec.branch_pair d84 (.base (.pure ht i)))
  exact ⟨t,_,LoopSegment.single hs run,by omega,public_preserved S cut M h bits pub run,
    t77,(ht.frame 79 (by decide)).trans hc,(ht.frame 82 (by decide)).trans d82,t2⟩

structure Next (F : Finset (Edge G)) (k : ℕ) (rest : Data) (v : Result (Finset (Edge G))) (t : Store 88) : Prop where
  cap : t 79=Data.unary v.cap
  flag : t 2=Data.bit v.value.isSome
  stack : t 82=v.value.elim .nil (fun J => .pair (visit k) (.pair (visit k) (.pair (join F J) rest)))
  pending : ∀ J, v.value=some J → t 77=edges (F \ J)

set_option maxRecDepth 15000 in
theorem after_exec (F : Finset (Edge G)) (k : ℕ) (rest : Data) (v : Result (Finset (Edge G))) (s : Store 88)
    (hn : s 76=Data.unary n) (hf : s 77=edges F) (hl : s 83=levels (k+1)) (hs : s 82=rest)
    (ret : DenseNodeMachine.Returned v (s ∘ low (by decide))) (setCost : ℕ)
    (bound : ∀ J : Finset (Edge G), PhysicalSetMachine.budget n F.card J.card+100≤setCost) :
    ∃ t c, Exec after s t c ∧ c+50≤setCost ∧ Next F k rest v t := by
  let a := (Op.copy (79:Fin 88) 1).apply s
  have ha : Exec (.op (.copy 79 1)) s a 1 := .op _ _
  cases hx : v.value with
  | none =>
    have flag : a 2=.nil := by simpa [hx,Data.bit] using ret.success
    have big := bound F
    exact ⟨_,_,Exec.seq ha (Exec.branch_nil flag (Exec.op (.clear 82) a)),by omega,
      ⟨ret.cap,ret.success,by simp [Op.apply,hx],by simp [hx]⟩⟩
  | some J =>
    obtain ⟨t,c,ht,hc,t77,t82,t2⟩ := subtract_exec F J k rest a hn hf (ret.value J hx) hl hs
    have flag : a 2=Data.bit true := by simpa [hx] using ret.success
    have big := bound J
    refine ⟨t,_,Exec.seq ha (Exec.branch_pair flag ht),by omega,
      ⟨(ht.frame 79 (by decide)).trans ret.cap,by simpa [hx] using t2,by simpa [hx] using t82,?_⟩⟩
    intro U hu; obtain rfl := Option.some.inj (hx.symm.trans hu); exact t77

set_option maxRecDepth 15000 in
theorem enter_exec (F : Finset (Edge G)) (k : ℕ) (rest : Data) (S : Finset (Arc n)) (pred : Edge G → Bool)
    (cut M capMax qMax nodeCost setCost cap i asks : ℕ) (h : Hidden G) (bits : ℕ → Bool) (s : Store 88)
    (spec : NodeSpec S pred cut M capMax qMax nodeCost h bits) (hQ : Dense.Q (k+1)≤qMax) (hcap : cap≤capMax)
    (bound : ∀ J : Finset (Edge G), PhysicalSetMachine.budget n F.card J.card+100≤setCost) (pub : Public S cut M s)
    (hf : s 77=edges F) (hc : s 79=Data.unary cap) (hs : s 82=.pair (visit (k+1)) rest) :
    let v := DenseNodeMachine.result F pred cut (Dense.Q (k+1)) M cap i h bits
    Traces (DenseBlock.node pred cut M (k+1) F) h bits cap i v ∧ i≤v.next ∧
      ∃ t c, Segment h bits s i asks t v.next (asks+v.queries) c ∧ c≤nodeCost+setCost ∧ Public S cut M t ∧ Next F k rest v t := by
  let d := opsRun pop s
  obtain ⟨hd,d82,d83,d84⟩ := pop_exec .nil (levels (k+1)) rest s hs
  let a := opsRun pack d
  have ha : Exec (opsCode pack) d a 15 := opsCode_exec ..
  have dpub : Public S cut M d := ⟨pub.vertices,pub.direction,pub.cutoff,pub.root⟩
  have din := prepare_node F S cut M cap k d dpub hf hc d83
  obtain ⟨law,hi,u,c,hu,hcost,ret⟩ := spec.exec F (Dense.Q (k+1)) cap i asks hQ hcap _ din
  obtain ⟨b,hb,r⟩ := hu.rename _ (low_inj _) a rfl
  have ret' : DenseNodeMachine.Returned _ (b ∘ low (by decide)) := r ▸ ret
  obtain ⟨t,l,ht,hl,tr⟩ := after_exec F k rest _ b ((hb.frame 76 (preserve (by decide))).trans pub.vertices)
    ((hb.frame 77 (preserve (by decide))).trans hf) ((hb.frame 83 (preserve (by decide))).trans d83)
    ((hb.frame 82 (preserve (by decide))).trans d82) ret' setCost bound
  have run := BlockExec.seq (.base (.pure hd i)) (BlockExec.branch_nil (b:=.base (.pure unite)) d84
    (BlockExec.branch_pair (a:=.base (.pure (opsCode leaf))) d83 (BlockExec.seq (.base (.pure ha i)) (BlockExec.seq hb (.base (.pure ht _))))))
  exact ⟨@law,hi,t,_,LoopSegment.single hs run,by omega,public_preserved S cut M h bits pub run,tr⟩

end OptimalSorting.VisitStackMachine
