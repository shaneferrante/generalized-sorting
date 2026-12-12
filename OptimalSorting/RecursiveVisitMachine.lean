import OptimalSorting.VisitStepMachine
import OptimalSorting.ReachedCallTrace

namespace OptimalSorting.VisitStackMachine
open Model Incidences Finset GeneralizedSorting.Machine
open DenseNodeMachine (edges)
open CallTrace
variable {n : ℕ} {G : Graph n}

def units : ℕ → ℕ
  | 0 => 1
  | k+1 => 2+units k+units k

theorem units_le (k : ℕ) : units k≤3*Dense.B k := by
  have eq : units k+2=3*Dense.B k := by
    induction k with
    | zero => decide
    | succ k ih => simp only [units,Dense.B,pow_succ] at *; omega
  omega

def joined (F J : Finset (Edge G)) (A : RecursiveProgram.Result (F \ J)) (B : RecursiveProgram.Result A.val) : RecursiveProgram.Result F :=
  ⟨(F∩J)∪B.val,union_subset inter_subset_left (B.property.trans (A.property.trans sdiff_subset))⟩

def children (node : RecursiveProgram.Node G (Edge G)) (k : ℕ) (F J : Finset (Edge G)) :=
  (RecursiveProgram.visit node k (F \ J)).bind (fun A => (RecursiveProgram.visit node k A.val).map (joined F J A))

structure Exit (F : Finset (Edge G)) (rest : Data) (v : Result (RecursiveProgram.Result F)) (s : Store 88) : Prop where
  cap : s 79=Data.unary v.cap
  flag : s 2=Data.bit v.value.isSome
  stack : s 82=v.value.elim .nil (fun _ => rest)
  pending : ∀ Y, v.value=some Y → s 77=edges Y.val

theorem exit_reject {F U : Finset (Edge G)} {a b : Data} {v : Result (RecursiveProgram.Result U)} {s : Store 88}
    (e : Exit U a v s) (hv : v.value=none) : Exit F b (v.reject _) s :=
  ⟨e.cap,by simpa [hv,Result.reject] using e.flag,by simpa [hv,Result.reject] using e.stack,by simp [Result.reject]⟩

theorem exit_prepend {α : Type} {F : Finset (Edge G)} {rest : Data} {v : Result α} {w : Result (RecursiveProgram.Result F)} {s : Store 88}
    (e : Exit F rest w s) : Exit F rest (v.prepend w) s := ⟨e.cap,e.flag,e.stack,e.pending⟩

theorem visit_exec (S : Finset (Arc n)) (pred : Edge G → Bool) (cut M maxCap qMax nodeCost setCost : ℕ)
    (h : Hidden G) (bits : ℕ → Bool) (spec : NodeSpec S pred cut M maxCap qMax nodeCost h bits) (hM : M≤(2*(n+1))^7)
    (setBound : ∀ F J B : Finset (Edge G), PhysicalSetMachine.budget n F.card J.card+100≤setCost ∧
      PhysicalSetMachine.unionBudget n F.card J.card B.card+100≤setCost)
    (k : ℕ) (F : Finset (Edge G)) (cap i asks : ℕ) (rest : Data) (s : Store 88)
    (hq : Dense.Q k≤qMax) (budget : cap+units k*DenseNodeMachine.growth n≤maxCap)
    (pub : Public S cut M s) (hf : s 77=edges F) (hc : s 79=Data.unary cap) (hs : s 82=.pair (visit k) rest) :
    ∃ v : Result (RecursiveProgram.Result F),
      Traces (RecursiveProgram.visit (DenseBlock.node pred cut M) k F) h bits cap i v ∧ i≤v.next ∧
        v.cap≤cap+units k*DenseNodeMachine.growth n ∧
        ∃ t c, Segment h bits s i asks t v.next (asks+v.queries) c ∧ c≤units k*(nodeCost+setCost) ∧
          Public S cut M t ∧ Exit F rest v t := by
  let g := DenseNodeMachine.growth n
  let w := nodeCost+setCost
  let nodes := DenseBlock.node pred cut M
  induction k generalizing F cap i asks rest s with
  | zero =>
    obtain ⟨t,c,run,cost,pub',t77,t79,t82,t2⟩ := leaf_exec h bits S cut M cap i asks rest s pub hc hs
    have big := (setBound F F F).1
    refine ⟨CallTrace.pure ⟨∅,empty_subset _⟩ cap i,@traces_pure _ _ _ _ _ _ _ _,le_rfl,by simp [units,CallTrace.pure],
      t,c,run,by simp only [units,one_mul]; omega,pub',t79,t2,t82,?_⟩
    rintro _ ⟨⟩; exact t77
  | succ k ih =>
    let v := DenseNodeMachine.result F pred cut (Dense.Q (k+1)) M cap i h bits
    have qk := (DenseBlock.scale_mono (Nat.le_succ k)).trans hq
    have total : units (k+1)*g=g+g+units k*g+units k*g := by simp [units,Nat.add_mul,Nat.two_mul]
    have time : units (k+1)*w=w+w+units k*w+units k*w := by simp [units,Nat.add_mul,Nat.two_mul]
    have reserved : cap+(g+g+units k*g+units k*g)≤maxCap := total ▸ budget
    obtain ⟨nodeLaw,hi,a,c,run,hc',pa,sa⟩ := enter_exec F k rest S pred cut M maxCap qMax nodeCost setCost cap i asks h bits s
      spec hq (by omega) (fun J => (setBound F J F).1) pub hf hc hs
    change Next F k rest v a at sa
    have vc : v.cap≤cap+g := DenseNodeMachine.cap_bound F pred cut (Dense.Q (k+1)) M cap i hM h bits
    change Traces (nodes (k+1) F) h bits cap i v at nodeLaw
    change Segment h bits s i asks a v.next (asks+v.queries) c at run
    change i≤v.next at hi
    change c≤w at hc'
    cases hv : v.value with
    | none =>
      have law := @Traces.bind_reject _ _ _ _ _ _ _ _ _ _ nodeLaw hv (children nodes k F)
      refine ⟨v.reject _,@law,hi,?_,a,c,run,?_,pa,sa.cap,?_,?_,?_⟩
      · change v.cap≤cap+units (k+1)*g; rw [total]; omega
      · change c≤units (k+1)*w; rw [time]; omega
      · simpa [hv,Result.reject] using sa.flag
      · simpa [hv,Result.reject] using sa.stack
      · simp [Result.reject]
    | some J =>
      let tail := Data.pair (join F J) rest
      let afterLeft := Data.pair (visit k) tail
      have start : a 82=.pair (visit k) afterLeft := by simpa [hv,afterLeft,tail] using sa.stack
      obtain ⟨u,ulaw,ui,uc,b,d,brun,dc,pb,sb⟩ := ih (F \ J) v.cap v.next (asks+v.queries) afterLeft a qk
        (by change v.cap+units k*g≤maxCap; omega) pa (sa.pending J hv) sa.cap start
      have uk : u.cap≤v.cap+units k*g := uc
      have dt : d≤units k*w := dc
      have ab := run.append brun
      let right := fun A : RecursiveProgram.Result (F \ J) => (RecursiveProgram.visit nodes k A.val).map (joined F J A)
      cases hu : u.value with
      | none =>
        have law₁ := @Traces.bind_reject _ _ _ _ _ _ _ _ _ _ ulaw hu right
        have law := @Traces.bind_reached _ _ _ _ _ _ _ _ _ _ nodeLaw J hv hi (children nodes k F) _ law₁ ui
        refine ⟨v.prepend (u.reject _),@law,hi.trans ui,?_,b,c+d,?_,?_,pb,exit_prepend (exit_reject sb hu)⟩
        · change u.cap≤cap+units (k+1)*g; rw [total]; omega
        · simpa only [Result.prepend,Result.reject,Nat.add_assoc] using ab
        · change c+d≤units (k+1)*w; rw [time]; omega
      | some A =>
        have ready : b 82=.pair (visit k) tail := by simpa [hu,afterLeft] using sb.stack
        obtain ⟨z,zlaw,zi,zc,f,l,frun,lc,pf,sf⟩ := ih A.val u.cap u.next (asks+v.queries+u.queries) tail b qk
          (by change u.cap+units k*g≤maxCap; omega) pb (sb.pending A hu) sb.cap ready
        have zk : z.cap≤u.cap+units k*g := zc
        have lt : l≤units k*w := lc
        let y := z.map (joined F J A)
        have ylaw := @Traces.map _ _ _ _ _ _ _ _ _ _ zlaw (joined F J A)
        have law₁ := @Traces.bind_reached _ _ _ _ _ _ _ _ _ _ ulaw A hu ui right y ylaw zi
        have law := @Traces.bind_reached _ _ _ _ _ _ _ _ _ _ nodeLaw J hv hi (children nodes k F) _ law₁ (ui.trans zi)
        let out := v.prepend (u.prepend y)
        have cost : out.cap≤cap+units (k+1)*g := by change z.cap≤_; rw [total]; omega
        have abc := ab.append frun
        have nquery : asks+out.queries=asks+v.queries+u.queries+z.queries := by simp [out,Result.prepend,y,Result.map,Nat.add_assoc]
        refine ⟨out,@law,hi.trans (ui.trans zi),cost,?_⟩
        cases hz : z.value with
        | none =>
          refine ⟨f,c+d+l,nquery ▸ abc,?_,pf,sf.cap,?_,?_,?_⟩
          · change _≤units (k+1)*w; rw [time]; omega
          · simpa [out,y,Result.map,Result.prepend,hz] using sf.flag
          · simpa [out,y,Result.map,Result.prepend,hz] using sf.stack
          · simp [out,y,Result.map,Result.prepend,hz]
        | some B =>
          have hj : f 82=.pair (join F J) rest := by simpa [hz,tail] using sf.stack
          obtain ⟨t,m,trun,mc,pt,t77,t79,t82,t2⟩ := join_exec F J B.val h bits S cut M z.cap z.next
            (asks+v.queries+u.queries+z.queries) rest f pf (sf.pending B hz) sf.cap hj
          have costJ := (setBound F J B.val).2
          have bsub : B.val⊆F := B.property.trans (A.property.trans sdiff_subset)
          have eq : F∩(J∪B.val)=(joined F J A B).val := by simp [joined,inter_union_distrib_left,inter_eq_right.mpr bsub]
          have hval : out.value=some (joined F J A B) := by simp [out,y,Result.map,Result.prepend,hz]
          refine ⟨t,c+d+l+m,nquery ▸ (abc.append trun),?_,pt,t79,by simpa [hval] using t2,by simpa [hval] using t82,?_⟩
          · change _≤units (k+1)*w; rw [time]; dsimp only [w] at *; omega
          · intro Y hY; obtain rfl := Option.some.inj (hval.symm.trans hY)
            exact eq ▸ t77

end OptimalSorting.VisitStackMachine
