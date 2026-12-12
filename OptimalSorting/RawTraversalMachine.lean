import OptimalSorting.TraversalLearnMachine

namespace OptimalSorting.RawTraversalMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine SearchProgram.Layout TraversalStepMachine
variable {n : ℕ} {G : Graph n}

abbrev State := Finset ℕ × Finset ℕ

def step (p : SearchProgram.Layout G) (h : Hidden G) (cap : ℕ) (A T : Finset ℕ) (y : ℕ) : Option State × ℕ :=
  if p.active A T y then
    if A.card < cap then
      let U := p.neighbors y \ T
      (some (insert y A,T ∪ (U ∩ (p.truth h).good y)),U.card)
    else (none,0)
  else (some (A,T),0)

def trace (p : SearchProgram.Layout G) (h : Hidden G) (cap : ℕ) : List ℕ → State → Option (Finset ℕ) × ℕ
  | [],s => (some s.1,0)
  | y::ys,s =>
    let z := step p h cap s.1 s.2 y
    match z.1 with
    | none => (none,z.2)
    | some s' =>
      let tail := trace p h cap ys s'
      (tail.1,z.2+tail.2)

theorem trace_run {α : Type} (p : SearchProgram.Layout G) (h : Hidden G) (cap : ℕ) (ys : List ℕ) (A T : Finset ℕ)
    (failure : Model.Program G α) (finish : Finset ℕ → Model.Program G α) (bits : ℕ → Bool) (i : ℕ) :
    let z := trace p h cap ys (A,T)
    let r := Model.run h bits (z.1.elim failure finish) i
    Model.run h bits (p.raw cap failure finish ys A T) i = ⟨r.value,z.2+r.queries,r.bits⟩ := by
  induction ys generalizing A T with
  | nil => simp [raw,trace,Option.elim]
  | cons y ys ih =>
    by_cases ha : p.active A T y
    · by_cases hk : A.card<cap
      · simp only [raw,step,trace,if_pos ha,if_pos hk,p.learn_run h bits i _ _ sdiff_subset]
        rw [ih]; simp [Nat.add_assoc,Nat.add_comm]
      · simp [raw,trace,step,ha,hk,Option.elim]
    · simpa only [raw,step,trace,if_neg ha,Nat.zero_add] using ih A T

structure Running (a : Incidences.Array G) (R : Finset ℕ) (rev : Bool) (quota K : ℕ) (ys : List ℕ)
    (A T : Finset ℕ) (s : Store 34) : Prop extends Tables a R rev s where
  quotaVal : s 30 = Data.unary quota
  remaining : s 29 = Data.unary (K-A.card)
  todo : s 31 = Data.list (ys.map Data.unary)
  ok : s 32 = Data.bit true
  selected : MaskAt (s 28) A (B n a.edges.length)
  touched : MaskAt (s 27) T (B n a.edges.length)

theorem Running.transport {a : Incidences.Array G} {R : Finset ℕ} {rev : Bool} {quota K : ℕ} {ys : List ℕ}
    {A T : Finset ℕ} {s v : Store 34} (run : Running a R rev quota K ys A T s)
    (he : ∀ j : Fin 34, 22≤j.val → j.val≤32 → j≠26 → v j = s j) : Running a R rev quota K ys A T v :=
  ⟨⟨(he 22 (by decide) (by decide) (by decide)).trans run.rows,(he 23 (by decide) (by decide) (by decide)).trans run.cols,
    (he 24 (by decide) (by decide) (by decide)).trans run.live,(he 25 (by decide) (by decide) (by decide)).trans run.arcs⟩,
    (he 30 (by decide) (by decide) (by decide)).trans run.quotaVal,(he 29 (by decide) (by decide) (by decide)).trans run.remaining,
    (he 31 (by decide) (by decide) (by decide)).trans run.todo,(he 32 (by decide) (by decide) (by decide)).trans run.ok,
    he 28 (by decide) (by decide) (by decide) ▸ run.selected,he 27 (by decide) (by decide) (by decide) ▸ run.touched⟩

def pop : List (Op 34) := [.left 26 31,.right 31 31]
def fail : Block 34 := .base (.pure (opsCode [.clear 31,.clear 32]))
def accept : Block 34 := .seq (.base (.pure (.op (.right 29 29)))) learn
def choose : Block 34 := .branch 29 fail accept
def body : Block 34 := .seq (.base (.pure (opsCode pop))) (.seq (.base (.pure test)) (.branch 2 (.base (.pure .skip)) choose))
def loop : Block 34 := .loop 31 body

def unitCost (n m quota : ℕ) := testCost n m quota+learnCost n m+18

def Next (a : Incidences.Array G) (R : Finset ℕ) (rev : Bool) (quota K : ℕ) (ys : List ℕ) (s : Store 34) : Option State → Prop
  | none => s 31 = .nil ∧ s 32 = .nil
  | some (A,T) => Running a R rev quota K ys A T s

set_option maxRecDepth 20000 in
private theorem test_frame : ∀ j : Fin 34, 22≤j.val → j.val≤32 → j≠26 → j ∉ test.writes := by decide

set_option maxRecDepth 20000 in
theorem body_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota K : ℕ)
    (y : ℕ) (ys : List ℕ) (A T : Finset ℕ) (bound : y≤B n a.edges.length)
    (h : Hidden G) (s : Store 34) (hs : Running a R rev quota K (y::ys) A T s) (tape : ℕ → Fin 2) (i q : ℕ) :
    let z := step (a.layout R hr rev quota) h K A T y
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 body s i q out i (q+z.2) c ∧
      c+1 ≤ unitCost n a.edges.length quota ∧ Next a R rev quota K ys out z.1 := by
  let d := opsRun pop s
  have hd : Exec (opsCode pop) s d 5 := opsCode_exec ..
  have d26 : d 26 = Data.unary y := by simp [d,pop,opsRun,Op.apply,hs.todo,Data.list,Data.left]
  have ds : Running a R rev quota K ys A T d := ⟨⟨hs.rows,hs.cols,hs.live,hs.arcs⟩,hs.quotaVal,hs.remaining,
    by simp [d,pop,opsRun,Op.apply,hs.todo,Data.list,Data.right],hs.ok,hs.selected,hs.touched⟩
  obtain ⟨g,c,hg,hc,g9,g2,_⟩ := test_exec a R hr rev quota y A T d ds.toTables d26 ds.quotaVal ds.touched ds.selected bound
  have gs := ds.transport (fun j ha hb hn => hg.frame j (test_frame j ha hb hn))
  have gy := (hg.frame 26 (by decide)).trans d26
  by_cases ha : (a.layout R hr rev quota).active A T y
  · have hok : g 2 = .pair .nil .nil := by simpa only [decide_eq_true ha] using g2
    by_cases hk : A.card<K
    · have hnum : K-A.card = (K-A.card-1)+1 := by omega
      have h29 : g 29 = .pair .nil (Data.unary (K-A.card-1)) := by rw [gs.remaining,hnum]; rfl
      let b := (Op.right (29 : Fin 34) 29).apply g
      have hb : Exec (.op (.right 29 29)) g b 1 := Exec.op _ _
      obtain ⟨out,l,ho,hl,_,ht,hs'⟩ := learn_exec a R hr rev h quota y A T _ sdiff_subset b ⟨gs.rows,gs.cols,gs.live,gs.arcs⟩ gy bound gs.touched gs.selected g9 tape i q
      have he := BlockExec.seq (.base (.pure hb i)) ho
      have hh : BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 body s i q out i _ _ := BlockExec.seq (.base (.pure hd i)) (BlockExec.seq (.base (.pure hg i))
        (BlockExec.branch_pair hok (BlockExec.branch_pair h29 he)))
      have rr : out 29 = Data.unary (K-(insert y A).card) := by
        rw [card_insert_of_notMem ha.1,ho.frame 29 (by decide)]
        simp [b,Op.apply,h29,Data.right,show K-(A.card+1)=K-A.card-1 by omega]
      simp only [step,if_pos ha,if_pos hk,Next]
      refine ⟨out,_,hh,by unfold unitCost; omega,⟨?_,?_,?_,?_⟩,(he.frame 30 (by decide)).trans gs.quotaVal,rr,
        (he.frame 31 (by decide)).trans gs.todo,(he.frame 32 (by decide)).trans gs.ok,hs',ht⟩
      · exact (he.frame 22 (by decide)).trans gs.rows
      · exact (he.frame 23 (by decide)).trans gs.cols
      · exact (he.frame 24 (by decide)).trans gs.live
      · exact (he.frame 25 (by decide)).trans gs.arcs
    · have h29 : g 29 = .nil := by simpa [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hk),Data.unary] using gs.remaining
      have hf : Exec (opsCode [.clear 31,.clear 32]) g (opsRun [.clear 31,.clear 32] g) 5 := opsCode_exec ..
      simp only [step,if_pos ha,if_neg hk,Nat.add_zero,Next]
      refine ⟨_,_,BlockExec.seq (.base (.pure hd i)) (BlockExec.seq (.base (.pure hg i))
        (BlockExec.branch_pair hok (BlockExec.branch_nil h29 (.base (.pure hf i))))),by unfold unitCost; omega,?_,?_⟩ <;> rfl
  · have hn : g 2 = .nil := by simpa only [decide_eq_false ha] using g2
    simp only [step,if_neg ha,Next,Nat.add_zero]
    exact ⟨g,_,BlockExec.seq (.base (.pure hd i)) (BlockExec.seq (.base (.pure hg i)) (BlockExec.branch_nil hn (.base (.pure (Exec.skip g) i)))),
      by unfold unitCost; omega,gs⟩

def Done (limit : ℕ) (s : Store 34) : Option (Finset ℕ) → Prop
  | none => s 32 = .nil
  | some A => s 32 = Data.bit true ∧ MaskAt (s 28) A limit

theorem loop_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool)
    (quota K : ℕ) (ys : List ℕ) (A T : Finset ℕ) (bound : ∀ y∈ys, y≤B n a.edges.length)
    (h : Hidden G) (s : Store 34) (hs : Running a R rev quota K ys A T s) (tape : ℕ → Fin 2) (i q : ℕ) :
    let z := trace (a.layout R hr rev quota) h K ys (A,T)
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 loop s i q out i (q+z.2) c ∧
      c ≤ ys.length*unitCost n a.edges.length quota+1 ∧ Done (B n a.edges.length) out z.1 := by
  induction ys generalizing s q A T with
  | nil => exact ⟨s,_,BlockExec.loop_nil hs.todo,by simp,hs.ok,hs.selected⟩
  | cons y ys ih =>
    let p := a.layout R hr rev quota
    let z := step p h K A T y
    obtain ⟨g,c,hg,hc,hg'⟩ := body_exec a R hr rev quota K y ys A T (bound _ (by simp)) h s hs tape i q
    change Next a R rev quota K ys g z.1 at hg'
    change BlockExec _ _ _ _ _ _ _ _ _ _ _ _ (q+z.2) _ at hg
    change (∃ out c, BlockExec _ _ _ _ _ _ _ _ _ _ _ _ (q+(trace p h K (y::ys) (A,T)).2) c ∧ _ ∧ Done _ out (trace p h K (y::ys) (A,T)).1)
    have htodo : s 31 = .pair (Data.unary y) (Data.list (ys.map Data.unary)) := hs.todo
    cases hz : z.1 with
    | none =>
      rw [hz] at hg'
      have hl : BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 loop g i (q+z.2) g i (q+z.2) 1 :=
        BlockExec.loop_nil hg'.1
      simp only [trace,← show z = step p h K A T y from rfl,hz]
      exact ⟨g,_,BlockExec.loop_pair htodo hg hl,by rw [List.length_cons,Nat.succ_mul]; omega,hg'.2⟩
    | some st =>
      rcases st with ⟨A',T'⟩
      rw [hz] at hg'
      obtain ⟨out,k,ho,hk,done'⟩ := ih A' T' (fun u hu => bound _ (.tail _ hu)) g hg' (q+z.2)
      simp only [trace,← show z = step p h K A T y from rfl,hz]
      exact ⟨out,_,by simpa only [Nat.add_assoc] using BlockExec.loop_pair htodo hg ho,
        by rw [List.length_cons,Nat.succ_mul]; omega,done'⟩

def init : List (Op 34) := [.clear 27,.clear 28,.clear 32,.pair 32 32 32]
def encodeSet (S : Option (Finset ℕ)) := S.elim Data.nil (fun A => Data.pair (Data.list ((sortRows A).map Data.unary)) .nil)
def output : Code 34 := .branch 32 (.op (.clear 33)) (.seq (.op (.copy 5 28))
  (.seq (BitmapLabels.code.rename (TraversalStepMachine.low (by decide))) (opsCode [.clear 33,.pair 33 9 33])))
def code : Block 34 := .seq (.base (.pure (opsCode init))) (.seq loop (.base (.pure output)))
def budget (n m quota count : ℕ) := count*unitCost n m quota+17*(B n m+1)+38

theorem output_exec (limit : ℕ) (S : Option (Finset ℕ)) (s : Store 34) (hs : Done limit s S) :
    ∃ out c, Exec output s out c ∧ c≤17*(limit+1)+24 ∧ out 33 = encodeSet S := by
  cases S with
  | none => exact ⟨_,_,Exec.branch_nil hs (Exec.op _ _),by omega,rfl⟩
  | some A =>
    obtain ⟨hok,bs,h28,hlen,rep⟩ := hs
    let d := (Op.copy (5 : Fin 34) 28).apply s
    have hd : Exec (.op (.copy 5 28)) s d 1 := Exec.op _ _
    obtain ⟨v,c,hv,hc,v9⟩ := BitmapLabels.code_exec bs (d ∘ TraversalStepMachine.low (by decide))
      (by simpa [d,Op.apply,TraversalStepMachine.low,Function.comp_apply] using h28)
    obtain ⟨g,hg,r⟩ := hv.rename _ (TraversalStepMachine.low_inj _) d rfl
    have h9 : g 9 = Data.list ((sortRows A).map Data.unary) := (congrFun r 9).trans
      (by simpa only [BitmapLabels.sorted_set bs A rep,sortRows] using v9)
    have hf : Exec (opsCode [.clear 33,.pair 33 9 33]) g (opsRun [.clear 33,.pair 33 9 33] g) 5 := opsCode_exec ..
    exact ⟨_,_,Exec.branch_pair hok (Exec.seq hd (Exec.seq hg hf)),by omega,by simp [opsRun,Op.apply,h9,encodeSet,Option.elim]⟩

theorem code_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool)
    (quota K : ℕ) (ys : List ℕ) (bound : ∀ y∈ys, y≤B n a.edges.length)
    (h : Hidden G) (s : Store 34) (hs : Tables a R rev s) (hq : s 30 = Data.unary quota)
    (hK : s 29 = Data.unary K) (hy : s 31 = Data.list (ys.map Data.unary)) (tape : ℕ → Fin 2) (i q : ℕ) :
    let z := trace (a.layout R hr rev quota) h K ys (∅,∅)
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 code s i q out i (q+z.2) c ∧
      c ≤ budget n a.edges.length quota ys.length ∧ out 33 = encodeSet z.1 := by
  let d := opsRun init s
  have hd : Exec (opsCode init) s d 9 := opsCode_exec ..
  have ds : Running a R rev quota K ys ∅ ∅ d := ⟨⟨hs.rows,hs.cols,hs.live,hs.arcs⟩,hq,by simpa using hK,
    hy,rfl,emptyMask _,emptyMask _⟩
  obtain ⟨g,c,hg,hc,hg'⟩ := loop_exec a R hr rev quota K ys ∅ ∅ bound h d ds tape i q
  obtain ⟨out,l,ho,hl,h33⟩ := output_exec _ _ g hg'
  exact ⟨out,_,BlockExec.seq (.base (.pure hd i)) (BlockExec.seq hg (.base (.pure ho i))),by unfold budget; omega,h33⟩

end OptimalSorting.RawTraversalMachine
