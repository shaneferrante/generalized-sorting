import OptimalSorting.WitnessStepMachine

namespace OptimalSorting.WitnessFilterMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open SampleCount SparseMark SearchProgram.Layout WitnessStepMachine
variable {n : ℕ} {G : Graph n}

def accepted (p : SearchProgram.Layout G) (h : Hidden G) (R : Finset ℕ) {D k : ℕ}
    (slots : ℕ → Mask.Slots G (Fin D)) (t : ℕ) (w : ℕ → Tape k (Fin D)) (j : ℕ) :=
  Mask.bad h (p.slot R) j && negativeMask h slots t w (p.col j)

def charge (p : SearchProgram.Layout G) (h : Hidden G) (R : Finset ℕ) {D k : ℕ}
    (slots : ℕ → Mask.Slots G (Fin D)) (w : ℕ → Tape k (Fin D)) (j : ℕ) :=
  (if (p.slot R j).isSome then 1 else 0) + extra (Mask.bad h (p.slot R) j)
    ((List.ofFn (w (p.col j))).countP (fun z => (slots (p.col j) z).isSome))

def accumulate (accept : ℕ → Bool) : List ℕ → Finset ℕ → Finset ℕ
  | [],I => I
  | j::js,I => accumulate accept js (if accept j then insert j I else I)

/-- Exact charges include repeated real witnesses and repeated mask offsets.
The continuation can use both comparison and coin instructions. -/
theorem maskDraws_run {α : Type} (p : SearchProgram.Layout G) (h : Hidden G) (bits : ℕ → Bool) (i : ℕ)
    (R : Finset ℕ) {D k : ℕ} (slots : ℕ → Mask.Slots G (Fin D)) (t : ℕ) (w : ℕ → Tape k (Fin D))
    (finish : Finset ℕ → Model.Program G α) (js : List ℕ) (I : Finset ℕ) :
    let next := Model.run h bits (finish (accumulate (accepted p h R slots t w) js I)) i
    Model.run h bits (p.maskDraws R slots t w finish js I) i =
      ⟨next.value,(js.map (charge p h R slots w)).sum+next.queries,next.bits⟩ := by
  induction js generalizing I with
  | nil => simp [maskDraws,accumulate]
  | cons j js ih =>
    cases hz : p.slot R j with
    | none => simp [maskDraws,hz,accepted,accumulate,charge,extra,Mask.bad,ih]
    | some pair =>
      obtain ⟨e,b⟩ := pair
      by_cases hh : h.answer e = b
      · simp [maskDraws,hz,Model.run,hh,accepted,accumulate,charge,extra,Mask.bad,ih,Nat.add_comm,Nat.add_left_comm]
      · by_cases hp : 3*t*k ≤ 4*D*CrossCost.hits (Mask.badSet h (slots (p.col j))) (w (p.col j))
        · simp [maskDraws,hz,Model.run,hh,accepted,accumulate,charge,extra,Mask.bad,ih,Mask.tally_run,Mask.count_hits,
            negativeMask,hp,not_lt.mpr hp,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
        · simp [maskDraws,hz,Model.run,hh,accepted,accumulate,charge,extra,Mask.bad,ih,Mask.tally_run,Mask.count_hits,
            negativeMask,hp,Nat.lt_of_not_ge hp,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

def next : Code 35 := opsCode [.left 34 32,.right 32 32]
def body : Block 35 := .seq (.base (.pure next)) WitnessStepMachine.code
def loop : Block 35 := .loop 32 body
def finish : Code 35 := .seq (.op (.copy 5 33)) (.seq (BitmapLabels.code.rename (low (by decide))) (.op (.copy 33 9)))
def code : Block 35 := .seq (.base (.pure (.op (.clear 33)))) (.seq loop (.base (.pure finish)))
def oneCost (n m D t k B : ℕ) := WitnessStepMachine.budget n m D t k B+7
def budget (n m D t k B N : ℕ) := N*oneCost n m D t k B+17*(B+1)+22

def Represents (bs : List Bool) (I : Finset ℕ) := ∀ j, atIndex bs j = true ↔ j∈I

theorem rep_set (bs : List Bool) (I : Finset ℕ) (h : Represents bs I) (j : ℕ) :
    Represents (set j bs) (insert j I) := by
  intro x; simp [set_spec,h x]

set_option maxRecDepth 10000 in
theorem loop_exec (a : Incidences.Array G) (R C : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (quota t : ℕ) {k : ℕ} (w : ℕ → Tape k (Fin a.width)) (covered : a.columns R rev ⊆ C)
    (hC : C ⊆ a.columns a.allSlots rev) (h : Hidden G) (B : ℕ) (js : List ℕ) (bound : ∀ j∈js, j≤B)
    (bs : List Bool) (I : Finset ℕ) (hrep : Represents bs I) (hsize : bs.length ≤ B+1)
    (s : Store 35) (hin : Inputs a R C rev t w s)
    (h32 : s 32 = Data.list (js.map Data.unary)) (h33 : s 33 = bitmap bs) (tape : ℕ → Fin 2) (i q : ℕ) :
    let p := a.layout R hr rev quota
    let slots := a.columnSlot R hr rev quota
    ∃ out c bs', BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 loop s i q out i
      (q+(js.map (charge p h R slots w)).sum) c ∧ c ≤ js.length*oneCost n a.edges.length a.width t k B+1 ∧
      out 33 = bitmap bs' ∧ bs'.length ≤ B+1 ∧ Represents bs' (accumulate (accepted p h R slots t w) js I) := by
  let p := a.layout R hr rev quota
  let slots := a.columnSlot R hr rev quota
  let accept := accepted p h R slots t w
  induction js generalizing bs I q s with
  | nil => exact ⟨s,1,bs,BlockExec.loop_nil h32,by simp,h33,hsize,hrep⟩
  | cons j js ih =>
    let d := opsRun [.left 34 32,.right 32 32] s
    have hd : Exec next s d 5 := opsCode_exec ..
    have hin' : Inputs a R C rev t w d := ⟨(hd.frame 26 (by decide)).trans hin.threshold,(hd.frame 27 (by decide)).trans hin.width,
      (hd.frame 28 (by decide)).trans hin.cols,(hd.frame 29 (by decide)).trans hin.groups,
      (hd.frame 30 (by decide)).trans hin.mask,(hd.frame 31 (by decide)).trans hin.arcs⟩
    obtain ⟨g,c,hg,hc,hg33⟩ := WitnessStepMachine.code_exec a R C hr rev quota t j w covered hC d hin' h bs
      ((hd.frame 33 (by decide)).trans h33) (by simp [d,opsRun,Op.apply,h32,Data.list,Data.left]) tape i q
    let bs1 := if accept j then set j bs else bs
    let I1 := if accept j then insert j I else I
    have hj := bound j (by simp)
    have rep1 : Represents bs1 I1 := by
      cases ha : accept j with
      | false => simpa only [bs1,I1,ha,Bool.false_eq_true,if_false] using hrep
      | true => simpa only [bs1,I1,ha,if_true] using rep_set _ _ hrep j
    have size1 : bs1.length ≤ B+1 := by cases ha : accept j <;> simp [bs1,ha,set_length,hsize,hj]
    have he : BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 body s i q g i
        (q+charge p h R slots w j) (1+5+c) := by
      simpa only [charge,Nat.add_assoc,p,slots,Array.layout] using BlockExec.seq (.base (.pure hd i)) hg
    have keep (reg : Fin 35) (hw : reg ∉ body.writes) := he.frame reg hw
    have hing : Inputs a R C rev t w g := ⟨(keep 26 (by decide)).trans hin.threshold,(keep 27 (by decide)).trans hin.width,
      (keep 28 (by decide)).trans hin.cols,(keep 29 (by decide)).trans hin.groups,
      (keep 30 (by decide)).trans hin.mask,(keep 31 (by decide)).trans hin.arcs⟩
    obtain ⟨out,v,final,ho,hv,hout,hlen,hI⟩ := ih (fun z hz => bound z (.tail _ hz)) bs1 I1 rep1 size1 g hing
      ((hg.frame 32 (by decide)).trans (by simp [d,opsRun,Op.apply,h32,Data.list,Data.right])) hg33 _
    have hh := BlockExec.loop_pair (r := (32 : Fin 35)) (show s 32 = .pair (Data.unary j) (Data.list (js.map Data.unary)) from h32) he ho
    refine ⟨out,1+(1+5+c)+v,final,?_,?_,hout,hlen,hI⟩
    · simpa only [List.map_cons,List.sum_cons,Nat.add_assoc,p,slots] using hh
    · have hmono : WitnessStepMachine.budget n a.edges.length a.width t k j ≤ WitnessStepMachine.budget n a.edges.length a.width t k B := by
        unfold WitnessStepMachine.budget WitnessProbeMachine.budget markBudget; gcongr
      simp only [List.length_cons,Nat.succ_mul,oneCost] at hv ⊢; omega

theorem finish_exec (bs : List Bool) (I : Finset ℕ) (hr : Represents bs I) (s : Store 35) (h33 : s 33 = bitmap bs) :
    ∃ out c, Exec finish s out c ∧ c ≤ 17*bs.length+17 ∧ out 33 = Data.list ((sortRows I).map Data.unary) := by
  let d := (Op.copy (5 : Fin 35) 33).apply s
  have hd : Exec (.op (.copy 5 33)) s d 1 := Exec.op _ _
  obtain ⟨u,c,hu,hc,h9⟩ := BitmapLabels.code_exec bs (d ∘ low (by decide)) (by simp [d,Op.apply,Function.comp_apply,low,h33])
  obtain ⟨g,hg,hrep⟩ := hu.rename _ (low_inj _) d rfl
  exact ⟨_,_,Exec.seq hd (Exec.seq hg (Exec.op (.copy 33 9) g)),by omega,
    by simpa [Op.apply,BitmapLabels.sorted_set bs I hr,sortRows] using (congrFun hrep 9).trans h9⟩

theorem code_exec (a : Incidences.Array G) (R C : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (quota t : ℕ) {k : ℕ} (w : ℕ → Tape k (Fin a.width)) (covered : a.columns R rev ⊆ C)
    (hC : C ⊆ a.columns a.allSlots rev) (h : Hidden G) (B : ℕ) (js : List ℕ) (bound : ∀ j∈js, j≤B)
    (s : Store 35) (hin : Inputs a R C rev t w s)
    (h32 : s 32 = Data.list (js.map Data.unary)) (tape : ℕ → Fin 2) (i q : ℕ) :
    let p := a.layout R hr rev quota
    let slots := a.columnSlot R hr rev quota
    let I := accumulate (accepted p h R slots t w) js ∅
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 code s i q out i
      (q+(js.map (charge p h R slots w)).sum) c ∧ c ≤ budget n a.edges.length a.width t k B js.length ∧
      out 33 = Data.list ((sortRows I).map Data.unary) := by
  let d := (Op.clear (33 : Fin 35)).apply s
  have hd : Exec (.op (.clear 33)) s d 1 := Exec.op _ _
  have hin' : Inputs a R C rev t w d := ⟨(hd.frame 26 (by decide)).trans hin.threshold,(hd.frame 27 (by decide)).trans hin.width,
    (hd.frame 28 (by decide)).trans hin.cols,(hd.frame 29 (by decide)).trans hin.groups,
    (hd.frame 30 (by decide)).trans hin.mask,(hd.frame 31 (by decide)).trans hin.arcs⟩
  obtain ⟨g,c,bs,hg,hc,hg33,hlen,hbs⟩ := loop_exec a R C hr rev quota t w covered hC h B js bound [] ∅
    (by intro j; simp [atIndex]) (by simp) d hin' ((hd.frame 32 (by decide)).trans h32) rfl tape i q
  obtain ⟨out,v,ho,hv,ho33⟩ := finish_exec bs _ hbs g hg33
  exact ⟨out,_,BlockExec.seq (.base (.pure hd i)) (BlockExec.seq hg (.base (.pure ho i))),by unfold budget; omega,ho33⟩

theorem accumulate_eq (accept : ℕ → Bool) (js : List ℕ) (S : Finset ℕ) :
    accumulate accept js S = S ∪ js.toFinset.filter (fun x => accept x) := by
  induction js generalizing S with
  | nil => simp [accumulate]
  | cons j js ih => cases hh : accept j <;> simp [accumulate,hh,ih,filter_insert]

end OptimalSorting.WitnessFilterMachine
