import OptimalSorting.CanonicalPickMachine
import OptimalSorting.CanonicalReplay
import OptimalSorting.TraversalLearnMachine

namespace OptimalSorting.ReplayStepMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine SearchProgram.Layout TraversalStepMachine
variable {n : ℕ} {G : Graph n}

def low {r : ℕ} (h : r≤40) : Fin r → Fin 40 := Fin.castLE h
theorem low_inj {r : ℕ} (h : r≤40) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 40 => j.val) e)

def publicRegisters : List ℕ := [22,23,24,25,30,32,35,36]
structure Public (a : Incidences.Array G) (R I S : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota M : ℕ)
    (known : ℕ → Finset ℕ) (s : Store 40) : Prop where
  tables : Tables a R rev (s ∘ low (by decide))
  quotaVal : s 30 = Data.unary quota
  target : MaskAt (s 32) S (B n a.edges.length)
  matrix : s 35 = columnsData (directedColumns (SearchPrecedence.edges M (a.layout R hr rev quota) I known))
  span : s 36 = Data.unary M

theorem Public.transport {a : Incidences.Array G} {R I S : Finset ℕ} {hr : R⊆a.allSlots} {rev : Bool} {quota M : ℕ}
    {known : ℕ → Finset ℕ} {s out : Store 40} (hp : Public a R I S hr rev quota M known s)
    (he : ∀ j : Fin 40, j.val∈publicRegisters → out j = s j) : Public a R I S hr rev quota M known out :=
  ⟨⟨(he 22 (by decide)).trans hp.tables.rows,(he 23 (by decide)).trans hp.tables.cols,
    (he 24 (by decide)).trans hp.tables.live,(he 25 (by decide)).trans hp.tables.arcs⟩,(he 30 (by decide)).trans hp.quotaVal,
    he 32 (by decide) ▸ hp.target,(he 35 (by decide)).trans hp.matrix,(he 36 (by decide)).trans hp.span⟩

def pick : Code 40 := .seq (.op (.copy 31 36)) (CanonicalPickMachine.code.rename (low (by decide)))

set_option maxRecDepth 20000 in
theorem pick_exec (a : Incidences.Array G) (R I S : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota M : ℕ)
    (A T : Finset ℕ) (known : ℕ → Finset ℕ) (bound : M≤B n a.edges.length+1)
    (hI : I.image (a.code (!rev))⊆range M) (hS : S⊆range M)
    (s : Store 40) (hp : Public a R I S hr rev quota M known s)
    (hA : MaskAt (s 28) A (B n a.edges.length)) (hT : MaskAt (s 27) T (B n a.edges.length)) :
    let p := a.layout R hr rev quota
    ∃ out c, Exec pick s out c ∧ c ≤ CanonicalPickMachine.budget n a.edges.length quota M+2 ∧
      out 4 = Data.optionUnary (CanonicalChoice.first (p.choices known I S A T)) := by
  let d := (Op.copy (31 : Fin 40) 36).apply s
  have hd : Exec (.op (.copy 31 36)) s d 1 := Exec.op _ _
  have hh : CanonicalMasksMachine.Inputs a R rev quota A T S (d ∘ low (by decide)) :=
    ⟨⟨hp.tables.rows,hp.tables.cols,hp.tables.live,hp.tables.arcs⟩,hp.quotaVal,hA,hT,hp.target⟩
  obtain ⟨u,c,hu,hc,u4⟩ := CanonicalPickMachine.code_exec a R I hr rev quota M S A T known bound hI hS _ hh
    (by simp [d,Op.apply,Function.comp_apply,low,hp.span]) hp.matrix
  obtain ⟨out,ho,r⟩ := hu.rename _ (low_inj _) d rfl
  exact ⟨out,_,Exec.seq hd ho,by omega,(congrFun r 4).trans u4⟩

def rowData (S : Finset ℕ) := Data.list ((sortRows S).map Data.unary)
def selectSetup : List (Op 40) := [.left 26 4,.right 37 37]
def select : Block 40 := .seq (.base (.pure (opsCode selectSetup))) (.seq (.base (.pure (untouched.rename (low (by decide)))))
  (.seq (learn.rename (low (by decide))) (.base (.pure (.op (.pair 38 20 38))))))
def selectCost (n m : ℕ) := UntouchedRowsMachine.budget n m+learnCost n m+21

set_option maxRecDepth 20000 in
theorem select_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota k y : ℕ)
    (A T : Finset ℕ) (h : Hidden G) (bound : y≤B n a.edges.length) (acc : List Data)
    (s : Store 40) (tables : Tables a R rev (s ∘ low (by decide))) (h4 : s 4 = Data.optionUnary (some y))
    (hA : MaskAt (s 28) A (B n a.edges.length)) (hT : MaskAt (s 27) T (B n a.edges.length))
    (h37 : s 37 = Data.unary (k+1)) (h38 : s 38 = Data.list acc) (tape : ℕ → Fin 2) (i q : ℕ) :
    let U := a.neighbors R rev y \ T
    let good := U ∩ ((a.layout R hr rev quota).truth h).good y
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 select s i q out i (q+U.card) c ∧
      c ≤ selectCost n a.edges.length ∧ MaskAt (out 28) (insert y A) (B n a.edges.length) ∧
      MaskAt (out 27) (T∪good) (B n a.edges.length) ∧ out 37 = Data.unary k ∧ out 38 = Data.list (rowData good :: acc) := by
  let d := opsRun selectSetup s
  have hd : Exec (opsCode selectSetup) s d 5 := opsCode_exec ..
  have d26 : d 26 = Data.unary y := by simp [d,selectSetup,opsRun,Op.apply,h4,Data.optionUnary,Data.left]
  have d37 : d 37 = Data.unary k := by simp [d,selectSetup,opsRun,Op.apply,h37,Data.unary,Data.right]
  obtain ⟨u,c,hu,hc,u9,_⟩ := untouched_exec a R hr rev T y (d ∘ low (by decide))
    ⟨tables.rows,tables.cols,tables.live,tables.arcs⟩ hT d26
  obtain ⟨g,hg,r⟩ := hu.rename _ (low_inj _) d rfl
  have he := Exec.seq hd hg
  have hh : Tables a R rev (g ∘ low (by decide)) := ⟨(he.frame 22 (by decide)).trans tables.rows,
    (he.frame 23 (by decide)).trans tables.cols,(he.frame 24 (by decide)).trans tables.live,(he.frame 25 (by decide)).trans tables.arcs⟩
  obtain ⟨v,l,hv,hl,v20,v27,v28⟩ := learn_exec a R hr rev h quota y A T _ sdiff_subset _ hh ((hg.frame 26 (by decide)).trans d26)
    bound (by change MaskAt (g 27) _ _; rw [he.frame 27 (by decide)]; exact hT) (by change MaskAt (g 28) _ _; rw [he.frame 28 (by decide)]; exact hA) ((congrFun r 9).trans u9) tape i q
  obtain ⟨f,hf,rr⟩ := hv.rename _ (low_inj _) g rfl
  let out := (Op.pair (38 : Fin 40) 20 38).apply f
  have ho : Exec (.op (.pair 38 20 38)) f out 1 := Exec.op _ _
  let U := a.neighbors R rev y \ T
  let good := U ∩ ((a.layout R hr rev quota).truth h).good y
  have f20 : f 20 = rowData good := (congrFun rr 20).trans v20
  have f38 := (hf.frame 38 (by decide)).trans ((he.frame 38 (by decide)).trans h38)
  exact ⟨out,_,BlockExec.seq (.base (.pure hd i)) (BlockExec.seq (.base (.pure hg i)) (BlockExec.seq hf (.base (.pure ho i)))),
    by unfold selectCost; omega,(show out 28 = v 28 from (ho.frame 28 (by decide)).trans (congrFun rr 28)) ▸ v28,
    (show out 27 = v 27 from (ho.frame 27 (by decide)).trans (congrFun rr 27)) ▸ v27,
    (ho.frame 37 (by decide)).trans ((hf.frame 37 (by decide)).trans ((hg.frame 37 (by decide)).trans d37)),
    by change out 38 = Data.list (rowData good :: acc); simp [out,Op.apply,f38,f20,Data.list]⟩

end OptimalSorting.ReplayStepMachine
