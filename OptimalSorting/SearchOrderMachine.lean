import OptimalSorting.PrecedenceMatrix

namespace OptimalSorting.SearchOrderMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine
open SparseMark WitnessFilterMachine SearchProgram.Layout PrecedenceMatrixMachine
variable {n : ℕ} {G : Graph n}

structure Inputs (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota : ℕ) (h : Hidden G)
    (s : Store 34) : Prop where
  rows : s 26 = SplitMachine.table a rev
  cols : s 27 = SplitMachine.table a (!rev)
  indices : s 28 = rowData I
  crossTable : s 29 = CrossTableMachine.crossTable a R I hr rev quota h

def low {r : ℕ} (hr : r≤34) : Fin r → Fin 34 := Fin.castLE hr
theorem low_inj {r : ℕ} (hr : r≤34) : Function.Injective (low hr) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 34 => j.val) e)

def enumerate : Code 34 := .seq (.op (.left 6 29)) (.seq (LabelBitmapMachine.code.rename (low (by decide)))
  (.seq (opsCode [.copy 30 1,.copy 0 1]) (lengthCode.rename (low (by decide)))))
def matrixSetup : List (Op 34) := [.copy 20 1,.copy 18 30,.clear 17,.right 19 29,.copy 21 28,.copy 22 27,.copy 23 26]
def buildMatrix : Code 34 := .seq (opsCode matrixSetup) (PrecedenceMatrixMachine.loop.rename (low (by decide)))
def restoreRegs : Fin 5 → Fin 34 := ![0,11,1,17,2]
theorem restore_inj : Function.Injective restoreRegs := by decide
def prepareTopo : Code 34 := .seq (.op (.clear 11)) (.seq (restoreLoop.rename restoreRegs)
  (.seq (opsCode [.copy 12 30,.left 0 29]) (.seq (lengthCode.rename (low (by decide))) (.op (.copy 13 1)))))
def matrix : Code 34 := .seq enumerate (.seq buildMatrix prepareTopo)
def code : Code 34 := .seq matrix (topoCode.rename (low (by decide)))

def idBound (n m : ℕ) := (n+m+1)^2
def enumCost (n m count : ℕ) := count*(14*idBound n m+16)+4*(idBound n m+1)+23
def buildCost (n m count : ℕ) := (idBound n m+1)*(columnCost n m count count+10)+18
def budget (n m count : ℕ) := let M := idBound n m+1
  enumCost n m count+buildCost n m count+6*M+4*count+count*(12*M*M+38*M+46)+30

theorem enumerate_exec (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (hI : I⊆a.allSlots)
    (rev : Bool) (quota : ℕ) (h : Hidden G) (s : Store 34) (hin : Inputs a R I hr rev quota h s) :
    ∃ out c bs, Exec enumerate s out c ∧ c≤enumCost n a.edges.length I.card ∧ out 30 = bitmap bs ∧ out 1 = Data.unary bs.length ∧
      bs.length ≤ idBound n a.edges.length+1 ∧ Represents bs (I.image (a.code (!rev))) := by
  let d := (Op.left (6 : Fin 34) 29).apply s
  have hd : Exec (.op (.left 6 29)) s d 1 := Exec.op _ _
  let Y := I.image (a.code (!rev))
  have bound (j : ℕ) (hj : j∈sortRows Y) : j ≤ idBound n a.edges.length := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ((mem_sort _).mp hj); exact SplitMachine.identifier_bound _ _ (mem_range.mp (hI hx))
  obtain ⟨u,c,bs,hu,hc,h1,hlen,hrep⟩ := LabelBitmapMachine.code_exec (sortRows Y) _ bound (d ∘ low (by decide))
    (by simp [d,Op.apply,Function.comp_apply,low,hin.crossTable,CrossTableMachine.crossTable,Data.left,Y])
  obtain ⟨g,hg,rep⟩ := hu.rename _ (low_inj _) d rfl
  have hg1 : g 1 = bitmap bs := (congrFun rep 1).trans h1
  let b := opsRun [.copy 30 1,.copy 0 1] g
  have hb : Exec (opsCode [.copy 30 1,.copy 0 1]) g b 5 := opsCode_exec ..
  obtain ⟨v,hv,hv1,_⟩ := lengthCode_exec (bs.map Data.bit) (b ∘ low (by decide))
    (by simp [b,opsRun,Op.apply,Function.comp_apply,low,hg1,bitmap])
  obtain ⟨out,ho,hr'⟩ := hv.rename _ (low_inj _) b rfl
  refine ⟨out,_,bs,Exec.seq hd (Exec.seq hg (Exec.seq hb ho)),?_,(ho.frame 30 (by decide)).trans (by simp [b,opsRun,Op.apply,hg1]),
    by simpa using (congrFun hr' 1).trans hv1,hlen,by simpa [sortRows] using hrep⟩
  have hY : Y.card ≤ I.card := card_image_le
  have hm := Nat.mul_le_mul_right (14*idBound n a.edges.length+16) hY
  simp only [sortRows,length_sort] at hc; simp only [List.length_map]; unfold enumCost; omega

theorem build_exec (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (hI : I⊆a.allSlots)
    (rev : Bool) (quota : ℕ) (h : Hidden G) (s : Store 34) (hin : Inputs a R I hr rev quota h s)
    (bs : List Bool) (h30 : s 30 = bitmap bs) (h1 : s 1 = Data.unary bs.length)
    (hlen : bs.length ≤ idBound n a.edges.length+1) (rep : Represents bs (I.image (a.code (!rev)))) :
    let values := cells a I rev bs.length (known a R I hr rev quota h) bs 0
    ∃ out c, Exec buildMatrix s out c ∧ c≤buildCost n a.edges.length I.card ∧ out 17 = Data.list values.reverse := by
  let d := opsRun matrixSetup s
  have hd : Exec (opsCode matrixSetup) s d 15 := opsCode_exec ..
  have hh : PrecedenceMatrixMachine.Inputs a I rev bs.length (d ∘ low (by decide)) := by
    constructor
    · simpa [d,matrixSetup,opsRun,Op.apply,Function.comp_apply,low] using h1
    · simpa [d,matrixSetup,opsRun,Op.apply,Function.comp_apply,low] using hin.indices
    · simpa [d,matrixSetup,opsRun,Op.apply,Function.comp_apply,low] using hin.cols
    · simpa [d,matrixSetup,opsRun,Op.apply,Function.comp_apply,low] using hin.rows
  let T := known a R I hr rev quota h
  have sub (y : ℕ) : T y⊆I.image (a.code rev) := by
    dsimp only [T,known,CrossTableMachine.learned,Array.layout]; split
    · exact inter_subset_left
    · exact empty_subset _
  have rb (y x : ℕ) (hx : x∈T y) : x≤(n+a.edges.length+1)^2 := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (sub y hx); exact SplitMachine.identifier_bound _ _ (mem_range.mp (hI hj))
  obtain ⟨b,c,hb,hc,h17⟩ := PrecedenceMatrixMachine.loop_exec a I hI rev bs.length
    (fun j hj => mem_range.mp (LabelBitmapMachine.true_in_range rep (mem_image_of_mem _ hj))) T rb I.card
    (fun y => (card_le_card (sub y)).trans card_image_le) bs 0 [] _ hh rfl
    (by simp [d,matrixSetup,opsRun,Op.apply,Function.comp_apply,low,h30])
    (by simpa [d,matrixSetup,opsRun,Op.apply,Function.comp_apply,low,hin.crossTable,T] using groups_eq a R I hr rev quota h bs rep)
  obtain ⟨out,ho,rr⟩ := hb.rename _ (low_inj _) d rfl
  have hm := Nat.mul_le_mul_right (columnCost n a.edges.length I.card I.card+10) hlen
  exact ⟨out,_,Exec.seq hd ho,by unfold buildCost; omega,by simpa using (congrFun rr 17).trans h17⟩

theorem prepare_exec (values : List Data) (ys : List ℕ) (rows : Data) (bs : List Bool) (s : Store 34)
    (h17 : s 17 = Data.list values.reverse) (h29 : s 29 = .pair (Data.list (ys.map Data.unary)) rows)
    (h30 : s 30 = bitmap bs) :
    ∃ out c, Exec prepareTopo s out c ∧ c≤6*values.length+4*ys.length+18 ∧
      out 11 = Data.list values ∧ out 12 = bitmap bs ∧ out 13 = Data.unary ys.length := by
  let d := (Op.clear (11 : Fin 34)).apply s
  have hd : Exec (.op (.clear 11)) s d 1 := Exec.op _ _
  obtain ⟨u,hu,_,hu1,_,_⟩ := restoreLoop_exec values.reverse [] (d ∘ restoreRegs) ((hd.frame 17 (by decide)).trans h17) rfl
  obtain ⟨g,hg,rep⟩ := hu.rename _ restore_inj d rfl
  have hg11 : g 11 = Data.list values := by simpa using (congrFun rep 1).trans hu1
  have hg29 := (hg.frame 29 (by decide)).trans ((hd.frame 29 (by decide)).trans h29)
  have hg30 := (hg.frame 30 (by decide)).trans ((hd.frame 30 (by decide)).trans h30)
  let b := opsRun [.copy 12 30,.left 0 29] g
  have hb : Exec (opsCode [.copy 12 30,.left 0 29]) g b 5 := opsCode_exec ..
  obtain ⟨v,hv,hv1,_⟩ := lengthCode_exec (ys.map Data.unary) (b ∘ low (by decide))
    (by simp [b,opsRun,Op.apply,Function.comp_apply,low,hg29,Data.left])
  obtain ⟨f,hf,rf⟩ := hv.rename _ (low_inj _) b rfl
  let out := (Op.copy (13 : Fin 34) 1).apply f
  have ho : Exec (.op (.copy 13 1)) f out 1 := Exec.op _ _
  refine ⟨out,_,Exec.seq hd (Exec.seq hg (Exec.seq hb (Exec.seq hf ho))),?_,
    (ho.frame 11 (by decide)).trans ((hf.frame 11 (by decide)).trans ((hb.frame 11 (by decide)).trans hg11)),
    (ho.frame 12 (by decide)).trans ((hf.frame 12 (by decide)).trans (by simp [b,opsRun,Op.apply,hg30])),
    by simpa [out,Op.apply] using (congrFun rf 1).trans hv1⟩
  simp only [List.length_reverse,List.length_map]; omega

def matrixCost (n m count : ℕ) := enumCost n m count+buildCost n m count+6*(idBound n m+1)+4*count+20

set_option maxRecDepth 10000 in
theorem matrix_exec (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (hI : I⊆a.allSlots)
    (rev : Bool) (quota : ℕ) (h : Hidden G) (s : Store 34) (hin : Inputs a R I hr rev quota h s) :
    let p := a.layout R hr rev quota
    let C := I.image p.col
    let T := known a R I hr rev quota h
    ∃ out c M, Exec matrix s out c ∧ c≤matrixCost n a.edges.length I.card ∧ M ≤ idBound n a.edges.length+1 ∧ C⊆range M ∧
      out 11 = columnsData (directedColumns (SearchPrecedence.edges M p I T)) ∧
      out 12 = bitmap (remainingBits (SearchPrecedence.restrict M C)) ∧ out 13 = Data.unary C.card := by
  let p := a.layout R hr rev quota
  let T := known a R I hr rev quota h
  let C := I.image (a.code (!rev))
  obtain ⟨d,c,bs,hd,hc,d30,d1,hlen,hrep⟩ := enumerate_exec a R I hr hI rev quota h s hin
  have hin' : Inputs a R I hr rev quota h d := ⟨(hd.frame 26 (by decide)).trans hin.rows,
    (hd.frame 27 (by decide)).trans hin.cols,(hd.frame 28 (by decide)).trans hin.indices,(hd.frame 29 (by decide)).trans hin.crossTable⟩
  obtain ⟨g,v,hg,hv,g17⟩ := build_exec a R I hr hI rev quota h d hin' bs d30 d1 hlen hrep
  let values := cells a I rev bs.length T bs 0
  obtain ⟨b,u,hb,hu,b11,b12,b13⟩ := prepare_exec values (sortRows C) _ bs g g17
    ((hg.frame 29 (by decide)).trans hin'.crossTable) ((hg.frame 30 (by decide)).trans d30)
  have off (y : ℕ) (hy : y∉C) : T y = ∅ := by simpa [T,known,CrossTableMachine.learned,p,Array.layout,sortRows,C] using
    (show (if y∈C then I.image (a.code rev) ∩ (p.truth h).good y else ∅) = ∅ from if_neg hy)
  refine ⟨b,_,bs.length,Exec.seq hd (Exec.seq hg hb),?_,hlen,LabelBitmapMachine.true_in_range hrep,
    b11.trans (matrix_data a R I hr rev quota C bs T hrep off),?_,by simpa [sortRows] using b13⟩
  · have hC : C.card≤I.card := card_image_le
    simp only [values,cells_length,sortRows,length_sort] at hu
    unfold matrixCost; omega
  · change b 12 = bitmap (remainingBits (SearchPrecedence.restrict bs.length C))
    rw [remaining_bits,← LabelBitmapMachine.bitmap_eq hrep]; exact b12

set_option maxRecDepth 10000 in
theorem code_exec (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (hI : I⊆a.allSlots)
    (rev : Bool) (quota : ℕ) (h : Hidden G) (s : Store 34) (hin : Inputs a R I hr rev quota h s) :
    let p := a.layout R hr rev quota
    let C := I.image p.col
    let T := known a R I hr rev quota h
    ∃ out c, Exec code s out c ∧ c≤budget n a.edges.length I.card ∧
      out 15 = Data.list (((p.view T).topo I C C.card).map Data.unary) := by
  let p := a.layout R hr rev quota
  let C := I.image p.col
  let T := known a R I hr rev quota h
  obtain ⟨d,c,M,hd,hc,hlen,hsub,d11,d12,d13⟩ := matrix_exec a R I hr hI rev quota h s hin
  obtain ⟨v,l,hv,hl,h15⟩ := SearchPrecedence.topo_exec M p I C T hsub C.card (d ∘ low (by decide)) d11 d12 d13
  obtain ⟨out,ho,r⟩ := hv.rename _ (low_inj _) d rfl
  have hC : C.card ≤ I.card := card_image_le
  have hm : C.card*(12*M*M+38*M+46) ≤
      I.card*(12*(idBound n a.edges.length+1)*(idBound n a.edges.length+1)+38*(idBound n a.edges.length+1)+46) := by gcongr
  exact ⟨out,_,Exec.seq hd ho,by unfold budget matrixCost at *; dsimp only at *; omega,(congrFun r 15).trans h15⟩

end OptimalSorting.SearchOrderMachine
