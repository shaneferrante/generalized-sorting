import OptimalSorting.OrderedCrossMachine

namespace OptimalSorting.UntouchedRowsMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine
open PhysicalCellMachine CellScanMachine SparseMark WitnessFilterMachine SearchProgram.Layout
variable {n : ℕ} {G : Graph n}

def low {r : ℕ} (hr : r≤22) : Fin r → Fin 22 := Fin.castLE hr
theorem low_inj {r : ℕ} (hr : r≤22) : Function.Injective (low hr) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 22 => j.val) e)

def cellSetup : List (Op 22) := [.left 16 15,.right 15 15,.left 10 16]
def addRow : Code 22 := .seq (opsCode [.copy 0 10,.copy 1 17,.clear 2,.pair 2 2 2]) (.seq
  (writeCode.rename (low (by decide))) (.op (.copy 17 1)))
def checkRow : Code 22 := .seq (WitnessProbeMachine.readAt 8 11 |>.rename (low (by decide))) (.branch 11 addRow .skip)
def body : Code 22 := .seq (opsCode cellSetup) (.branch 16 .skip checkRow)
def loop : Code 22 := .loop 15 body

theorem add_exec (bs : List Bool) (u : ℕ) (s : Store 22) (h10 : s 10 = Data.unary u) (h17 : s 17 = bitmap bs) :
    ∃ out, Exec addRow s out (14*u+21) ∧ out 17 = bitmap (set u bs) := by
  let d := opsRun [.copy 0 10,.copy 1 17,.clear 2,.pair 2 2 2] s
  have hd : Exec (opsCode [.copy 0 10,.copy 1 17,.clear 2,.pair 2 2 2]) s d 9 := opsCode_exec ..
  obtain ⟨v,hv,hv1⟩ := write_exec u bs (d ∘ low (by decide))
    (by simp [d,opsRun,Op.apply,low,Function.comp_apply,h10]) (by simp [d,opsRun,Op.apply,low,Function.comp_apply,h17]) rfl
  obtain ⟨g,hg,r⟩ := hv.rename _ (low_inj _) d rfl
  refine ⟨(Op.copy (17 : Fin 22) 1).apply g,?_,by simpa [Op.apply] using (congrFun r 1).trans hv1⟩
  convert Exec.seq hd (Exec.seq hg (Exec.op (.copy 17 1) g)) using 1; omega

theorem check_exec (u : ℕ) (T : Finset ℕ) (touched bs : List Bool) (rep : Represents touched T) (s : Store 22)
    (h8 : s 8 = bitmap touched) (h10 : s 10 = Data.unary u) (h17 : s 17 = bitmap bs) :
    ∃ out c, Exec checkRow s out c ∧ c≤18*u+34 ∧ out 17 = bitmap (if u∈T then bs else set u bs) := by
  obtain ⟨v,hv,h11⟩ := WitnessProbeMachine.read_exec 8 11 (by decide) u (touched.map Data.bit) (s ∘ low (by decide)) h10 h8
  obtain ⟨d,hd,r⟩ := hv.rename _ (low_inj _) s rfl
  have d11 := (congrFun r 11).trans (h11.trans (PredecessorColumnMachine.lookup_bit touched T rep u))
  by_cases hu : u∈T
  · exact ⟨d,_,Exec.seq hd (Exec.branch_pair (by simpa only [decide_eq_true hu] using d11) (Exec.skip d)),
      by omega,by simpa [hu] using (hd.frame 17 (by decide)).trans h17⟩
  · obtain ⟨out,ho,hout⟩ := add_exec bs u d ((hd.frame 10 (by decide)).trans h10) ((hd.frame 17 (by decide)).trans h17)
    exact ⟨out,_,Exec.seq hd (Exec.branch_nil (by simpa only [decide_eq_false hu] using d11) ho),
      by omega,by simpa [hu] using hout⟩

def population (xs : List (Option ℕ)) := (xs.filterMap id).toFinset

theorem loop_exec (xs : List (Option ℕ)) (T : Finset ℕ) (touched : List Bool) (rep : Represents touched T)
    (B : ℕ) (bound : ∀ x∈population xs, x≤B) (bs : List Bool) (S : Finset ℕ) (size : bs.length≤B+1) (repS : Represents bs S)
    (s : Store 22) (h8 : s 8 = bitmap touched) (h15 : s 15 = Data.list (xs.map Data.optionUnary)) (h17 : s 17 = bitmap bs) :
    ∃ out c final, Exec loop s out c ∧ c≤xs.length*(18*B+44)+1 ∧ out 17 = bitmap final ∧
      final.length≤B+1 ∧ Represents final (S ∪ (population xs \ T)) := by
  induction xs generalizing bs S s with
  | nil => exact ⟨s,1,bs,Exec.loop_nil h15,by simp,h17,size,by simpa [population] using repS⟩
  | cons z zs ih =>
    let d := opsRun cellSetup s
    have hd : Exec (opsCode cellSetup) s d 7 := opsCode_exec ..
    have d16 : d 16 = Data.optionUnary z := by simp [d,cellSetup,opsRun,Op.apply,h15,Data.list,Data.left]
    have d15 : d 15 = Data.list (zs.map Data.optionUnary) := by simp [d,cellSetup,opsRun,Op.apply,h15,Data.list,Data.right]
    have d17 := (hd.frame 17 (by decide)).trans h17
    have bt (u : ℕ) (hu : u ∈ population zs) : u≤B := bound u (by cases z <;> simp_all [population])
    obtain ⟨g,v,bs1,S1,hg,hv,g17,r1,s1,un⟩ : ∃ g v bs1 S1, Exec (.branch 16 .skip checkRow) d g v ∧ v≤18*B+35 ∧
        g 17 = bitmap bs1 ∧ Represents bs1 S1 ∧ bs1.length≤B+1 ∧
        S1 ∪ (population zs \ T) = S ∪ (population (z::zs) \ T) := by
      cases z with
      | none => exact ⟨d,_,bs,S,Exec.branch_nil d16 (Exec.skip d),by omega,d17,repS,size,by simp [population]⟩
      | some u =>
        have hu := bound u (by simp [population])
        obtain ⟨g,v,hg,hv,g17⟩ := check_exec u T touched bs rep d ((hd.frame 8 (by decide)).trans h8)
          (by simp [d,cellSetup,opsRun,Op.apply,h15,Data.list,Data.optionUnary,Data.left]) d17
        by_cases ht : u∈T
        · refine ⟨g,_,bs,S,Exec.branch_pair d16 hg,by omega,by simpa [ht] using g17,repS,size,?_⟩
          ext j; by_cases he : j=u <;> simp [population,he,ht]
        · refine ⟨g,_,set u bs,insert u S,Exec.branch_pair d16 hg,by omega,by simpa [ht] using g17,rep_set _ _ repS u,by simp [set_length,size,hu],?_⟩
          ext j; by_cases he : j=u <;> simp [population,he,ht]
    have he : Exec body s g (1+7+v) := Exec.seq hd hg
    obtain ⟨out,l,final,ho,hl,hout,hlen,hr⟩ := ih bt bs1 S1 s1 r1 g ((he.frame 8 (by decide)).trans h8) ((hg.frame 15 (by decide)).trans d15) g17
    exact ⟨out,_,final,Exec.loop_pair h15 he ho,by rw [List.length_cons,Nat.succ_mul zs.length]; omega,hout,hlen,un ▸ hr⟩

def occupants (a : Incidences.Array G) (R : Finset ℕ) (rev : Bool) (y : ℕ) :=
  (a.column rev y).map fun j => if j∈R then some (a.code rev j) else none

theorem occupants_data (a : Incidences.Array G) (R : Finset ℕ) (rev : Bool) (y : ℕ) :
    (occupants a R rev y).map Data.optionUnary = ColumnTableMachine.columnValues a R rev y (fun j => Data.unary (a.code rev j)) := by
  simp only [occupants,ColumnTableMachine.columnValues,List.map_map]
  apply List.map_congr_left
  intro j _
  by_cases hj : j∈R <;> simp [hj,ColumnTableMachine.entry,Data.optionUnary]

theorem occupants_set (a : Incidences.Array G) (R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (y : ℕ) :
    population (occupants a R rev y) = a.neighbors R rev y := by
  ext u
  simp only [population,List.mem_toFinset,List.mem_filterMap,List.mem_map,occupants,Array.neighbors,mem_image,mem_filter]
  constructor
  · rintro ⟨_,⟨j,hj,rfl⟩,hu⟩
    have hc := (mem_filter.mp ((mem_sort _).mp hj)).2
    by_cases hR : j∈R
    · exact ⟨j,⟨hR,hc⟩,by simpa [hR] using hu⟩
    · simp [hR] at hu
  · rintro ⟨j,⟨hj,hy⟩,rfl⟩
    exact ⟨_,⟨j,(mem_sort _).mpr (mem_filter.mpr ⟨hr hj,hy⟩),rfl⟩,by simp [hj]⟩

theorem row_bound (a : Incidences.Array G) (R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (y u : ℕ)
    (hu : u ∈ a.neighbors R rev y) : u ≤ (n+a.edges.length+1)^2 := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
  exact SplitMachine.identifier_bound _ _ (mem_range.mp (hr (mem_filter.mp hj).1))

theorem row_count (a : Incidences.Array G) (R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (y : ℕ) :
    (a.neighbors R rev y).card ≤ a.edges.length := by
  exact card_image_le.trans ((card_le_card (filter_subset ..)).trans ((card_le_card hr).trans_eq (card_range ..)))

def prepare : Code 22 := .seq (opsCode [.copy 6 18,.copy 8 20,.copy 9 19]) (ColumnTableMachine.code.rename (low (by decide)))
def collect : Code 22 := .seq (opsCode [.copy 15 13,.copy 8 21,.clear 17]) loop
def enumerate : Code 22 := .seq (.op (.copy 5 17)) (BitmapLabels.code.rename (low (by decide)))
def count : Code 22 := .seq (.op (.copy 0 9)) (lengthCode.rename (low (by decide)))
def code : Code 22 := .seq prepare (.seq collect (.seq enumerate count))

structure Inputs (a : Incidences.Array G) (R : Finset ℕ) (rev : Bool) (y : ℕ) (touched : List Bool) (s : Store 22) : Prop where
  cols : s 18 = SplitMachine.table a (!rev)
  rows : s 19 = SplitMachine.table a rev
  mask : s 20 = liveMask a R
  touchedMask : s 21 = bitmap touched
  key : s 10 = Data.unary y

def budget (n m : ℕ) :=
  let B := (n+m+1)^2
  ColumnTableMachine.budget n m + m*(18*B+44)+17*(B+1)+4*m+50

theorem code_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (y : ℕ)
    (T : Finset ℕ) (touched : List Bool) (rep : Represents touched T) (s : Store 22) (hin : Inputs a R rev y touched s) :
    let U := a.neighbors R rev y \ T
    ∃ out c, Exec code s out c ∧ c ≤ budget n a.edges.length ∧
      out 9 = Data.list ((sortRows U).map Data.unary) ∧ out 1 = Data.unary U.card := by
  let xs := occupants a R rev y
  let B := (n+a.edges.length+1)^2
  let U := a.neighbors R rev y \ T
  have hpop : population xs = a.neighbors R rev y := occupants_set _ _ hr _ _
  let d := opsRun [.copy 6 18,.copy 8 20,.copy 9 19] s
  have hd : Exec (opsCode [.copy 6 18,.copy 8 20,.copy 9 19]) s d 7 := opsCode_exec ..
  obtain ⟨v,c,hv,hc,v13⟩ := ColumnTableMachine.column_exec a R rev y (fun j => Data.unary (a.code rev j)) (d ∘ low (by decide))
    (by simpa [d,opsRun,Op.apply,Function.comp_apply,low] using hin.cols)
    (by simpa [d,opsRun,Op.apply,Function.comp_apply,low] using hin.mask)
    (by simpa [d,opsRun,Op.apply,Function.comp_apply,low] using hin.rows) hin.key
  obtain ⟨g,hg,r⟩ := hv.rename _ (low_inj _) d rfl
  have hp : Exec prepare s g (1+7+c) := Exec.seq hd hg
  have g13 : g 13 = Data.list (xs.map Data.optionUnary) := (congrFun r 13).trans (v13.trans (congrArg Data.list (occupants_data ..).symm))
  let b := opsRun [.copy 15 13,.copy 8 21,.clear 17] g
  have hb : Exec (opsCode [.copy 15 13,.copy 8 21,.clear 17]) g b 7 := opsCode_exec ..
  obtain ⟨f,k,bs,hf,hk,f17,size,hset⟩ := loop_exec xs T touched rep B (fun u hu => row_bound a R hr rev y u (hpop ▸ hu)) [] ∅
    (by simp) (by intro j; simp [atIndex]) b
    (by simpa [b,opsRun,Op.apply] using (hp.frame 21 (by decide)).trans hin.touchedMask)
    (by simp [b,opsRun,Op.apply,g13]) rfl
  have hcollect : Exec collect g f (1+7+k) := Exec.seq hb hf
  have hsorted : BitmapLabels.labels bs 0 = sortRows U := BitmapLabels.sorted_set bs U (by simpa [WitnessFilterMachine.Represents,U,hpop] using hset)
  let z := (Op.copy (5 : Fin 22) 17).apply f
  have hz : Exec (.op (.copy 5 17)) f z 1 := Exec.op _ _
  obtain ⟨v,l,hv,hl,v9⟩ := BitmapLabels.code_exec bs (z ∘ low (by decide)) (by simpa [z,Op.apply,Function.comp_apply,low] using f17)
  obtain ⟨g,hg,r⟩ := hv.rename _ (low_inj _) z rfl
  have he : Exec enumerate f g (1+1+l) := Exec.seq hz hg
  have g9 : g 9 = Data.list ((sortRows U).map Data.unary) := (congrFun r 9).trans (by simpa only [hsorted] using v9)
  let z := (Op.copy (0 : Fin 22) 9).apply g
  have hz : Exec (.op (.copy 0 9)) g z 1 := Exec.op _ _
  obtain ⟨v,hv,v1,_⟩ := lengthCode_exec ((sortRows U).map Data.unary) (z ∘ low (by decide)) (by simpa [z,Op.apply,Function.comp_apply,low] using g9)
  obtain ⟨out,ho,r⟩ := hv.rename _ (low_inj _) z rfl
  have hc' : Exec count g out _ := Exec.seq hz ho
  refine ⟨out,_,Exec.seq hp (Exec.seq hcollect (Exec.seq he hc')),?_,(hc'.frame 9 (by decide)).trans g9,
    by simpa [sortRows] using (congrFun r 1).trans v1⟩
  have hlen : xs.length≤a.edges.length := by
    simpa [xs,occupants,← ColumnTableMachine.original_offsets] using
      (List.length_filter_le (fun j => decide (a.code (!rev) j=y)) (List.range a.edges.length))
  have hm := Nat.mul_le_mul_right (18*B+44) hlen
  have hu := (card_le_card (sdiff_subset : U⊆a.neighbors R rev y)).trans (row_count a R hr rev y)
  change U.card ≤ a.edges.length at hu
  simp only [sortRows,length_sort,List.length_map]
  change _ ≤ ColumnTableMachine.budget n a.edges.length+a.edges.length*(18*B+44)+17*(B+1)+4*a.edges.length+50
  omega

end OptimalSorting.UntouchedRowsMachine
