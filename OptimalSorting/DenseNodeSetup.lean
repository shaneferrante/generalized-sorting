import OptimalSorting.PredictionMatrixScan
import OptimalSorting.PartialPredictorRAM

/-! Construct the seeded pair input from physical edges and the provisional
direction matrix, including the density test on the current edge set. -/
namespace OptimalSorting.DenseNodeMachine
open Model Incidences Finset GeneralizedSorting.Machine
open EdgeMatrixMachine (matrix arcList)
set_option maxRecDepth 15000
variable {n : ℕ} {G : Graph n}

def low {r : ℕ} (h : r≤76) : Fin r → Fin 76 := Fin.castLE h
theorem low_inj {r : ℕ} (h : r≤76) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 76 => j.val) e)

def edges (F : Finset (Edge G)) := arcList ((edgeList F).map Subtype.val)
theorem edges_eq (F : Finset (Edge G)) : edges F = QueryListMachine.inputList (edgeList F) := by
  simp only [edges,arcList,QueryListMachine.inputList,List.map_map]; rfl

structure Inputs (F : Finset (Edge G)) (S : Finset (Arc n)) (cut q M cap : ℕ) (s : Store 76) : Prop where
  vertices : s 64=Data.unary n
  scale : s 66=Data.unary q
  root : s 67=Data.unary M
  allowance : s 72=Data.unary cap
  physical : s 73=edges F
  prediction : s 74=matrix S
  cutoff : s 75=Data.unary cut

def positive : Code 76 := .branch 64 (.op (.clear 2)) (.branch 65 (.op (.clear 2)) .skip)
def guard : Code 76 := .seq (opsCode [.copy 7 64,.copy 8 73]) (.seq (WidthMachine.code.rename (low (by decide)))
  (.seq (opsCode [.copy 65 11,.copy 2 11,.copy 21 75]) (.seq (ThresholdMachine.compare.rename (low (by decide))) positive)))

theorem positive_exec (n D cut : ℕ) (s : Store 76) (h64 : s 64=Data.unary n) (h65 : s 65=Data.unary D)
    (h2 : s 2=Data.bit (decide (cut≤D))) :
    ∃ t c, Exec positive s t c ∧ c≤3 ∧ t 2=Data.bit (decide (cut≤D ∧ 0<D ∧ 0<n)) := by
  cases n with
  | zero => exact ⟨_,_,Exec.branch_nil h64 (Exec.op _ s),by decide,by simp [Op.apply,Data.bit]⟩
  | succ n =>
    cases D with
    | zero => exact ⟨_,_,Exec.branch_pair h64 (Exec.branch_nil h65 (Exec.op _ s)),by decide,by simp [Op.apply,Data.bit]⟩
    | succ d => exact ⟨_,_,Exec.branch_pair h64 (Exec.branch_pair h65 (Exec.skip s)),by decide,by simpa using h2⟩

theorem guard_exec (F : Finset (Edge G)) (cut : ℕ) (s : Store 76)
    (hn : s 64=Data.unary n) (hf : s 73=edges F) (hcut : s 75=Data.unary cut) :
    let D := F.card ⌈/⌉ n
    ∃ t c, Exec guard s t c ∧ c≤WidthMachine.budget n F.card+5*D+34 ∧
      t 65=Data.unary D ∧ t 2=Data.bit (decide (cut≤D ∧ 0<D ∧ 0<n)) := by
  let xs := ((edgeList F).map Subtype.val).map SplitMachine.arcData
  let D := F.card ⌈/⌉ n
  have len : xs.length=F.card := by simp [xs,edgeList_length]
  let a := opsRun [.copy 7 64,.copy 8 73] s
  have ha : Exec (opsCode [.copy 7 64,.copy 8 73]) s a 5 := opsCode_exec ..
  obtain ⟨u,c,hu,hc,u11⟩ := WidthMachine.code_exec xs n (a ∘ low (r:=19) (by decide)) (by exact hf) (by exact hn)
  obtain ⟨b,hb,r⟩ := hu.rename _ (low_inj _) a rfl
  rw [len] at hc u11
  let d := opsRun [.copy 65 11,.copy 2 11,.copy 21 75] b
  have hd : Exec (opsCode [.copy 65 11,.copy 2 11,.copy 21 75]) b d 7 := opsCode_exec ..
  have d2 : d 2=Data.unary D := (congrFun r 11).trans u11
  obtain ⟨u,k,hu,hk,u2⟩ := ThresholdMachine.compare_exec cut D (d ∘ low (r:=26) (by decide))
    (by exact (hb.frame 75 (by decide)).trans hcut) (by exact d2)
  obtain ⟨v,hv,r'⟩ := hu.rename _ (low_inj _) d rfl
  have v65 : v 65=Data.unary D := (hv.frame 65 (by decide)).trans d2
  obtain ⟨t,z,ht,hz,t2⟩ := positive_exec n D cut v ((hv.frame 64 (by decide)).trans ((hb.frame 64 (by decide)).trans hn))
    v65 ((congrFun r' 2).trans u2)
  exact ⟨t,_,Exec.seq ha (Exec.seq hb (Exec.seq hd (Exec.seq hv ht))),by dsimp only [D] at *; omega,
    (ht.frame 65 (by decide)).trans v65,t2⟩

def prepare : Code 76 := .seq (opsCode [.copy 8 74,.copy 24 73]) (.seq ((PredictionMatrixScan.code .orient).rename (low (by decide)))
  (.seq (opsCode [.copy 17 22,.copy 71 22,.copy 11 65]) (.seq (SplitMachine.code.rename (low (by decide)))
  (.seq (opsCode [.copy 68 15,.copy 69 18,.copy 0 73]) (.seq (lengthCode.rename (low (by decide)))
  (.seq (.op (.copy 22 1)) (.seq (fullMaskCode.rename (low (by decide))) (.op (.copy 70 12)))))))))

def setupBudget (n m : ℕ) := m*(8*n+41)+SplitMachine.budget n m+8*m+57

theorem prepare_exec (F : Finset (Edge G)) (S : Finset (Arc n)) (pred : Edge G → Bool)
    (hp : ∀ e∈F, decide (e.val∈S)=pred e) (cut q M cap D : ℕ) (s : Store 76)
    (hs : Inputs F S cut q M cap s) (hw : s 65=Data.unary D) :
    let a := predictArray F pred D
    ∃ t c, Exec prepare s t c ∧ c≤setupBudget n F.card ∧ StageCallMachine.Inputs a a.allSlots q M cap (t ∘ low (by decide)) := by
  let a := predictArray F pred D
  let xs := (edgeList F).map Subtype.val
  let a₀ := opsRun [.copy 8 74,.copy 24 73] s
  have ha : Exec (opsCode [.copy 8 74,.copy 24 73]) s a₀ 5 := opsCode_exec ..
  obtain ⟨u,c,hu,hc,u22⟩ := PredictionMatrixScan.code_exec .orient S xs (a₀ ∘ low (r:=26) (by decide)) (by exact hs.prediction) (by exact hs.physical)
  obtain ⟨b,hb,r⟩ := hu.rename _ (low_inj _) a₀ rfl
  have b22 : b 22=SplitMachine.arcs a := (congrFun r 22).trans (u22.trans (PredictionMatrixScan.oriented_list F S pred hp D))
  let d := opsRun [.copy 17 22,.copy 71 22,.copy 11 65] b
  have hd : Exec (opsCode [.copy 17 22,.copy 71 22,.copy 11 65]) b d 7 := opsCode_exec ..
  obtain ⟨u,k,hu,hk,u18,u15⟩ := SplitMachine.code_exec a (d ∘ low (r:=19) (by decide)) (by exact b22) (by exact (hb.frame 65 (by decide)).trans hw)
  obtain ⟨v,hv,r'⟩ := hu.rename _ (low_inj _) d rfl
  let z := opsRun [.copy 68 15,.copy 69 18,.copy 0 73] v
  have hz : Exec (opsCode [.copy 68 15,.copy 69 18,.copy 0 73]) v z 7 := opsCode_exec ..
  have start := Exec.seq ha (Exec.seq hb (Exec.seq hd hv))
  let data := xs.map SplitMachine.arcData
  have len : data.length=F.card := by simp [data,xs,edgeList_length]
  have len' : a.edges.length=F.card := edgeList_length F
  obtain ⟨u,hu,u1,_⟩ := lengthCode_exec data (z ∘ low (r:=3) (by decide)) (by exact (start.frame 73 (by decide)).trans hs.physical)
  obtain ⟨f,hf,r₂⟩ := hu.rename _ (low_inj _) z rfl
  let g := (Op.copy (22:Fin 76) 1).apply f
  have hg : Exec (.op (.copy 22 1)) f g 1 := .op _ _
  obtain ⟨u,hu,u12⟩ := fullMaskCode_exec data.length (g ∘ low (r:=26) (by decide)) (by exact (congrFun r₂ 1).trans u1)
  obtain ⟨j,hj,r₃⟩ := hu.rename _ (low_inj _) g rfl
  let t := (Op.copy (70:Fin 76) 12).apply j
  have ht : Exec (.op (.copy 70 12)) j t 1 := .op _ _
  have tail := Exec.seq hf (Exec.seq hg (Exec.seq hj ht))
  have total := Exec.seq ha (Exec.seq hb (Exec.seq hd (Exec.seq hv (Exec.seq hz tail))))
  have len'' : xs.length=F.card := by simp [xs,edgeList_length]
  refine ⟨t,_,total,by rw [len''] at hc; rw [len'] at hk; unfold setupBudget; omega,?_⟩
  constructor
  · exact (total.frame 64 (by decide)).trans hs.vertices
  · exact (total.frame 65 (by decide)).trans hw
  · exact (total.frame 66 (by decide)).trans hs.scale
  · exact (total.frame 67 (by decide)).trans hs.root
  · exact (tail.frame 68 (by decide)).trans ((congrFun r' 15).trans u15)
  · exact (tail.frame 69 (by decide)).trans ((congrFun r' 18).trans u18)
  · rw [TrainingStagesMachine.full_mask,len',← len]
    exact (congrFun r₃ 12).trans u12
  · exact (tail.frame 71 (by decide)).trans ((hv.frame 71 (by decide)).trans b22)
  · exact (total.frame 72 (by decide)).trans hs.allowance

end OptimalSorting.DenseNodeMachine
