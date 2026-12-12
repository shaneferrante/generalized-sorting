import OptimalSorting.EdgeMatrixMachine
import OptimalSorting.CoarseArray

/-! Read the direction or membership of each physical edge in input order. -/
namespace OptimalSorting.PredictionMatrixScan
open Model Incidences Finset GeneralizedSorting.Machine EdgeMatrixMachine
variable {n : ℕ} {G : Graph n}

inductive Action where | orient | keep | drop

def emit : Action → Bool → Arc n → List (Arc n)
  | .orient,b,p => [oriented p b]
  | .keep,b,p => if b then [p] else []
  | .drop,b,p => if b then [] else [p]

def push : Code 26 := .op (.pair 21 25 21)
def choose : Action → Code 26
  | .orient => .seq (.branch 17 (.op (.pair 25 14 13)) .skip) push
  | .keep => .branch 17 .skip push
  | .drop => .branch 17 push .skip

theorem choose_exec (mode : Action) (p : Arc n) (b : Bool) (acc : List (Arc n)) (s : Store 26)
    (hb : s 17=Data.bit b) (hp : s 25=SplitMachine.arcData p) (ha : s 21=arcList acc)
    (h13 : s 13=Data.unary p.1.val) (h14 : s 14=Data.unary p.2.val) :
    ∃ t c, Exec (choose mode) s t c ∧ c≤4 ∧ t 21=arcList ((emit mode b p).reverse++acc) := by
  cases mode <;> cases b
  all_goals first
    | refine ⟨_,_,Exec.seq (Exec.branch_nil hb (Exec.op _ s)) (Exec.op _ _),by decide,?_⟩
    | refine ⟨_,_,Exec.seq (Exec.branch_pair hb (Exec.skip s)) (Exec.op _ _),by decide,?_⟩
    | refine ⟨_,_,Exec.branch_nil hb (Exec.skip s),by decide,?_⟩
    | refine ⟨_,_,Exec.branch_nil hb (Exec.op _ s),by decide,?_⟩
    | refine ⟨_,_,Exec.branch_pair hb (Exec.skip s),by decide,?_⟩
    | refine ⟨_,_,Exec.branch_pair hb (Exec.op _ s),by decide,?_⟩
  all_goals simp [Op.apply,emit,oriented,hp,ha,h13,h14,arcList,Data.list,SplitMachine.arcData]

def body (mode : Action) : Code 26 := .seq (opsCode extract)
  (.seq (adjacentArc.rename (low (by decide))) (choose mode))

def selected (mode : Action) (S : Finset (Arc n)) (xs : List (Arc n)) :=
  xs.flatMap fun p => emit mode (decide (p∈S)) p

theorem scan (mode : Action) (S : Finset (Arc n)) (xs acc : List (Arc n)) (s : Store 26)
    (h8 : s 8=matrix S) (h24 : s 24=arcList xs) (h21 : s 21=arcList acc) :
    ∃ t c, Exec (.loop 24 (body mode)) s t c ∧ c≤xs.length*(8*n+35)+1 ∧
      t 21=arcList ((selected mode S xs).reverse++acc) := by
  induction xs generalizing acc s with
  | nil => exact ⟨s,1,Exec.loop_nil h24,by simp,by simpa [selected] using h21⟩
  | cons p xs ih =>
    let d := opsRun extract s
    have hd : Exec (opsCode extract) s d 9 := opsCode_exec ..
    have h13 : d 13=Data.unary p.1.val := by
      simp [d,extract,opsRun,Op.apply,h24,arcList,Data.list,Data.left,Data.right,SplitMachine.arcData]
    have h14 : d 14=Data.unary p.2.val := by
      simp [d,extract,opsRun,Op.apply,h24,arcList,Data.list,Data.left,Data.right,SplitMachine.arcData]
    obtain ⟨u,hu,u17⟩ := adjacentArc_exec S p.1 p.2 (d ∘ low (by decide)) h8 h13 h14
    obtain ⟨v,hv,r⟩ := hu.rename _ (low_inj _) d rfl
    have v25 : v 25=SplitMachine.arcData p := (hv.frame 25 (by decide)).trans (by
      simp [d,extract,opsRun,Op.apply,h24,arcList,Data.list,Data.left])
    have v24 : v 24=arcList xs := (hv.frame 24 (by decide)).trans (by
      simp [d,extract,opsRun,Op.apply,h24,arcList,Data.list,Data.right])
    obtain ⟨z,k,hz,hk,z21⟩ := choose_exec mode p (decide (p∈S)) acc v ((congrFun r 17).trans u17)
      v25 ((hv.frame 21 (by decide)).trans h21) ((hv.frame 13 (by decide)).trans h13) ((hv.frame 14 (by decide)).trans h14)
    obtain ⟨t,c,ht,hc,t21⟩ := ih _ z ((hz.frame 8 (by cases mode <;> decide)).trans ((hv.frame 8 (by decide)).trans h8))
      ((hz.frame 24 (by cases mode <;> decide)).trans v24) z21
    exact ⟨t,_,Exec.loop_pair h24 (Exec.seq hd (Exec.seq hv hz)) ht,
      by have := p.1.isLt; have := p.2.isLt; rw [List.length_cons,Nat.succ_mul xs.length]; omega,
      by simpa [selected,List.append_assoc] using t21⟩

def revRegs : Fin 5 → Fin 26 := ![0,22,1,21,2]
theorem rev_inj : Function.Injective revRegs := by decide
def code (mode : Action) : Code 26 := .seq (opsCode [.clear 21,.clear 22])
  (.seq (.loop 24 (body mode)) (restoreLoop.rename revRegs))

theorem selected_length (mode : Action) (S : Finset (Arc n)) (xs : List (Arc n)) :
    (selected mode S xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [selected]
  | cons p xs ih =>
    have one : (emit mode (decide (p∈S)) p).length≤1 := by cases mode <;> by_cases hp : p∈S <;> simp [emit,hp]
    change (emit mode (decide (p∈S)) p ++ selected mode S xs).length ≤ xs.length+1
    rw [List.length_append]; omega

theorem code_exec (mode : Action) (S : Finset (Arc n)) (xs : List (Arc n)) (s : Store 26)
    (h8 : s 8=matrix S) (h24 : s 24=arcList xs) :
    ∃ t c, Exec (code mode) s t c ∧ c≤xs.length*(8*n+41)+9 ∧ t 22=arcList (selected mode S xs) := by
  let ops : List (Op 26) := [.clear 21,.clear 22]
  let d := opsRun ops s
  have hd : Exec (opsCode ops) s d 5 := opsCode_exec ..
  obtain ⟨a,k,ha,hk,a21⟩ := scan mode S xs [] d h8 h24 rfl
  let ys := (selected mode S xs).map SplitMachine.arcData
  obtain ⟨u,hu,_,u1,_,_⟩ := restoreLoop_exec ys.reverse [] (a ∘ revRegs)
    (by simpa [ys,revRegs,arcList] using a21)
    (by exact (ha.frame 22 (by cases mode <;> decide)).trans rfl)
  obtain ⟨t,ht,r⟩ := hu.rename _ rev_inj a rfl
  have hlen := selected_length mode S xs
  refine ⟨t,_,Exec.seq hd (Exec.seq ha ht),?_,(congrFun r 1).trans (by simpa [ys,arcList] using u1)⟩
  simp only [ys,List.length_reverse,List.length_map]
  rw [show 8*n+41=8*n+35+6 by omega,Nat.mul_add]; omega

def physical (F : Finset (Edge G)) : Finset (Arc n) := F.image Subtype.val

@[simp] theorem mem_physical (F : Finset (Edge G)) (e : Edge G) : e.val∈physical F ↔ e∈F := by
  simp [physical,Subtype.val_injective.eq_iff]

theorem physical_list (F : Finset (Edge G)) : ((edgeList F).map Subtype.val).toFinset=physical F := by
  ext p
  have mem (e : Edge G) : e ∈ edgeList F ↔ e ∈ F := by rw [← List.mem_toFinset,edgeList_set]
  simp [physical,mem]

theorem oriented_list (F : Finset (Edge G)) (S : Finset (Arc n)) (pred : Edge G → Bool)
    (h : ∀ e∈F, decide (e.val∈S)=pred e) (D : ℕ) :
    arcList (selected .orient S ((edgeList F).map Subtype.val))=SplitMachine.arcs (predictArray F pred D) := by
  have orient (xs : List (Edge G)) :
      selected .orient S (xs.map Subtype.val) = xs.map (fun e => oriented e.val (decide (e.val∈S))) := by
    induction xs with
    | nil => rfl
    | cons e xs ih => simpa only [List.map_cons,selected,List.flatMap_cons,emit,List.singleton_append,List.cons.injEq,true_and] using ih
  unfold SplitMachine.arcs arcList
  rw [orient]
  congr 1
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro e he
  rw [h e (edgeList_set F ▸ List.mem_toFinset.mpr he)]
  rfl

theorem select_list (keep : Bool) (F U : Finset (Edge G)) :
    selected (if keep then .keep else .drop) (physical U) ((edgeList F).map Subtype.val) =
      (edgeList (if keep then F∩U else F \ U)).map Subtype.val := by
  let test := fun e : Edge G => if keep then decide (e∈U) else !(decide (e∈U))
  have filter (xs : List (Edge G)) : selected (if keep then .keep else .drop) (physical U) (xs.map Subtype.val) =
      (xs.filter test).map Subtype.val := by
    induction xs with
    | nil => rfl
    | cons e xs ih => cases keep <;> by_cases hx : e∈U <;> simp_all [selected,emit,test]
  rw [filter]
  congr 1
  unfold edgeList
  rw [List.filter_filter]
  congr 1; funext e
  cases keep <;> simp [test,Bool.and_comm]

end OptimalSorting.PredictionMatrixScan
