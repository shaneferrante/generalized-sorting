import OptimalSorting.DenseNodeRAM
import GeneralizedSorting.MachineSetOperations

/-! Propagate the latest predicted directions on precisely the previous pending
set. Reverse arcs may be present in the matrix, whose readers test canonical
physical endpoints. -/
namespace OptimalSorting.PredictionMergeMachine
open Model Incidences Finset GeneralizedSorting.Machine
open DenseNodeMachine (low low_inj edges)
open EdgeMatrixMachine (matrix arcList)
open PredictionMatrixScan (physical)
variable {n : ℕ} {G : Graph n}

def orientedList (F : Finset (Edge G)) (xs : List (Vertex n)) := (edgeList F).map (fun e => oriented e.val (orderPredict xs e))
def replace (S : Finset (Arc n)) (F : Finset (Edge G)) (xs : List (Vertex n)) :=
  (S \ physical F) ∪ (orientedList F xs).toFinset

theorem direction_member (F : Finset (Edge G)) (dir : Edge G → Bool) (e : Edge G) :
    e.val∈((edgeList F).map fun f => oriented f.val (dir f)).toFinset ↔ e∈F ∧ dir e=true := by
  have mem (f : Edge G) : f∈edgeList F ↔ f∈F := by rw [← List.mem_toFinset,edgeList_set]
  constructor
  · intro hp
    obtain ⟨f,hf,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    cases hb : dir f with
    | true =>
      have fe : f=e := Subtype.ext (by simpa [hb,oriented] using eq)
      subst e; exact ⟨(mem f).mp hf,hb⟩
    | false =>
      have eq' : (f.val.2,f.val.1)=e.val := by simpa [hb,oriented] using eq
      have he := G.canonical _ e.property
      rw [← eq'] at he
      exact (lt_asymm (G.canonical _ f.property) he).elim
  · rintro ⟨hf,hp⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,(mem e).mpr hf,by simp [hp,oriented]⟩)

theorem oriented_member (F : Finset (Edge G)) (xs : List (Vertex n)) (e : Edge G) :
    e.val∈(orientedList F xs).toFinset ↔ e∈F ∧ orderPredict xs e=true := direction_member F _ e

theorem replace_spec (S : Finset (Arc n)) (F : Finset (Edge G)) (xs : List (Vertex n)) (e : Edge G) :
    decide (e.val∈replace S F xs) = if e∈F then orderPredict xs e else decide (e.val∈S) := by
  simp only [replace,mem_union,mem_sdiff,PredictionMatrixScan.mem_physical,oriented_member]
  by_cases hf : e∈F <;> simp [hf]

theorem replace_empty (S : Finset (Arc n)) (xs : List (Vertex n)) : replace S (∅ : Finset (Edge G)) xs=S := by
  simp [replace,physical,orientedList,edgeList]

def build (src : Fin 76) : Code 76 := .seq (opsCode [.copy 23 64,.copy 24 src]) (EdgeMatrixMachine.code.rename (low (by decide)))
def buildBudget (n m : ℕ) := 4*n+15+m*(32*n+58)
theorem build_exec (src : Fin 76) (hsrc : src≠23) (arcs : List (Arc n)) (s : Store 76) (hn : s 64=Data.unary n)
    (hs : s src=arcList arcs) : ∃ t c, Exec (build src) s t c ∧ c≤buildBudget n arcs.length ∧ t 8=matrix arcs.toFinset := by
  let ops : List (Op 76) := [.copy 23 64,.copy 24 src]
  let d := opsRun ops s
  have hd : Exec (opsCode ops) s d 5 := opsCode_exec ..
  obtain ⟨u,c,hu,hc,u8⟩ := EdgeMatrixMachine.code_exec arcs (d ∘ low (r:=26) (by decide)) (by exact hn)
    (by simpa [Function.comp_apply,low,d,ops,opsRun,Op.apply,hsrc] using hs)
  obtain ⟨t,ht,r⟩ := hu.rename _ (low_inj _) d rfl
  exact ⟨t,_,Exec.seq hd ht,by unfold buildBudget; omega,(congrFun r 8).trans u8⟩

def combine (op : MatrixSetOperation) (left : Fin 76) : Code 76 := .seq (opsCode [.copy 40 left,.copy 41 8,.copy 49 64])
  ((matrixSetCode op).rename (low (by decide)))
def combineBudget (n : ℕ) := matrixScanBudget n (16*n+66)+8

theorem combine_exec (op : MatrixSetOperation) (left : Fin 76) (P Q : Finset (Arc n)) (s : Store 76) (hn : s 64=Data.unary n)
    (hl : s left=matrix P) (hr : s 8=matrix Q) :
    ∃ t c, Exec (combine op left) s t c ∧ c≤combineBudget n ∧ t 51=matrix (op.result P Q) := by
  let ops : List (Op 76) := [.copy 40 left,.copy 41 8,.copy 49 64]
  let d := opsRun ops s
  have hd : Exec (opsCode ops) s d 7 := opsCode_exec ..
  obtain ⟨u,c,hu,hc,u51,_⟩ := matrixSetCode_exec op P Q (d ∘ low (r:=64) (by decide)) (by exact hl) (by exact hr) (by exact hn)
  obtain ⟨t,ht,r⟩ := hu.rename _ (low_inj _) d rfl
  exact ⟨t,_,Exec.seq hd ht,by unfold combineBudget; omega,(congrFun r 51).trans u51⟩

def first : Code 76 := .seq (build 66) (combine .diff 65)
def orient : Code 76 := .seq (opsCode [.copy 68 51,.copy 0 67,.copy 7 64,.copy 8 66]) (OrderArcMachine.code.rename (low (by decide)))
def finish : Code 76 := .seq (build 17) (combine .union 68)
def active : Code 76 := .seq first (.seq orient finish)
def code : Code 76 := .branch 66 (.op (.copy 51 65)) active
def budget (n m : ℕ) := 2*(buildBudget n m+combineBudget n)+OrderArcMachine.budget n m+16

set_option maxRecDepth 20000 in
theorem code_exec (S : Finset (Arc n)) (F : Finset (Edge G)) (xs : List (Vertex n))
    (hx : F.Nonempty → xs.toFinset=univ ∧ xs.Nodup) (s : Store 76) (hn : s 64=Data.unary n)
    (hs : s 65=matrix S) (hf : s 66=edges F) (ho : s 67=Data.list (xs.map fun v => Data.unary v.val)) :
    ∃ t c, Exec code s t c ∧ c≤budget n F.card ∧ t 51=matrix (replace S F xs) := by
  by_cases ne : F.Nonempty
  · let ps := (edgeList F).map Subtype.val
    have len : ps.length=F.card := by simp [ps,edgeList_length]
    have len' : (orientedList F xs).length=F.card := by simp [orientedList,edgeList_length]
    obtain ⟨a,k,ha,hk,a8⟩ := build_exec 66 (by decide) ps s hn hf
    rw [PredictionMatrixScan.physical_list] at a8
    obtain ⟨b,l,hb,hl,b51⟩ := combine_exec .diff 65 S (physical F) a ((ha.frame 64 (by decide)).trans hn)
      ((ha.frame 65 (by decide)).trans hs) a8
    have ab : Exec first s b _ := Exec.seq ha hb
    let ops : List (Op 76) := [.copy 68 51,.copy 0 67,.copy 7 64,.copy 8 66]
    let d := opsRun ops b
    have hd : Exec (opsCode ops) b d 9 := opsCode_exec ..
    have data : b 66=Data.list ((edgeList F).map OrderArcMachine.edgeData) :=
      (ab.frame 66 (by decide)).trans (hf.trans ((DenseNodeMachine.edges_eq F).trans (PredictionOutputMachine.edge_data _)))
    obtain ⟨u,j,hu,hj,u17⟩ := OrderArcMachine.code_exec xs (hx ne).1 (hx ne).2 (edgeList F) (d ∘ low (r:=19) (by decide))
      (by exact (ab.frame 67 (by decide)).trans ho) (by exact (ab.frame 64 (by decide)).trans hn) (by exact data)
    obtain ⟨e,he,r⟩ := hu.rename _ (low_inj _) d rfl
    have bc : Exec orient b e _ := Exec.seq hd he
    have en : e 64=Data.unary n := (bc.frame 64 (by decide)).trans ((ab.frame 64 (by decide)).trans hn)
    have e17 : e 17=arcList (orientedList F xs) := (congrFun r 17).trans (by simpa [arcList,orientedList,List.map_map] using u17)
    obtain ⟨f,y,hf',hy,f8⟩ := build_exec 17 (by decide) _ e en e17
    obtain ⟨t,z,ht,hz,t51⟩ := combine_exec .union 68 _ _ f ((hf'.frame 64 (by decide)).trans en)
      ((hf'.frame 68 (by decide)).trans ((he.frame 68 (by decide)).trans b51)) f8
    obtain ⟨p,tail,eq⟩ := List.exists_cons_of_ne_nil (show ps≠[] by intro hh; have := ne.card_pos; simp_all)
    have pair : s 66=Data.pair (SplitMachine.arcData p) (arcList tail) := hf.trans (by change arcList ps=_; rw [eq]; rfl)
    refine ⟨t,_,Exec.branch_pair pair (Exec.seq ab (Exec.seq bc (Exec.seq hf' ht))),?_,t51⟩
    rw [edgeList_length] at hj; rw [len] at hk; rw [len'] at hy; unfold budget; omega
  · obtain rfl := not_nonempty_iff_eq_empty.mp ne
    have nil66 : s 66=.nil := by simpa [edges,edgeList,arcList,Data.list] using hf
    exact ⟨_,_,Exec.branch_nil nil66 (Exec.op (.copy 51 65) s),by unfold budget; omega,by simpa [Op.apply,replace_empty] using hs⟩

end OptimalSorting.PredictionMergeMachine
