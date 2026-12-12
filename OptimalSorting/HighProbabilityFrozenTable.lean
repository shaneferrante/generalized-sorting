import OptimalSorting.HighProbabilityValidatorMachine
import OptimalSorting.PhysicalSetMachine
import OptimalSorting.FillMachine

/-! Build the validation table from the pending edges, candidate remainder,
and public prediction matrix. No true directions are used in preparing it. -/
namespace OptimalSorting.HighProbability.FrozenTable
open Model Incidences Finset GeneralizedSorting Machine QueryRAM Polynomial
open DenseNodeMachine (edges)
open EdgeMatrixMachine (matrix)
open FillMachine (readDirection)
variable {n : ℕ} {G : Graph n}

def low {r : ℕ} (h : r≤82) : Fin r → Fin 82 := Fin.castLE h
private theorem inj {r : ℕ} (h : r≤82) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 82 => j.val) e)

private theorem frame {r : ℕ} (b : Code r) (hr : r≤82) (j : Fin 82) (high : r≤j.val) :
    j∉(b.rename (low hr)).writes := by
  rw [Code.rename_writes]; rintro mem; obtain ⟨k,_,rfl⟩ := mem_image.mp mem
  exact (Nat.not_le_of_gt k.isLt) high

def wrap (x : Data) := Data.pair x .nil
def item : List (Op 82) := [.left 4 0,.right 0 0,.pair 4 4 5,.pair 3 4 3,.pair 6 5 6]
def collect : Code 82 := .loop 0 (opsCode item)
def table : Code 82 := .seq (opsCode [.copy 0 22,.clear 3,.clear 5,.clear 6,.clear 1])
  (.seq collect (restoreLoop.rename (low (by decide))))

private theorem collect_exec (xs acc : List Data) (k : ℕ) (s : Store 82)
    (h0 : s 0=Data.list xs) (h3 : s 3=Data.list acc) (h5 : s 5=.nil) (h6 : s 6=Data.unary k) :
    ∃ u, Exec collect s u (12*xs.length+1) ∧ u 3=Data.list ((xs.map wrap).reverse++acc) ∧ u 6=Data.unary (k+xs.length) := by
  induction xs generalizing acc k s with
  | nil => exact ⟨s,.loop_nil h0,by simpa using h3,by simpa using h6⟩
  | cons x xs ih =>
    let b := opsRun item s
    have he : Exec (opsCode item) s b 11 := opsCode_exec ..
    have b0 : b 0=Data.list xs := by simp [b,item,opsRun,Op.apply,h0,Data.list,Data.right]
    have b3 : b 3=Data.list (wrap x::acc) := by simp [b,item,opsRun,Op.apply,h0,h5,h3,Data.list,Data.left,wrap]
    have b6 : b 6=Data.unary (k+1) := by simp [b,item,opsRun,Op.apply,h5,h6,Data.unary]
    obtain ⟨u,hu,u3,u6⟩ := ih (wrap x::acc) (k+1) b b0 b3 h5 b6
    refine ⟨u,?_,?_,?_⟩
    · rw [show 12*(x::xs).length+1 = 1+11+(12*xs.length+1) by simp; omega]
      exact Exec.loop_pair h0 he hu
    · simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using u3
    · simpa only [List.length_cons,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using u6

theorem table_exec (xs : List Data) (s : Store 82) (h : s 22=Data.list xs) :
    ∃ u c, Exec table s u c ∧ c≤18*xs.length+15 ∧ u 1=Data.list (xs.map wrap) ∧ u 6=Data.unary xs.length := by
  let init : List (Op 82) := [.copy 0 22,.clear 3,.clear 5,.clear 6,.clear 1]
  let b := opsRun init s
  have hb : Exec (opsCode init) s b 11 := opsCode_exec ..
  obtain ⟨u,hu,u3,u6⟩ := collect_exec xs [] 0 b h rfl rfl rfl
  have u1 : u 1=.nil := (hu.frame 1 (by decide)).trans rfl
  obtain ⟨v,hv,_,v1,_,_⟩ := restoreLoop_exec (xs.map wrap).reverse [] (u ∘ low (by decide))
    (by simpa using u3) u1
  obtain ⟨out,ho,rep⟩ := hv.rename _ (inj _) u rfl
  refine ⟨out,_,.seq hb (.seq hu ho),?_,(congrFun rep 1).trans (by simpa using v1),?_⟩
  · simp; omega
  · exact (ho.frame _ (frame _ _ _ (by decide))).trans (by simpa using u6)

def payload (F : Finset (Edge G)) (S : Finset (Arc n)) :=
  (edgeList F).map fun e => PhysicalCellMachine.arcValue (e, readDirection S e)

theorem cells_eq (F : Finset (Edge G)) (S : Finset (Arc n)) :
    ValidationMachine.cells (entries F (readDirection S))=(payload F S).map wrap := by
  apply List.ext_getElem
  · simp [ValidationMachine.cells,payload]
  · intro i hi hj
    simp only [ValidationMachine.cells,List.getElem_ofFn,payload,List.getElem_map]
    rfl

structure Inputs (F J : Finset (Edge G)) (S : Finset (Arc n)) (allowance cap : ℕ) (s : Store 82) : Prop where
  size : s 76=Data.unary n
  pending : s 77=edges F
  remainder : s 78=edges J
  direction : s 79=matrix S
  threshold : s 80=Data.unary allowance
  sampler : s 81=Data.unary cap

def diffArgs : List (Op 82) := [.copy 64 76,.copy 65 78,.copy 66 77]
def orientArgs : List (Op 82) := [.copy 24 22,.copy 8 79]
def validationArgs : List (Op 82) := [.copy 46 76,.copy 47 6,.copy 48 80,.copy 49 81,.copy 50 1]
def freeze : Code 82 := .seq (opsCode diffArgs) (.seq ((PhysicalSetMachine.code false).rename (low (by decide)))
  (.seq (opsCode orientArgs) (.seq ((PredictionMatrixScan.code .orient).rename (low (by decide)))
    (.seq table (opsCode validationArgs)))))

theorem freeze_exec (F J : Finset (Edge G)) (S : Finset (Arc n)) (t cap : ℕ)
    (s : Store 82) (hs : Inputs F J S t cap s) :
    ∃ u c, Exec freeze s u c ∧ c≤PhysicalSetMachine.budget n F.card J.card+(F \ J).card*(8*n+59)+52 ∧
      ValidatorMachine.Inputs (entries (F \ J) (readDirection S)) t cap (u ∘ low (by decide)) := by
  let U := F \ J
  let a := opsRun diffArgs s
  have ha : Exec (opsCode diffArgs) s a 7 := opsCode_exec ..
  obtain ⟨v,c,hv,hc,v22⟩ := PhysicalSetMachine.code_exec false F J (a ∘ low (r:=76) (by decide)) (by exact hs.size) (by exact hs.remainder) (by exact hs.pending)
  obtain ⟨b,hb,rb⟩ := hv.rename _ (inj _) a rfl
  have b22 : b 22=edges U := (congrFun rb 22).trans v22
  let d := opsRun orientArgs b
  have hd : Exec (opsCode orientArgs) b d 5 := opsCode_exec ..
  have d8 : d 8=matrix S := (hb.frame _ (frame _ _ _ (by decide))).trans hs.direction
  obtain ⟨v,k,hv,hk,value⟩ := PredictionMatrixScan.code_exec .orient S ((edgeList U).map Subtype.val)
    (d ∘ low (r:=26) (by decide)) (by exact d8) (by exact b22)
  obtain ⟨g,hg,rg⟩ := hv.rename _ (inj _) d rfl
  have eq := PredictionMatrixScan.oriented_list U S (readDirection S) (fun _ _ => rfl) 1
  have g22 : g 22=Data.list (payload U S) := (congrFun rg 22).trans (value.trans (eq.trans (by
    simp only [SplitMachine.arcs,predictArray,payload,List.map_map]; rfl)))
  obtain ⟨w,l,hw,hl,w1,w6⟩ := table_exec _ g g22
  let out := opsRun validationArgs w
  have ho : Exec (opsCode validationArgs) w out 11 := opsCode_exec ..
  have len : (payload U S).length=U.card := by simp [payload,edgeList_length]
  rw [List.length_map,edgeList_length] at hk
  rw [len] at hl w6
  have keep (j : Fin 82) (hj : 76≤j.val) : w j=s j := by
    have outer : ∀ j : Fin 82, 76≤j.val → j∉table.writes ∧ j∉(opsCode orientArgs).writes ∧ j∉(opsCode diffArgs).writes := by decide
    obtain ⟨wt,wo,wd⟩ := outer _ hj
    exact (hw.frame _ wt).trans ((hg.frame _ (frame _ _ _ (by omega))).trans
      ((hd.frame _ wo).trans ((hb.frame _ (frame _ _ _ hj)).trans (ha.frame _ wd))))
  refine ⟨out,_,.seq ha (.seq hb (.seq hd (.seq hg (.seq hw ho)))),?_,?_⟩
  · change _≤PhysicalSetMachine.budget n F.card J.card+U.card*(8*n+59)+52
    rw [show 8*n+59=8*n+41+18 by omega,Nat.mul_add]; omega
  · constructor
    · exact (keep 76 (by decide)).trans hs.size
    · simpa only [edgeList_length] using w6
    · exact (keep 80 (by decide)).trans hs.threshold
    · exact (keep 81 (by decide)).trans hs.sampler
    · exact w1.trans (congrArg Data.list (cells_eq U S).symm)

def code : Block 82 := .seq (.base (.pure freeze)) (ValidatorMachine.code.rename (low (by decide)))

/-- The caller provides the two public edge lists and the predicted direction
matrix. The charged comparisons are exactly those of the adaptive validator
on their set difference, including repeats. -/
theorem check_exec (caps : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n}
    (F J : Finset (Edge G)) (S : Finset (Arc n)) (h : Hidden G) (bits : ℕ → Bool)
    (t cap i q : ℕ) (s : Store 82), Inputs F J S t cap s → cap≤caps.eval n →
    let z := ValidatorMachine.result (entries (F \ J) (readDirection S)) h bits t cap i
    CallTrace.Traces (checkNode F (readDirection S) t J) h bits cap i z ∧
      ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits)
        0 1 13 code s i q out z.next (q+z.queries) c ∧ c≤P.eval n ∧ out 34=Data.bit z.value.isSome ∧
        out 35=Data.unary z.cap ∧ ∀ b, z.value=some b → out 2=Data.bit b := by
  obtain ⟨P,validate⟩ := ValidatorMachine.validator_exec caps
  refine ⟨4*X+80+X^2*(32*X+58)+X^2*(8*X+41)+X^2*(8*X+59)+P,?_⟩
  intro n G F J S h bits t cap i q s hs hc z
  obtain ⟨u,c,hu,cost,ready⟩ := freeze_exec F J S t cap s hs
  let U := F \ J
  have cm : (edgeList U).length≤n^2 := by rw [edgeList_length]; exact Partial.edge_count U
  obtain ⟨law,v,d,hv,price,flag,updated,accepted⟩ := validate (entries U (readDirection S)) h bits t cap i q _ ready cm hc
  obtain ⟨out,ho,rep⟩ := hv.rename _ (inj _) u rfl
  refine ⟨@law,out,_,.seq (.base (.pure hu i)) ho,?_,(congrFun rep 34).trans flag,
    (congrFun rep 35).trans updated,fun b hb => (congrFun rep 2).trans (accepted b hb)⟩
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_ofNat]
  unfold PhysicalSetMachine.budget PredictionMergeMachine.buildBudget at cost
  have b1 := Nat.mul_le_mul_right (32*n+58) (Partial.edge_count J)
  have b2 := Nat.mul_le_mul_right (8*n+41) (Partial.edge_count F)
  have b3 := Nat.mul_le_mul_right (8*n+59) (Partial.edge_count (F \ J))
  omega

end OptimalSorting.HighProbability.FrozenTable
