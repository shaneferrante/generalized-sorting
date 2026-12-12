import OptimalSorting.RepairPairsMachine

namespace OptimalSorting.RepairProcedures
open GeneralizedSorting GeneralizedSorting.Machine Finset
open RepairStateMachine (mask certData certs remains)
open EdgeMatrixMachine (matrix)
variable {n : ℕ}

def tab (f : Fin n → Data) := Data.list ((List.finRange n).map f)
def colFamily (T : Fin n → Finset (Fin n)) := tab fun u => mask (T u)

theorem matrix_columns (S : Finset (Fin n × Fin n)) : matrix S=colFamily (column S) := by
  simp [matrix,columnsData,directedColumns,colFamily,tab,column,mask,remainingBits,columnBits,List.map_map,Function.comp_def]

theorem matrix_remaining (s : RepairState n) : matrix (remains s)=colFamily s.remaining := by
  rw [matrix_columns]; congr 1; funext u; ext v; simp [column]

theorem update_ok (u : Fin n) (f : Fin n → Data) (d : Data) :
    Computes write n (.pair (Data.unary u.val) (.pair (tab f) d)) (tab (Function.update f u d)) := by
  let xs := (List.finRange n).map f
  have eq : (List.finRange n).map (Function.update f u d)=xs.set u.val d := by
    apply List.ext_getElem
    · simp [xs]
    · intro j hj hj'; have h : j<n := by simpa using hj
      by_cases jj : j=u.val
      · subst j
        have hu : u.val<(List.finRange n).length := by simp
        have cell : (List.finRange n)[u.val]=u := List.getElem_finRange hu
        simp only [List.getElem_map,List.getElem_set_self]
        exact (congrArg (Function.update f u d) cell).trans (Function.update_self u d f)
      · have jne : (⟨j,h⟩ : Fin n)≠u := fun eq => jj (congrArg Fin.val eq)
        simp [xs,Ne.symm jj,jne]
  change Computes _ _ _ (Data.list _); rw [eq]
  exact write_ok u xs d (by simp [xs])

theorem mask_tab (S : Finset (Fin n)) : mask S=tab (fun u => Data.bit (decide (u∈S))) := by
  simp [tab,mask,remainingBits,Function.comp_def]

theorem setMask_ok (u : Fin n) (S : Finset (Fin n)) (b : Bool) :
    Computes write n (.pair (Data.unary u.val) (.pair (mask S) (Data.bit b))) (mask (if b then insert u S else S.erase u)) := by
  simp only [mask_tab]
  convert update_ok u (fun v => Data.bit (decide (v∈S))) (Data.bit b) using 2
  funext v
  by_cases h : v=u <;> cases b <;> simp [h,Function.update]

theorem setCert_ok (u : Fin n) (s : RepairState n) (c : RepairCertificate n) :
    Computes write n (.pair (Data.unary u.val) (.pair (certs s) (certData c))) (certs (repairStore s u c)) := by
  change Computes _ _ _ (tab (fun v => certData (Function.update s.certificates u c v)))
  convert update_ok u (fun v => certData (s.certificates v)) (certData c) using 2
  funext v; by_cases h : v=u <;> simp [h,Function.update]

def unionBody :=
  let inMask := fun r => on (lookup .size) (.cons (.get 0) r)
  pair (disjunction (inMask (.get 2)) (inMask (.rest 3))) (Route.get 1).proc
def uniteMask := on (descend unionBody .size) (tuple3 (.get 0) .nil (.rest 1))

theorem unionMask_ok (A B : Finset (Fin n)) :
    Computes uniteMask n (.pair (Data.unary n) (.pair (mask A) (mask B))) (mask (A∪B)) := by
  let env := Data.pair (mask A) (mask B)
  let step := fun (u : Fin n) (l : List Data) => Data.bit (decide (u∈A∪B))::l
  have eq (xs : List (Fin n)) : xs.foldr step []=xs.map (fun u => Data.bit (decide (u∈A∪B))) := by induction xs <;> simp_all [step]
  rw [mask_tab (A∪B)]; unfold tab; rw [← eq]; apply on_ok; apply descend_vertices unionBody env Data.list [] step
  intro u a
  let x := Data.pair (Data.unary u.val) (.pair (Data.list a) env)
  have ha : Computes (on (lookup .size) (.cons (.get 0) (.get 2))) n x (Data.bit (decide (u∈A))) := on_ok _ _ (mask_ok A u)
  have hb : Computes (on (lookup .size) (.cons (.get 0) (.rest 3))) n x (Data.bit (decide (u∈B))) := on_ok _ _ (mask_ok B u)
  apply pair_ok _ ((Route.get 1).correct n x)
  apply if_ok ha
  · intro hv; have hu := of_decide_eq_true hv
    simpa [hu] using yes_ok n x
  · intro hv; have hu := of_decide_eq_false hv
    simpa [hu] using hb

def packed (s : RepairState n) := Data.pair (matrix s.known) (.pair (mask s.processed) (.pair (matrix (remains s)) (certs s)))
def replaceColumn := write

theorem replaceColumn_ok (u : Fin n) (T : Fin n → Finset (Fin n)) (new : Finset (Fin n)) :
    Computes replaceColumn n (.pair (Data.unary u.val) (.pair (colFamily T) (mask new))) (colFamily (Function.update T u new)) := by
  convert update_ok u (fun v => mask (T v)) (mask new) using 2
  unfold colFamily; congr 1; funext v; by_cases h : v=u <;> simp [h,Function.update]

theorem accept_columns (s : RepairState n) (u : Fin n) :
    column (repairAccept s u).known=Function.update (column s.known) u (column s.known u∪s.remaining u) := by
  funext v; ext w
  by_cases h : v=u <;> simp [repairAccept,column,Function.update,h,eq_comm]

theorem reject_columns (s : RepairState n) (u v : Fin n) :
    (repairReject s u v).remaining=Function.update s.remaining u ((s.remaining u).erase v) := by
  funext w; by_cases h : w=u <;> simp [h,repairReject,Function.update]

end OptimalSorting.RepairProcedures
