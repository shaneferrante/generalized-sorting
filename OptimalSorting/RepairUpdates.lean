import OptimalSorting.RepairTables

namespace OptimalSorting.RepairProcedures
open GeneralizedSorting GeneralizedSorting.Machine Finset
open RepairStateMachine (mask certData certs remains)
open EdgeMatrixMachine (matrix)
variable {n : ℕ}

def insertArgs : List (Op 32) := [.left 8 0,.right 0 0,.left 13 0,.right 14 0]
def insertArc := call (by decide) insertArgs knowledgeInsertCode 8 (32*.size+47)
theorem insertArc_ok (Q : Finset (Fin n × Fin n)) (v u : Fin n) :
    Computes insertArc n (.pair (matrix Q) (.pair (Data.unary v.val) (Data.unary u.val))) (matrix (insert (v,u) Q)) := by
  apply call_ok _ _ _ _ _ _ _ (by decide)
  intro s h
  let a := opsRun insertArgs s ∘ low (r:=18) (by decide)
  obtain ⟨t,he,h8⟩ := knowledgeInsertCode_exec Q v u a (by simp [a,insertArgs,low,opsRun,Op.apply,h,Data.left,matrix])
    (by simp [a,insertArgs,low,opsRun,Op.apply,h,Data.left,Data.right]) (by simp [a,insertArgs,low,opsRun,Op.apply,h,Data.right])
  exact ⟨t,_,he,knowledgeInsertCode_bound v u,h8⟩

def uvContext (u v : Fin n) (s : RepairState n) := Data.pair (Data.unary u.val) (.pair (Data.unary v.val) (packed s))
def agree := pair (on insertArc (tuple3 (.get 2) (.get 1) (.get 0))) (Route.rest 3).proc

theorem agree_ok (s : RepairState n) (u v : Fin n) : Computes agree n (uvContext u v s) (packed (repairAgree s u v)) := by
  apply pair_ok _ ((Route.rest 3).correct n _)
  exact on_ok _ _ (insertArc_ok s.known v u)

def rejectRow :=
  let row := on (lookup .size) (.cons (.get 0) (.get 4))
  let erase := bind row (on write (tuple3 (.get 2) (.get 0) .nil))
  bind erase (on replaceColumn (tuple3 (.get 1) (.get 5) (.get 0)))
def reject := pair (on insertArc (tuple3 (.get 2) (.get 0) (.get 1)))
  (pair (Route.get 3).proc (pair rejectRow (Route.rest 5).proc))

theorem rejectRow_ok (s : RepairState n) (u v : Fin n) :
    Computes rejectRow n (uvContext u v s) (matrix (remains (repairReject s u v))) := by
  let x := uvContext u v s
  have row : Computes (on (lookup .size) (.cons (.get 0) (.get 4))) n x (mask (s.remaining u)) := on_ok _ _ (remaining_ok s u)
  have erase : Computes (on write (tuple3 (.get 2) (.get 0) .nil)) n (.pair (mask (s.remaining u)) x) (mask ((s.remaining u).erase v)) :=
    on_ok _ _ (setMask_ok v (s.remaining u) false)
  apply bind_ok (bind_ok row erase); apply on_ok
  change Computes replaceColumn n (.pair (Data.unary u.val) (.pair (matrix (remains s)) _)) _
  rw [matrix_remaining,matrix_remaining,reject_columns]
  exact replaceColumn_ok u s.remaining _

theorem reject_ok (s : RepairState n) (u v : Fin n) : Computes reject n (uvContext u v s) (packed (repairReject s u v)) := by
  apply pair_ok _ (pair_ok ((Route.get 3).correct n _) (pair_ok (rejectRow_ok s u v) ((Route.rest 5).correct n _)))
  exact on_ok _ _ (insertArc_ok s.known u v)

def acceptContext (s : RepairState n) (u : Fin n) := Data.pair (Data.unary n) (.pair (Data.unary u.val) (packed s))
def knownRow := on (lookup .size) (.cons (.get 1) (.get 2))
def pendingRow := on (lookup .size) (.cons (.get 1) (.get 4))
def acceptKnown := bind (seq (pair (Route.get 0).proc (pair knownRow pendingRow)) uniteMask)
  (on replaceColumn (tuple3 (.get 2) (.get 3) (.get 0)))
def acceptSeen := on write (tuple3 (.get 1) (.get 3) (.cons .nil .nil))
def accept := pair acceptKnown (pair acceptSeen (Route.rest 4).proc)

theorem accept_ok (s : RepairState n) (u : Fin n) : Computes accept n (acceptContext s u) (packed (repairAccept s u)) := by
  let x := acceptContext s u
  have row : Computes knownRow n x (mask (column s.known u)) := on_ok _ _ (column_ok _ u)
  have pending : Computes pendingRow n x (mask (s.remaining u)) := on_ok _ _ (remaining_ok s u)
  have seen : Computes acceptSeen n x (mask (insert u s.processed)) := on_ok _ _ (setMask_ok u s.processed true)
  apply pair_ok _ (pair_ok seen ((Route.rest 4).correct n _))
  apply bind_ok (seq_ok (pair_ok ((Route.get 0).correct n x) (pair_ok row pending)) (unionMask_ok _ _))
  apply on_ok
  change Computes replaceColumn n (.pair (Data.unary u.val) (.pair (matrix s.known) _)) (matrix (repairAccept s u).known)
  rw [matrix_columns,matrix_columns,accept_columns]
  exact replaceColumn_ok u (column s.known) _

def storeContext (s : RepairState n) (u : Fin n) (c : RepairCertificate n) := Data.pair (Data.unary u.val) (.pair (certData c) (packed s))
def storeCert := pair (Route.get 2).proc (pair (Route.get 3).proc (pair (Route.get 4).proc
  (on write (tuple3 (.get 0) (.rest 5) (.get 1)))))

theorem store_ok (s : RepairState n) (u : Fin n) (c : RepairCertificate n) :
    Computes storeCert n (storeContext s u c) (packed (repairStore s u c)) :=
  pair_ok ((Route.get 2).correct n _) (pair_ok ((Route.get 3).correct n _) (pair_ok ((Route.get 4).correct n _) (on_ok _ _ (setCert_ok u s c))))

end OptimalSorting.RepairProcedures
