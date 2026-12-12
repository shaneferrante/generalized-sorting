import OptimalSorting.RepairRouting

namespace OptimalSorting.RepairProcedures
open GeneralizedSorting GeneralizedSorting.Machine
open RepairStateMachine (mask certData)
open EdgeMatrixMachine (matrix)
variable {n : ℕ}

def pairContext (Q : Finset (Fin n × Fin n)) (A : Finset (Fin n)) (v w : Fin n) : Data :=
  .pair (matrix Q) (.pair (mask A) (.pair (Data.unary n) (.pair (Data.unary v.val) (Data.unary w.val))))

def pairValid : Proc :=
  let v := Route.get 3
  let w := Route.rest 4
  let mem := fun x => on (lookup .size) (.cons x (.get 1))
  let path := fun x y => on reach (tuple5 (.get 0) (.get 1) x (.get 2) y)
  conjunction (negate (on equal (.cons v w))) (conjunction (mem v) (conjunction (mem w)
    (conjunction (negate (path v w)) (negate (path w v)))))

theorem pairValid_ok (Q : Finset (Fin n × Fin n)) (A : Finset (Fin n)) (v w : Fin n) :
    Computes pairValid n (pairContext Q A v w) (Data.bit (decide ((RepairCertificate.pair v w).valid Q A))) := by
  let x := pairContext Q A v w
  have eq : Computes (on equal (.cons (.get 3) (.rest 4))) n x (Data.bit (decide (v=w))) :=
    on_ok _ _ (equal_ok v w)
  have seenV : Computes (on (lookup .size) (.cons (.get 3) (.get 1))) n x (Data.bit (decide (v∈A))) := on_ok _ _ (mask_ok A v)
  have seenW : Computes (on (lookup .size) (.cons (.rest 4) (.get 1))) n x (Data.bit (decide (w∈A))) := on_ok _ _ (mask_ok A w)
  have vw : Computes (on reach (tuple5 (.get 0) (.get 1) (.get 3) (.get 2) (.rest 4))) n x (Data.bit (decide (processedReach Q A v w))) :=
    on_ok _ _ (reach_ok Q A v w)
  have wv : Computes (on reach (tuple5 (.get 0) (.get 1) (.rest 4) (.get 2) (.get 3))) n x (Data.bit (decide (processedReach Q A w v))) :=
    on_ok _ _ (reach_ok Q A w v)
  simpa only [pairValid,RepairCertificate.valid,Bool.decide_and,decide_not] using
    and_ok (negate_ok eq) (fun _ => and_ok seenV (fun _ => and_ok seenW (fun _ => and_ok (negate_ok vw) (fun _ => negate_ok wv))))

def certContext (c : RepairCertificate n) (Q : Finset (Fin n × Fin n)) (A : Finset (Fin n)) : Data :=
  .pair (certData c) (.pair (matrix Q) (.pair (mask A) (Data.unary n)))

def certValid : Proc :=
  let cert := Route.get 0
  let payload := Route.snd cert
  let single := negate (on (lookup .size) (.cons payload (.get 2)))
  let two := on pairValid (tuple5 (.get 1) (.get 2) (.rest 3) (.fst payload) (.snd payload))
  branch cert.proc (branch (.fst cert : Route).proc two single) zero

theorem certValid_ok (c : RepairCertificate n) (Q : Finset (Fin n × Fin n)) (A : Finset (Fin n)) :
    Computes certValid n (certContext c Q A) (Data.bit (decide (c.valid Q A))) := by
  cases c with
  | none =>
    apply branch_ok ((Route.get 0).correct n _) (fun _ => zero_ok _ _)
    intro a b h; cases h
  | single v =>
    apply branch_ok ((Route.get 0).correct n _) (by intro h; cases h)
    intro _ _ _
    apply branch_ok ((Route.fst (.get 0)).correct n _) _ (by intro a b h; cases h)
    intro _
    have hk : Computes (on (lookup .size) (.cons (.snd (.get 0)) (.get 2))) n (certContext (.single v) Q A)
        (Data.bit (decide (v∈A))) := on_ok _ _ (mask_ok A v)
    simpa only [RepairCertificate.valid,decide_not] using negate_ok hk
  | pair v w =>
    apply branch_ok ((Route.get 0).correct n _) (by intro h; cases h)
    intro _ _ _
    apply branch_ok ((Route.fst (.get 0)).correct n _) (by intro h; cases h)
    intro _ _ _
    exact on_ok _ _ (pairValid_ok Q A v w)

end OptimalSorting.RepairProcedures
