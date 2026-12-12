import OptimalSorting.RepairProcedures
import GeneralizedSorting.MachineSourceSemantics

namespace OptimalSorting.RepairProcedures
open GeneralizedSorting.Machine
variable {n : ℕ}

theorem fold_history (v : ℕ → Data) (k : ℕ) : foldDown (fun j _ => v j) k (v k)=v 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem descend_history (body : Proc) (count : Budget) (env : Data) (value : ℕ → Data) (k : ℕ) (hk : k≤count.eval n)
    (step : ∀ j<k, Computes body n (.pair (Data.unary j) (.pair (value (j+1)) env)) (value j)) :
    Computes (descend body count) n (.pair (Data.unary k) (.pair (value k) env)) (value 0) := by
  rw [← fold_history value k]
  apply descend_ok body count env (fun j _ => value j) k (value k) hk (fun j y => j≤k ∧ y=value j) ⟨le_refl _,rfl⟩
  rintro j _ ⟨hj,rfl⟩
  exact ⟨step j hj,by omega,rfl⟩

theorem descend_vertices {α : Type} (body : Proc) (env : Data) (enc : α → Data) (z : α) (step : Fin n → α → α)
    (one : ∀ (j : Fin n) (a : α), Computes body n (.pair (Data.unary j.val) (.pair (enc a) env)) (enc (step j a))) :
    Computes (descend body .size) n (.pair (Data.unary n) (.pair (enc z) env)) (enc ((List.finRange n).foldr step z)) := by
  let value := fun k => enc (((List.finRange n).drop k).foldr step z)
  have h := descend_history (n:=n) body .size env value n (le_refl _) (by
    intro j hj
    have drop := List.drop_eq_getElem_cons (l:=List.finRange n) (show j<(List.finRange n).length by simpa using hj)
    change Computes body n _ (enc (((List.finRange n).drop j).foldr step z))
    rw [drop,List.foldr_cons]
    simpa [value] using one (⟨j,hj⟩ : Fin n) (((List.finRange n).drop (j+1)).foldr step z))
  have empty : (List.finRange n).drop n=[] := List.drop_eq_nil_of_le (by simp)
  simpa [value,empty] using h

/-- Field projections for a right-nested argument tuple. -/
def tail : ℕ → Proc
  | 0 => ident
  | k+1 => seq right (tail k)

def field (k : ℕ) := seq (tail k) left

def tailValue : ℕ → Data → Data
  | 0,d => d
  | k+1,d => tailValue k d.right

theorem tail_ok (k : ℕ) (n : ℕ) (d : Data) : Computes (tail k) n d (tailValue k d) := by
  induction k generalizing d with
  | zero => exact id_ok _ _
  | succ k ih => exact seq_ok (right_ok _ _) (ih _)

theorem field_ok (k : ℕ) (n : ℕ) (d : Data) : Computes (field k) n d (tailValue k d).left :=
  seq_ok (tail_ok _ _ _) (left_ok _ _)

def yes : Proc := pair zero zero
def negate (p : Proc) : Proc := branch p zero yes
def conjunction (p q : Proc) : Proc := branch p q zero
def disjunction (p q : Proc) : Proc := branch p yes q
def bind (p k : Proc) := seq (pair p ident) k

theorem yes_ok (n : ℕ) (x : Data) : Computes yes n x (Data.bit true) := pair_ok (zero_ok _ _) (zero_ok _ _)

theorem if_ok {test p q : Proc} {x y : Data} {b : Bool} (hb : Computes test n x (Data.bit b))
    (hy : b=true → Computes p n x y) (hn : b=false → Computes q n x y) : Computes (branch test p q) n x y := by
  cases b with
  | false => exact branch_ok hb (fun _ => hn rfl) (by intro _ _ he; cases he)
  | true => exact branch_ok hb (by intro he; cases he) (fun _ _ _ => hy rfl)

theorem negate_ok {p : Proc} {x : Data} {b : Bool} (h : Computes p n x (Data.bit b)) :
    Computes (negate p) n x (Data.bit (!b)) := if_ok h (by rintro rfl; exact zero_ok _ _) (by rintro rfl; exact yes_ok _ _)

theorem and_ok {p q : Proc} {x : Data} {a b : Bool} (hp : Computes p n x (Data.bit a)) (hq : a=true → Computes q n x (Data.bit b)) :
    Computes (conjunction p q) n x (Data.bit (a && b)) :=
  if_ok hp (by intro h; simpa [h] using hq h) (by rintro rfl; exact zero_ok _ _)

theorem bind_ok {p k : Proc} {x a b : Data} (hp : Computes p n x a) (hk : Computes k n (.pair a x) b) :
    Computes (bind p k) n x b := seq_ok (pair_ok hp (id_ok _ _)) hk

end OptimalSorting.RepairProcedures
