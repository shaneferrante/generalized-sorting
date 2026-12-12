import OptimalSorting.PhaseDrawWork

namespace OptimalSorting.DrawWork
open Finset Model FiniteProgram FairCompiler GeneralizedSorting Repair Phases
variable {n : ℕ} {G : Graph n} {α : Type}

def repairLimit (n : ℕ) := 2*((n+1)^3*(9*(n+1)*n^2))
def drawLimit (n : ℕ) := stagesLimit n+repairLimit n
def bitLimit (n : ℕ) := drawLimit n*((n+32)+drawLimit n)

theorem translated_work (p : QueryProgram (graph G) α) : work (translate p) ≤ 2*p.bitCount := by
  induction p with
  | ret => exact le_rfl
  | flip k ih =>
    change 2+univ.sup (fun i => work (translate (k i))) ≤ 2*(1+max _ _)
    rw [Nat.mul_add,Nat.mul_one]
    apply Nat.add_le_add_left
    apply Finset.sup_le
    intro i _
    have hi : i=0 ∨ i=1 := by omega
    rcases hi with rfl | rfl
    · exact (ih 0).trans (Nat.mul_le_mul_left _ (le_max_left ..))
    · exact (ih 1).trans (Nat.mul_le_mul_left _ (le_max_right ..))
  | ask q k ih =>
    have hb (b : Bool) : work (translate (k b)) ≤ 2*max (k false).bitCount (k true).bitCount := by
      cases b
      · exact (ih false).trans (Nat.mul_le_mul_left _ (le_max_left ..))
      · exact (ih true).trans (Nat.mul_le_mul_left _ (le_max_right ..))
    rw [translate,askLegal]; split <;> exact max_le (hb _) (hb _)

theorem recover_work (pred : Edge G → Bool) : work (recover pred) ≤ repairLimit n := by
  have hf (s : Option (RepairState n)) : work (finish G s) ≤ 0 := by
    unfold finish; split
    · exact le_rfl
    · exact (fixed_zero ..).le
  apply (bind_bound _ _ _ hf).trans
  rw [Nat.add_zero]
  apply (translated_work _).trans
  apply Nat.mul_le_mul_left
  apply (repairLoop_bits ..).trans
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul _ (rejectionBits_le _)
  exact Nat.mul_le_mul_left 9 ((Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_two_pow_self.le))

theorem sort_work (G : Graph n) : work (idealSort G) ≤ drawLimit n := by
  unfold idealSort; split
  next hn => exact (bind_bound _ _ _ recover_work).trans (Nat.add_le_add_right (complete_work _ hn) _)
  next => exact (fixed_zero ..).le.trans (Nat.zero_le _)

theorem fallback_depth (G : Graph n) : bitDepth (fallback G) = 0 := by
  have hf (xs : List (Edge G)) (A : Finset (Arc n)) (f : Finset (Arc n) → List (Vertex n)) :
      bitDepth (queryList xs A f) = 0 := by
    induction xs generalizing A with
    | nil => rfl
    | cons e xs ih => simp only [queryList,bitDepth,ih,max_self]
  exact hf .. 

theorem cache_depth (p : Program G α) (c : Cache G) : bitDepth (cached p c) ≤ bitDepth p := by
  induction p generalizing c with
  | done => exact le_rfl
  | coin k ih => exact Nat.add_le_add_left (max_le_max (ih false c) (ih true c)) _
  | ask e k ih =>
    rw [cached]; split
    next b _ => exact (ih b c).trans (branch_depth k b)
    next => exact max_le_max (ih false _) (ih true _)

theorem raw_sort_bits (G : Graph n) : bitDepth (rawSort G) ≤ bitLimit n := by
  apply (compiled_bits _ _ _).trans _
  rw [fallback_depth,Nat.add_zero]
  exact Nat.mul_le_mul (sort_work G) (Nat.add_le_add_left (sort_work G) _)

theorem sort_bits (G : Graph n) : bitDepth (sort G) ≤ bitLimit n :=
  (cache_depth _ []).trans (raw_sort_bits G)

theorem run_bits (h : Hidden G) (p : Program G α) (tape : ℕ → Bool) (i : ℕ) :
    (run h tape p i).bits ≤ bitDepth p := by
  induction p generalizing i with
  | done => exact le_rfl
  | ask e k ih => exact (ih _ _).trans (branch_depth k _)
  | coin k ih =>
    change _+1 ≤ 1+_; rw [Nat.add_comm 1]
    exact Nat.add_le_add_right ((ih _ _).trans (branch_depth k _)) _

end OptimalSorting.DrawWork
