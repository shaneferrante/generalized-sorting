import OptimalSorting.FairCompiler

namespace OptimalSorting.FairCompiler
open Model SampleCount Finset
variable {n : ℕ} {G : Graph n} {α : Type}

def bitDepth : Program G α → ℕ
  | .done _ => 0
  | .ask _ k => max (bitDepth (k false)) (bitDepth (k true))
  | .coin k => 1+max (bitDepth (k false)) (bitDepth (k true))

theorem branch_depth (k : Bool → Program G α) (b : Bool) :
    bitDepth (k b) ≤ max (bitDepth (k false)) (bitDepth (k true)) := by
  cases b
  · exact le_max_left .. 
  · exact le_max_right ..

def tape {m : ℕ} (w : Tape m Bool) (i : ℕ) := if hi : i<m then w ⟨i,hi⟩ else false

theorem run_shift (h : Hidden G) (p : Program G α) (w : ℕ → Bool) (i j : ℕ) :
    run h w p (i+j) = run h (fun a => w (i+a)) p j := by
  induction p generalizing j with
  | done => rfl
  | ask e k ih => simp [run,ih]
  | coin k ih => simp only [run]; rw [Nat.add_assoc,ih]

theorem cons_head {m : ℕ} (b : Bool) (w : Tape m Bool) : tape (Fin.cons b w) 0 = b := by
  simp [tape,Fin.cons]

theorem cons_tail {m : ℕ} (b : Bool) (w : Tape m Bool) : (fun i => tape (Fin.cons b w) (1+i)) = tape w := by
  funext i; by_cases hi : i<m
  · simp [tape,hi,Fin.cons,Nat.one_add]
  · have hh : ¬1+i<m+1 := by omega
    simp [tape,hi,hh]

/-- The recursive fair value is the actual mean of the tape interpreter over
all equally likely bit strings of any sufficient public length. -/
theorem tape_mean (h : Hidden G) (p : Program G α) (c : ℝ) (f : α → ℝ) (m : ℕ) (hm : bitDepth p ≤ m) :
    average (fun w : Tape m Bool => c*(run h (tape w) p 0).queries + f (run h (tape w) p 0).value) =
      fairEval h c f p := by
  induction p generalizing m with
  | done => simp [run,fairEval,average_const]
  | ask e k ih =>
    have h := ih (h.answer e) m ((branch_depth k _).trans hm)
    simp only [run,Nat.cast_add,Nat.cast_one,fairEval]
    convert congrArg (fun x => c+x) h using 1
    simp_rw [show ∀ (z y : ℝ), c*(z+1)+y = c+(c*z+y) by intros; ring,average_add,average_const]
  | coin k ih =>
    change 1+max _ _ ≤ m at hm
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [average_cons]; simp only [run,cons_head]
    have hshift (b : Bool) (w : Tape m Bool) : run h (tape (Fin.cons b w)) (k b) 1 = run h (tape w) (k b) 0 := by
      simpa only [Nat.add_zero,cons_tail] using run_shift h (k b) (tape (Fin.cons b w)) 1 0
    simp_rw [hshift]
    have hh (b : Bool) := ih b m (by have := branch_depth k b; omega)
    simp_rw [hh]; simp [average,fairEval,add_comm]

theorem fallback_cost (h : Hidden G) : fairCost h (fallback G) = G.edges.length := by
  rw [fairCost,← tape_mean h (fallback G) 1 _ _ le_rfl]
  simp only [fallback_exact,one_mul,add_zero,average_const]

end OptimalSorting.FairCompiler
