import OptimalSorting.HighProbabilitySorting
import OptimalSorting.FairTapes

/-! Transfer the distributional statement about physical comparisons to the
existing bounded-rejection compiler and its fair-tape interpreter. -/
namespace OptimalSorting.HighProbability
open Model FiniteProgram SampleCount FairCompiler GeneralizedSorting
variable {n : ℕ} {G : Graph n} {α β : Type}

noncomputable def fairTail (h : Hidden G) (bound : ℕ) : Program G α → ℕ → ℝ
  | .done _, q => if bound < q then 1 else 0
  | .ask e k, q => fairTail h bound (k (h.answer e)) (q+1)
  | .coin k, q => (fairTail h bound (k false) q + fairTail h bound (k true) q)/2

private theorem tail_range (h : Hidden G) (bound : ℕ) (p : Program G α) (q : ℕ) :
    0 ≤ fairTail h bound p q ∧ fairTail h bound p q ≤ 1 := by
  induction p generalizing q with
  | done => unfold fairTail; split <;> norm_num
  | ask e k ih => exact ih _ _
  | coin k ih =>
    rw [fairTail]
    constructor <;> linarith [(ih false q).1,(ih false q).2,(ih true q).1,(ih true q).2]

private theorem tail_bits (h : Hidden G) (bound q : ℕ) [Fintype α] (bits : BitProgram α)
    (k : α → Program G β) :
    fairTail h bound (withBits bits k) q = finiteExpect bits.law (fun a => fairTail h bound (k a) q) := by
  induction bits with
  | ret => simp [withBits,BitProgram.law,finiteExpect_pure]
  | flip f ih => simp [withBits,fairTail,BitProgram.law,finiteExpect_bind,finiteExpect_uniform,Fin.sum_univ_two,ih]; ring

theorem compile_tail (h : Hidden G) (p : FiniteProgram G α) (rescue : Program G α) (bound q t : ℕ) :
    fairTail h bound (compile rescue p t) q ≤
      mean h (measureQueries p q) (fun v => if bound < v.2 then 1 else 0) + 2*(1/2:ℝ)^t := by
  induction p generalizing q t with
  | done x => exact le_add_of_nonneg_right (by positivity)
  | ask e k ih => simpa only [compile,fairTail,measureQueries,mean,eval,zero_add] using ih (h.answer e) (q+1) t
  | draw d hd k ih =>
    let f := fun x => fairTail h bound (compile rescue (k x) (t+1)) q
    rw [compile,tail_bits,boundedUniformProgram_law]
    have up (a : Option (Fin d)) : fairTail h bound
        (match a with | none => rescue | some x => compile rescue (k x) (t+1)) q ≤ a.elim 1 f := by
      cases a with
      | none => exact (tail_range ..).2
      | some x => rfl
    apply (finiteExpect_mono _ up).trans
    apply (uniform_bound d t hd 1 (by norm_num) f (fun i => (tail_range ..).1)).trans
    have hh := average_mono _ _ (fun i => ih i q (t+1))
    letI := Fin.pos_iff_nonempty.mp hd
    rw [average_add,average_const,pow_succ] at hh
    change average f ≤ _ at hh
    change 1*(1/2:ℝ)^t+average f ≤ average _ + 2*(1/2:ℝ)^t
    dsimp only [mean] at hh
    linarith only [hh]

theorem tape_tail (h : Hidden G) (p : Program G α) (bound q m : ℕ) (hm : bitDepth p ≤ m) :
    average (fun w : Tape m Bool => if bound < q+(run h (tape w) p 0).queries then (1:ℝ) else 0) =
      fairTail h bound p q := by
  induction p generalizing q m with
  | done x => simp [run,fairTail,average_const]
  | ask e k ih =>
    have hh := ih (h.answer e) (q+1) m ((branch_depth k _).trans hm)
    simpa only [run,fairTail,Nat.add_assoc,Nat.add_comm 1] using hh
  | coin k ih =>
    change 1+max _ _ ≤ m at hm
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [average_cons]; simp only [run,cons_head]
    have shift (b : Bool) (w : Tape m Bool) :
        run h (tape (Fin.cons b w)) (k b) 1 = run h (tape w) (k b) 0 := by
      simpa only [Nat.add_zero,cons_tail] using run_shift h (k b) (tape (Fin.cons b w)) 1 0
    simp_rw [shift]
    have hh (b : Bool) := ih b q m (by have := branch_depth k b; omega)
    simp_rw [hh]; simp [average,fairTail,add_comm]

/-- Finite fair bitstrings induce the query tail of the compiled predictor,
repair, restart and fallback. Bounded rejection adds an exponentially small
probability, independent of the graph and of the number of integer draws. -/
theorem fair_sorting_from_prediction (h : Hidden G) (hn : 2 ≤ n)
    (front : FiniteProgram G (Option (Edge G → Bool))) (A B c : ℕ) (hc : c ≤ n)
    (cap : maxQueries front ≤ B*n*Phases.L n)
    (accuracy : mean h front (failedPrediction h (A*n*Phases.L n)) ≤ 1 / ((n:ℝ)+1)^2) :
    let sorter := compile (fallback G) (withFallback front (A*n*Phases.L n)) (n+32)
    (∀ bits, (run h bits sorter 0).value = h.order) ∧
      ∀ m, bitDepth sorter ≤ m →
        average (fun w : Tape m Bool =>
          if c*((B+2*A+20)*n*Phases.L n) < (run h (tape w) sorter 0).queries then (1:ℝ) else 0) ≤
            ((n:ℝ)^c)⁻¹ + 2*(1/2:ℝ)^(n+32) := by
  obtain ⟨exactSort,tail⟩ := sorting_from_prediction h hn front A B c hc cap accuracy
  constructor
  · intro bits
    exact compile_exact h _ _ bits _ exactSort (fun j => by rw [fallback_exact]) _ _
  · intro m hm
    simpa only [Nat.zero_add,← tape_tail h _ _ 0 m hm] using
      (compile_tail h (withFallback front _) (fallback G) (c*((B+2*A+20)*n*Phases.L n)) 0 (n+32)).trans
        (add_le_add_right tail _)

end OptimalSorting.HighProbability
