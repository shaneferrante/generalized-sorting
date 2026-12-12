import OptimalSorting.FairTapes
import OptimalSorting.Cache

namespace OptimalSorting
open Model FiniteProgram FairCompiler SampleCount Phases Real

def rawSort {n : ℕ} (G : Graph n) : Program G (List (Vertex n)) :=
  compile (fallback G) (idealSort G) (n+32)

def sort {n : ℕ} (G : Graph n) : Program G (List (Vertex n)) := cached (rawSort G) []

theorem sort_exact {n : ℕ} (G : Graph n) (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) :
    (run h bits (sort G) i).value = h.order := by
  rw [sort,(cached_empty h bits (rawSort G) i).1]
  exact compile_exact h _ _ bits _ (ideal_sorting G h).1
    (fun j => by rw [fallback_exact]) _ _

private theorem overhead_power (n : ℕ) : 2*n^2 ≤ 2^(n+32) := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases h : n < 3
    · interval_cases n <;> decide
    · have hn : 3 ≤ n := by omega
      have hstep : (n+1)^2 ≤ 2*n^2 := by nlinarith [Nat.mul_le_mul hn hn, Nat.mul_le_mul_left n hn]
      calc
        _ ≤ 2*(2*n^2) := Nat.mul_le_mul_left _ hstep
        _ ≤ 2*2^(n+32) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [show n+1+32=n+32+1 by omega,pow_succ 2 (n+32),Nat.mul_comm]

theorem raw_sort_query_bound {n : ℕ} (G : Graph n) (h : Hidden G) (hn : 1 ≤ n) :
    fairCost h (rawSort G) ≤ (idealQueryFactor+1:ℕ)*n*L n := by
  have hlen : G.edges.length ≤ n^2 := by
    simpa only [Repair.allEdges,List.toFinset_card_of_nodup G.nodup.attach,List.length_attach] using Partial.edge_count (Repair.allEdges G)
  have hh := compile_cost h (idealSort G) (fallback G) ((n:ℝ)^2) (by positivity)
    ((fallback_cost h).le.trans (by exact_mod_cast hlen)) (n+32)
  have ho : 2*(n:ℝ)^2*(1/2:ℝ)^(n+32) ≤ 1 := by
    rw [one_div,inv_pow,← div_eq_mul_inv,div_le_one (by positivity)]; exact_mod_cast overhead_power n
  have hL : 1 ≤ L n := by
    have hl := Nat.le_pow_clog (by decide : 1 < 2) (n+2)
    change n+2 ≤ 2^(L n) at hl
    by_contra! hy; rw [show L n=0 by omega,pow_zero] at hl; omega
  have hnl : (1:ℝ) ≤ n*L n := by exact_mod_cast Nat.mul_pos hn hL
  change fairCost h (rawSort G) ≤ _ at hh
  have hi := (ideal_sorting G h).2
  push_cast; linarith only [hi,hh,ho,hnl]

theorem sort_query_bound {n : ℕ} (G : Graph n) (h : Hidden G) (hn : 1 ≤ n) :
    fairCost h (sort G) ≤ (idealQueryFactor+1:ℕ)*n*L n := by
  let m := max (bitDepth (sort G)) (bitDepth (rawSort G))
  have hc := average_mono (α := Tape m Bool) _ _ (fun w => (Nat.cast_le (α := ℝ)).mpr
    ((cached_empty h (tape w) (rawSort G) 0).2.2.trans (min_le_left ..)))
  have he (p : Program G (List (Vertex n))) (hp : bitDepth p ≤ m) :
      average (fun w : Tape m Bool => ((run h (tape w) p 0).queries:ℝ)) = fairCost h p := by
    simpa only [one_mul,add_zero] using tape_mean h p 1 (fun _ => 0) m hp
  change average (fun w : Tape m Bool => ((run h (tape w) (sort G) 0).queries:ℝ)) ≤ _ at hc
  rw [he _ (le_max_left ..),he _ (le_max_right ..)] at hc
  exact hc.trans (raw_sort_query_bound G h hn)

theorem logarithmic_scale {n : ℕ} (hn : 2 ≤ n) : (L n:ℝ) ≤ (3/log 2)*log n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : log 2 ≤ log n := log_le_log (by norm_num) hn'
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hb : 0 ≤ logb (2:ℝ) (((n+2):ℕ):ℝ) := logb_nonneg (by norm_num) (by push_cast; linarith)
  have hh := (Nat.ceil_lt_add_one hb).le
  have hid : ⌈logb (2:ℝ) (((n+2):ℕ):ℝ)⌉₊ = L n := Real.natCeil_logb_natCast 2 _
  rw [hid,Real.logb,Nat.cast_add,Nat.cast_ofNat] at hh
  have hhi : log (n+2:ℝ) ≤ log 2 + log n := by
    rw [← log_mul (by norm_num) (by linarith : (n:ℝ) ≠ 0)]
    exact log_le_log (by positivity) (by linarith)
  change (Nat.clog 2 (n+2):ℝ) ≤ _
  apply hh.trans
  rw [show (3/log 2)*log n = (3*log n)/log 2 by ring]
  apply (le_div_iff₀ hp).mpr
  rw [add_mul,div_mul_cancel₀ _ hp.ne']; linarith only [hlog,hhi]

/-- Exact recovery on every tape and O(n log n) expected legal queries. The
expectation is over actual interpreter runs on independent unbiased bits. -/
theorem fair_sorting_queries {n : ℕ} (G : Graph n) (h : Hidden G) (hn : 2 ≤ n) :
    (∀ bits i, (run h bits (sort G) i).value = h.order) ∧
    ∀ m ≥ bitDepth (sort G), average (fun w : Tape m Bool => ((run h (tape w) (sort G) 0).queries:ℝ)) ≤
      ((idealQueryFactor+1:ℕ)*(3/log 2))*(n:ℝ)*log n := by
  refine ⟨sort_exact G h,?_⟩
  intro m hm
  have he := tape_mean h (sort G) 1 (fun _ => 0) m hm
  simp only [one_mul,add_zero] at he
  apply he.le.trans ((sort_query_bound G h (by omega)).trans ?_)
  exact (mul_le_mul_of_nonneg_left (logarithmic_scale hn) (by positivity)).trans_eq (by ring)

end OptimalSorting
