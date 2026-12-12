import OptimalSorting.UniformDrawRAM
import OptimalSorting.RandomBitTheorem

/-! Charge every integer draw in the complete sorter its bounded-word RAM budget.
Public continuation computations and comparison handling have separate costs. -/
namespace OptimalSorting.SamplerWork
open Model FairCompiler DrawWork GeneralizedSorting UniformDrawMachine
variable {n : ℕ} {G : Graph n} {α β : Type}

def coinTape (bits : ℕ → Bool) (i : ℕ) : Fin 2 := if bits i then 1 else 0

theorem withBits_run (h : Hidden G) (bits : ℕ → Bool) (p : BitProgram α) (k : α → Program G β) (i : ℕ) :
    let r := p.run (coinTape bits) i
    let z := Model.run h bits (k r.1) r.2
    Model.run h bits (withBits p k) i = ⟨z.value,z.queries,(r.2-i)+z.bits⟩ := by
  induction p generalizing i with
  | ret x => simp [withBits,BitProgram.run]
  | flip f ih =>
    let a := coinTape bits i
    let r := (f a).run (coinTape bits) (i+1)
    have hmin : i+1 ≤ r.2 := ((f a).run_bits_le (coinTape bits) (i+1)).1
    change (let z := Model.run h bits (withBits (f a) k) (i+1); Model.Run.mk z.value z.queries (z.bits+1)) =
      (let z := Model.run h bits (k r.1) r.2; Model.Run.mk z.value z.queries ((r.2-i)+z.bits))
    rw [ih a (i+1)]
    change Model.Run.mk _ _ ((r.2-(i+1)+(Model.run h bits (k r.1) r.2).bits)+1) = _
    congr 1
    omega

structure Measured (α : Type) where
  result : Model.Run α
  sampling : ℕ

/-- Integer choices are taken directly from the word machine on the same fair
tape. A failed draw takes the rescue branch without drawing another integer. -/
def execute (h : Hidden G) (bits : ℕ → Bool) (rescue : Program G α) :
    FiniteProgram G α → ℕ → ℕ → Measured α
  | .done x, _, _ => ⟨⟨x,0,0⟩,0⟩
  | .ask e k, cap, i =>
    let z := execute h bits rescue (k (h.answer e)) cap i
    ⟨⟨z.result.value,z.result.queries+1,z.result.bits⟩,z.sampling⟩
  | .draw d _ k, cap, i =>
    let r := sample d cap (coinTape bits) i
    let z : Measured α := match r.1 with
      | none => ⟨Model.run h bits rescue r.2,0⟩
      | some x => execute h bits rescue (k x) (cap+1) r.2
    ⟨⟨z.result.value,z.result.queries,(r.2-i)+z.result.bits⟩, weightedBound d cap + z.sampling⟩

theorem execute_eq (h : Hidden G) (bits : ℕ → Bool) (rescue : Program G α) (p : FiniteProgram G α)
    (cap i : ℕ) : (execute h bits rescue p cap i).result = Model.run h bits (compile rescue p cap) i := by
  induction p generalizing cap i with
  | done => rfl
  | ask e k ih => simp [execute,compile,Model.run,ih]
  | draw d hd k ih =>
    rw [execute,compile,withBits_run,sample_eq]
    cases ((boundedUniformProgram d cap).run (coinTape bits) i).1 <;> simp [ih]

theorem execute_bound (h : Hidden G) (bits : ℕ → Bool) (rescue : Program G α) (p : FiniteProgram G α)
    (D T cap i : ℕ) (hd : work p ≤ D) (ht : cap+work p ≤ T) :
    (execute h bits rescue p cap i).sampling ≤ work p * weightedBound D T := by
  induction p generalizing cap i with
  | done => simp [execute,work]
  | ask e k ih =>
    have hw := child k (h.answer e)
    change work (k (h.answer e)) ≤ work (.ask e k) at hw
    exact (ih _ cap i (hw.trans hd) (by omega)).trans (Nat.mul_le_mul_right _ hw)
  | draw d hpos k ih =>
    let w := Finset.univ.sup fun j => work (k j)
    change d+w ≤ D at hd
    change cap+(d+w) ≤ T at ht
    have hbudget := weighted_mono (D := D) (T := T) (show d≤D by omega) (show cap≤T by omega)
    change _ ≤ (d+w)*weightedBound D T
    simp only [execute]
    cases hv : (sample d cap (coinTape bits) i).1 with
    | none =>
      simp only [Nat.add_zero]
      exact hbudget.trans (Nat.le_mul_of_pos_left _ (by omega))
    | some x =>
      have hw : work (k x) ≤ w := Finset.le_sup (f := fun j => work (k j)) (Finset.mem_univ x)
      have hz := ih x (cap+1) (sample d cap (coinTape bits) i).2 (by omega) (by omega)
      have hl : 1+work (k x) ≤ d+w := by omega
      exact (Nat.add_le_add hbudget hz).trans ((show weightedBound D T+work (k x)*weightedBound D T =
        (1+work (k x))*weightedBound D T by rw [Nat.add_mul,Nat.one_mul]) ▸ Nat.mul_le_mul_right _ hl)

open Polynomial

/-- A single polynomial pays the weighted instruction budget of every integer
sampler reached along the actual tape, with repetition, rejection and rescue. -/
theorem sorter_sampling_polynomial :
    ∃ Q : Polynomial ℕ, ∀ n (G : Graph n) (h : Hidden G) bits i,
      let z := execute h bits (fallback G) (idealSort G) (n+32) i
      z.result = Model.run h bits (rawSort G) i ∧ z.sampling ≤ Q.eval n := by
  obtain ⟨P,hP⟩ := bitLimit_polynomial
  let T := X+32+P
  let b := T*((44*P^2+87*P+90)+4)+3
  let W := 7*b*(P+T+7*b+C draw.codeSize+30)
  refine ⟨P*W,?_⟩
  intro n G h bits i
  refine ⟨execute_eq ..,?_⟩
  have hw : work (idealSort G) ≤ P.eval n := by
    rw [hP]; apply (sort_work G).trans
    exact Nat.le_mul_of_pos_right _ (by omega)
  have ht : T.eval n = n+32+P.eval n := by simp [T]
  have hz := execute_bound h bits (fallback G) (idealSort G) (P.eval n) (T.eval n) (n+32) i hw (by omega)
  apply hz.trans
  rw [eval_mul]
  apply Nat.mul_le_mul hw
  apply le_of_eq
  unfold weightedBound budget trialBound
  simp [W,b]

/-- Even with every repeated comparison charged, the implementation of the
choice nodes retains exact recovery and the full expected query guarantee. -/
theorem sorting_with_word_draws :
    ∃ P Q : Polynomial ℕ, ∀ n (G : Graph n) (h : Hidden G),
      (∀ bits i, let z := execute h bits (fallback G) (idealSort G) (n+32) i
        z.result.value = h.order ∧ z.result.bits ≤ P.eval n ∧ z.sampling ≤ Q.eval n) ∧
      (2 ≤ n → SampleCount.average (fun w : SampleCount.Tape (P.eval n) Bool =>
        ((execute h (tape w) (fallback G) (idealSort G) (n+32) 0).result.queries:ℝ)) ≤
        ((idealQueryFactor+1:ℕ)*(3/Real.log 2))*(n:ℝ)*Real.log n) := by
  obtain ⟨P,hP⟩ := bitLimit_polynomial
  obtain ⟨Q,hQ⟩ := sorter_sampling_polynomial
  refine ⟨P,Q,?_⟩
  intro n G h
  constructor
  · intro bits i
    obtain ⟨he,hc⟩ := hQ n G h bits i
    refine ⟨?_,?_,hc⟩
    · rw [he,← (cached_empty h bits (rawSort G) i).1]; exact sort_exact G h bits i
    · rw [he,hP]; exact (run_bits h _ bits i).trans (raw_sort_bits G)
  · intro hn
    simp only [execute_eq]
    have hdepth : bitDepth (rawSort G) ≤ P.eval n := hP n ▸ raw_sort_bits G
    have he := tape_mean h (rawSort G) 1 (fun _ => 0) _ hdepth
    simp only [one_mul,add_zero] at he
    apply he.le.trans ((raw_sort_query_bound G h (by omega)).trans ?_)
    exact (mul_le_mul_of_nonneg_left (logarithmic_scale hn) (by positivity)).trans_eq (by ring)

end OptimalSorting.SamplerWork
