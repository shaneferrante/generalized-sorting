import OptimalSorting.CanonicalChoice

namespace OptimalSorting.CanonicalReplay
open Model Finset SearchProgram.Layout
variable {n : ℕ} {G : Graph n}

def trace (p : SearchProgram.Layout G) (h : Hidden G) (known : ℕ → Finset ℕ) (I S : Finset ℕ) :
    ℕ → Finset ℕ → Finset ℕ → List (Finset ℕ) × ℕ
  | 0,_,_ => ([],0)
  | k+1,A,T =>
    match CanonicalChoice.first (p.choices known I S A T) with
    | none => ([],0)
    | some y =>
      let U := p.neighbors y \ T
      let good := U ∩ (p.truth h).good y
      let tail := trace p h known I S k (insert y A) (T ∪ good)
      (good :: tail.1,U.card+tail.2)

theorem trace_run {α : Type} (p : SearchProgram.Layout G) (h : Hidden G) (known : ℕ → Finset ℕ) (I S : Finset ℕ)
    (k : ℕ) (A T : Finset ℕ) (finish : List (Finset ℕ) → Model.Program G α) (bits : ℕ → Bool) (i : ℕ) :
    let z := trace p h known I S k A T
    let r := Model.run h bits (finish z.1) i
    Model.run h bits (p.replay known I S k A T finish) i = ⟨r.value,z.2+r.queries,r.bits⟩ := by
  induction k generalizing A T finish with
  | zero => simp [trace,replay]
  | succ k ih =>
    by_cases hc : (p.choices known I S A T).Nonempty
    · simp only [trace,replay,CanonicalChoice.first,dif_pos hc,p.learn_run h bits i _ _ sdiff_subset,ih]
      congr 1; omega
    · simp [trace,replay,CanonicalChoice.first,hc]

theorem bounded (p : SearchProgram.Layout G) (h : Hidden G) (known : ℕ → Finset ℕ) (I S : Finset ℕ) (k : ℕ) (A T : Finset ℕ) :
    let z := trace p h known I S k A T
    z.1.length ≤ k ∧ ∀ g ∈ z.1, ∃ y∈S, g ⊆ p.neighbors y := by
  induction k generalizing A T with
  | zero => simp [trace]
  | succ k ih =>
    simp only [trace]
    split
    · simp
    next y hy =>
      have hm : y∈p.choices known I S A T := by
        unfold CanonicalChoice.first at hy
        split at hy
        next hc => cases hy; exact min'_mem _ hc
        next => contradiction
      let U := p.neighbors y \ T
      let good := U ∩ (p.truth h).good y
      obtain ⟨hlen,sub⟩ := ih (insert y A) (T∪good)
      exact ⟨Nat.succ_le_succ hlen,fun z hz => (List.mem_cons.mp hz).elim
        (fun e => ⟨y,(mem_sdiff.mp (mem_filter.mp hm).1).1,e ▸ inter_subset_left.trans sdiff_subset⟩) (sub z)⟩

end OptimalSorting.CanonicalReplay
