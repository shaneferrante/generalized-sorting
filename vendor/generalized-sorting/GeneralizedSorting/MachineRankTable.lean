import GeneralizedSorting.MachineTopologicalHeap

namespace GeneralizedSorting.Machine

/-- Scatter consecutive positions into a table indexed by vertex. -/
def fillRanks {N : ℕ} : List (Fin N) → ℕ → List Data → List Data
  | [], _, table => table
  | v :: vs, k, table => fillRanks vs (k + 1) (table.set v.val (Data.unary k))

theorem fillRanks_length {N : ℕ} (vs : List (Fin N)) (k : ℕ) (table : List Data) :
    (fillRanks vs k table).length = table.length := by
  induction vs generalizing k table with
  | nil => rfl
  | cons v vs ih => simp only [fillRanks, ih, List.length_set]

theorem fillRanks_unchanged {N : ℕ} (vs : List (Fin N)) (k : ℕ) (table : List Data)
    (v : Fin N) (hv : v ∉ vs) : (fillRanks vs k table)[v.val]? = table[v.val]? := by
  induction vs generalizing k table with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hv
    rw [fillRanks, ih (k + 1) _ hv.2]
    have hval : v.val ≠ x.val := fun h => hv.1 (Fin.ext h)
    simp [Ne.symm hval]

theorem fillRanks_position {N : ℕ} (vs : List (Fin N)) (k : ℕ) (table : List Data)
    (hlen : table.length = N) (hnd : vs.Nodup) (v : Fin N) (hv : v ∈ vs) :
    (fillRanks vs k table)[v.val]? = some (Data.unary (k + vs.idxOf v)) := by
  induction vs generalizing k table with
  | nil => simp at hv
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    by_cases hvx : v = x
    · subst v
      rw [fillRanks, fillRanks_unchanged xs (k + 1) _ x hx]
      simp [hlen, x.isLt]
    · have hmem : v ∈ xs := (List.mem_cons.mp hv).resolve_left hvx
      have hh := ih (k + 1) (table.set x.val (Data.unary k)) (by simpa using hlen) hxs hmem
      simpa [fillRanks, List.idxOf_cons_ne _ (Ne.symm hvx), Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

def rankWriteRegisters : Fin 5 → Fin 8 := ![3, 1, 2, 5, 6]
theorem rankWriteRegisters_injective : Function.Injective rankWriteRegisters := by decide

def rankInitializeBody : Code 8 := .seq (.op (.pair 1 4 1)) (.op (.right 7 7))
def rankInitializeLoop : Code 8 := .loop 7 rankInitializeBody

def rankFillBody : Code 8 := .seq (.op (.left 3 0))
  (.seq (writeCode.rename rankWriteRegisters) (.seq (.op (.pair 2 4 2)) (.op (.right 0 0))))
def rankFillLoop : Code 8 := .loop 0 rankFillBody

def rankTableCode : Code 8 := .seq (.op (.clear 1)) (.seq (.op (.clear 2))
  (.seq (.op (.clear 4)) (.seq rankInitializeLoop rankFillLoop)))

theorem rankInitializeLoop_exec (n : ℕ) (table : List Data) (s : Store 8)
    (h7 : s 7 = Data.unary n) (h1 : s 1 = Data.list table) (h4 : s 4 = .nil) :
    ∃ out, Exec rankInitializeLoop s out (4 * n + 1) ∧
      out 1 = Data.list (List.replicate n Data.nil ++ table) := by
  induction n generalizing table s with
  | zero => exact ⟨s, Exec.loop_nil h7, by simpa using h1⟩
  | succ n ih =>
    let a := (Op.pair (1 : Fin 8) 4 1).apply s
    let b := (Op.right (7 : Fin 8) 7).apply a
    have hb7 : b 7 = Data.unary n := by simp [b, a, Op.apply, h7, Data.unary, Data.right]
    have hb1 : b 1 = Data.list (.nil :: table) := by simp [b, a, Op.apply, h1, h4, Data.list]
    have hb4 : b 4 = .nil := by simpa [b, a, Op.apply] using h4
    obtain ⟨out, ho, ho1⟩ := ih (.nil :: table) b hb7 hb1 hb4
    refine ⟨out, ?_, ?_⟩
    · have hh := Exec.loop_pair h7 (Exec.seq (Exec.op (.pair 1 4 1) s) (Exec.op (.right 7 7) a)) ho
      convert hh using 1
      omega
    · simpa only [List.replicate_succ', List.append_assoc, List.singleton_append] using ho1

theorem rankFillBody_exec {N : ℕ} (v : Fin N) (vs : List (Fin N)) (k : ℕ) (table : List Data)
    (s : Store 8) (hlen : table.length = N)
    (h0 : s 0 = Data.list ((v :: vs).map (fun v => Data.unary v.val)))
    (h1 : s 1 = Data.list table) (h2 : s 2 = Data.unary k) (h4 : s 4 = .nil) :
    ∃ out, Exec rankFillBody s out (14 * v.val + 15) ∧
      out 0 = Data.list (vs.map (fun v => Data.unary v.val)) ∧
      out 1 = Data.list (table.set v.val (Data.unary k)) ∧ out 2 = Data.unary (k + 1) := by
  let a := (Op.left (3 : Fin 8) 0).apply s
  obtain ⟨small, hw, ho⟩ := writeCode_set_exec v.val table (Data.unary k) (a ∘ rankWriteRegisters)
    (by simp [hlen]) (by simp [a, Op.apply, h0, Data.list, Data.left, rankWriteRegisters])
    (by simpa [a, Op.apply, rankWriteRegisters] using h1) (by simpa [a, Op.apply, rankWriteRegisters] using h2)
  obtain ⟨mid, hm, hp⟩ := hw.rename rankWriteRegisters rankWriteRegisters_injective a rfl
  have hm0 : mid 0 = Data.list ((v :: vs).map (fun v => Data.unary v.val)) := by
    simpa [a, Op.apply] using (hm.frame 0 (by decide)).trans h0
  have hm1 := (congrFun hp 1).trans ho
  have hm2 : mid 2 = Data.unary k := by simpa [a, Op.apply] using (hm.frame 2 (by decide)).trans h2
  have hm4 : mid 4 = .nil := by simpa [a, Op.apply] using (hm.frame 4 (by decide)).trans h4
  let b := (Op.pair (2 : Fin 8) 4 2).apply mid
  let out := (Op.right (0 : Fin 8) 0).apply b
  refine ⟨out, ?_, ?_, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.left 3 0) s) (Exec.seq hm
      (Exec.seq (Exec.op (.pair 2 4 2) mid) (Exec.op (.right 0 0) b)))
    convert hh using 1
    omega
  · simp [out, b, Op.apply, hm0, Data.list, Data.right]
  · simpa [out, b, Op.apply] using hm1
  · simp [out, b, Op.apply, hm2, hm4, Data.unary]

theorem rankFillLoop_exec {N : ℕ} (vs : List (Fin N)) (k : ℕ) (table : List Data)
    (s : Store 8) (hlen : table.length = N)
    (h0 : s 0 = Data.list (vs.map (fun v => Data.unary v.val)))
    (h1 : s 1 = Data.list table) (h2 : s 2 = Data.unary k) (h4 : s 4 = .nil) :
    ∃ out c, Exec rankFillLoop s out c ∧ c ≤ vs.length * (14 * N + 16) + 1 ∧
      out 1 = Data.list (fillRanks vs k table) := by
  induction vs generalizing k table s with
  | nil => exact ⟨s, 1, Exec.loop_nil h0, by simp, h1⟩
  | cons v vs ih =>
    obtain ⟨mid, hm, hm0, hm1, hm2⟩ := rankFillBody_exec v vs k table s hlen h0 h1 h2 h4
    have hm4 := (hm.frame 4 (by decide)).trans h4
    obtain ⟨out, c, ho, hc, ho1⟩ := ih (k + 1) (table.set v.val (Data.unary k)) mid
      (by simpa using hlen) hm0 hm1 hm2 hm4
    refine ⟨out, 1 + (14 * v.val + 15) + c, Exec.loop_pair (by simpa [Data.list] using h0) hm ho, ?_, ho1⟩
    have hv := v.isLt
    simp only [List.length_cons]
    nlinarith

theorem rankTableCode_exec {N : ℕ} (vs : List (Fin N)) (s : Store 8)
    (h0 : s 0 = Data.list (vs.map (fun v => Data.unary v.val))) (h7 : s 7 = Data.unary N) :
    ∃ out c, Exec rankTableCode s out c ∧ c ≤ vs.length * (14 * N + 16) + 4 * N + 9 ∧
      out 1 = Data.list (fillRanks vs 0 (List.replicate N Data.nil)) := by
  let a := (Op.clear (1 : Fin 8)).apply s
  let b := (Op.clear (2 : Fin 8)).apply a
  let d := (Op.clear (4 : Fin 8)).apply b
  obtain ⟨mid, hm, hm1⟩ := rankInitializeLoop_exec N [] d (by simpa [d, b, a, Op.apply] using h7)
    (by simp [d, b, a, Op.apply, Data.list]) (by simp [d, Op.apply])
  obtain ⟨out, c, ho, hc, ho1⟩ := rankFillLoop_exec vs 0 (List.replicate N Data.nil) mid (by simp)
    (by simpa [d, b, a, Op.apply] using (hm.frame 0 (by decide)).trans h0)
    (by simpa using hm1)
    (by simpa [d, b, a, Op.apply, Data.unary] using hm.frame 2 (by decide))
    (by simpa [d, b, a, Op.apply] using hm.frame 4 (by decide))
  refine ⟨out, c + 4 * N + 8, ?_, by omega, ho1⟩
  have hh := Exec.seq (Exec.op (.clear 1) s) (Exec.seq (Exec.op (.clear 2) a)
    (Exec.seq (Exec.op (.clear 4) b) (Exec.seq hm ho)))
  convert hh using 1
  omega

def initialRankData {N : ℕ} (Q : Finset (Fin N × Fin N)) (h : Nonempty (Extension Q)) : Data :=
  Data.list ((List.finRange N).map (fun v => Data.unary (initialRank Q h v).val))

theorem fillRanks_topoList {N : ℕ} (Q : Finset (Fin N × Fin N)) (h : Nonempty (Extension Q)) :
    fillRanks (topoList Q) 0 (List.replicate N Data.nil) =
      (List.finRange N).map (fun v => Data.unary (initialRank Q h v).val) := by
  apply List.ext_getElem
  · simp [fillRanks_length]
  · intro i hi hj
    have hiN : i < N := by simpa [fillRanks_length] using hi
    have hh := fillRanks_position (topoList Q) 0 (List.replicate N Data.nil) (by simp)
      (topoList_nodup Q h) ⟨i, hiN⟩ (topoList_mem Q h _)
    simpa [List.getElem?_eq_getElem hi, initialRank_val] using hh

theorem rankTableCode_initialRank {N : ℕ} (Q : Finset (Fin N × Fin N)) (h : Nonempty (Extension Q))
    (s : Store 8) (h0 : s 0 = Data.list ((topoList Q).map (fun v => Data.unary v.val)))
    (h7 : s 7 = Data.unary N) :
    ∃ out c, Exec rankTableCode s out c ∧ c ≤ 14 * N * N + 20 * N + 9 ∧ out 1 = initialRankData Q h := by
  obtain ⟨out, c, he, hc, ho⟩ := rankTableCode_exec (topoList Q) s h0 h7
  refine ⟨out, c, he, ?_, ?_⟩
  · rw [topoList_length Q h] at hc
    nlinarith
  · simpa only [fillRanks_topoList, initialRankData] using ho

end GeneralizedSorting.Machine
