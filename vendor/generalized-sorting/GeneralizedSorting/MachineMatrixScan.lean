import GeneralizedSorting.MachineMatrixColumn

namespace GeneralizedSorting.Machine
theorem matrixColumnLoop_fixed {code : Code 48} {N bound : ℕ} {f : ℕ → ℕ → Bool}
    {base : Store 48} (spec : MatrixKernelSpec code N bound f base)
    (r : Fin 48) (hr : r ∈ ({40,41,42,43,45} : Finset (Fin 48))) :
    matrixScanRegisters r ∉ (matrixColumnLoop code).writes := matrixColumnBody_fixed spec r hr

theorem matrixColumnLoop_upper (code : Code 48) (r : Fin 64) (hr : 48 ≤ r.val)
    (h50 : r ≠ 50) (h52 : r ≠ 52) : r ∉ (matrixColumnLoop code).writes := by
  have hc := castLE_not_mem_writes (by decide : 48 ≤ 64) code r hr
  have h44 : r ≠ 44 := by intro h; subst r; contradiction
  simpa [matrixColumnLoop,matrixColumnBody,Code.writes,Op.destination,h50,h52,h44,matrixScanRegisters] using hc

def matrixRows (f : ℕ → ℕ → Bool) (N : ℕ) : ℕ → List Data
  | 0 => []
  | n+1 => matrixRows f N n ++ [Data.list (matrixColumn f n N)]
def matrixCount (f : ℕ → ℕ → Bool) (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => matrixCount f N n + matrixColumnCount f n N

def matrixOuterBody (code : Code 48) : Code 64 :=
  .seq (opsCode [.right 45 45,.copy 44 49,.clear 50])
    (.seq (matrixColumnLoop code) (.op (.pair 51 50 51)))
def matrixOuterLoop (code : Code 48) : Code 64 := .loop 45 (matrixOuterBody code)

theorem matrixOuterBody_exec {code : Code 48} {N bound : ℕ} {f : ℕ → ℕ → Bool}
    {base : Store 48} (spec : MatrixKernelSpec code N bound f base)
    (b k : ℕ) (acc : List Data) (hb : b < N) (s : Store 64)
    (hctx : MatrixContext base (s ∘ matrixScanRegisters))
    (h45 : s 45 = Data.unary (b+1)) (h49 : s 49 = Data.unary N)
    (h51 : s 51 = Data.list acc) (h52 : s 52 = Data.unary k) (h53 : s 53 = .nil) :
    ∃ out cost, Exec (matrixOuterBody code) s out cost ∧ cost ≤ N*(bound+8)+11 ∧
      out 45 = Data.unary b ∧ out 51 = Data.list (Data.list (matrixColumn f b N)::acc) ∧
      out 52 = Data.unary (k+matrixColumnCount f b N) := by
  let t := opsRun [.right (45 : Fin 64) 45,.copy 44 49,.clear 50] s
  have ht := opsCode_exec [.right (45 : Fin 64) 45,.copy 44 49,.clear 50] s
  have ht45 : t 45 = Data.unary b := by simp [t,opsRun,Op.apply,h45,Data.unary,Data.right]
  have ht44 : t 44 = Data.unary N := by simp [t,opsRun,Op.apply,h49]
  have ht50 : t 50 = Data.list [] := by simp [t,opsRun,Op.apply,Data.list]
  have htctx : MatrixContext base (t ∘ matrixScanRegisters) := by
    intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> exact (ht.frame _ (by decide)).trans (hctx _ (by decide))
  obtain ⟨mid,c,hm,hc,hm50,hm52⟩ := matrixColumnLoop_exec spec N b k [] (by omega) hb t htctx ht44 ht45 ht50
    ((ht.frame 52 (by decide)).trans h52) ((ht.frame 53 (by decide)).trans h53)
  have hm45 : mid 45 = Data.unary b := (hm.frame _ (matrixColumnLoop_fixed spec 45 (by decide))).trans ht45
  have hm51 : mid 51 = Data.list acc := (hm.frame _ (matrixColumnLoop_upper code 51 (by decide) (by decide) (by decide))).trans ((ht.frame _ (by decide)).trans h51)
  let out := (Op.pair (51 : Fin 64) 50 51).apply mid
  refine ⟨out,c+10,?_,by omega,?_,?_,?_⟩
  · have he := Exec.seq ht (Exec.seq hm (Exec.op (.pair (51 : Fin 64) 50 51) mid))
    convert he using 1
    simp
    omega
  · simpa [out,Op.apply] using hm45
  · simp [out,Op.apply,hm50,hm51,Data.list]
  · simpa [out,Op.apply] using hm52

theorem matrixOuterBody_fixed {code : Code 48} {N bound : ℕ} {f : ℕ → ℕ → Bool}
    {base : Store 48} (spec : MatrixKernelSpec code N bound f base)
    (r : Fin 48) (hr : r ∈ ({40,41,42,43} : Finset (Fin 48))) :
    matrixScanRegisters r ∉ (matrixOuterBody code).writes := by
  have hn := matrixColumnLoop_fixed spec r (by
    simp only [Finset.mem_insert,Finset.mem_singleton] at *
    tauto)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl <;>
    simpa [matrixOuterBody,Code.writes,opsCode,Op.destination,matrixScanRegisters] using hn

theorem matrixOuterBody_upper (code : Code 48) (r : Fin 64) (hr : 48 ≤ r.val)
    (h50 : r ≠ 50) (h51 : r ≠ 51) (h52 : r ≠ 52) : r ∉ (matrixOuterBody code).writes := by
  have hc := matrixColumnLoop_upper code r hr h50 h52
  have h44 : r ≠ 44 := by intro h; subst r; contradiction
  have h45 : r ≠ 45 := by intro h; subst r; contradiction
  simpa [matrixOuterBody,Code.writes,opsCode,Op.destination,h50,h51,h52,h44,h45] using hc

theorem matrixOuterLoop_exec {code : Code 48} {N bound : ℕ} {f : ℕ → ℕ → Bool}
    {base : Store 48} (spec : MatrixKernelSpec code N bound f base)
    (n k : ℕ) (acc : List Data) (hn : n ≤ N) (s : Store 64)
    (hctx : MatrixContext base (s ∘ matrixScanRegisters))
    (h45 : s 45 = Data.unary n) (h49 : s 49 = Data.unary N)
    (h51 : s 51 = Data.list acc) (h52 : s 52 = Data.unary k) (h53 : s 53 = .nil) :
    ∃ out cost, Exec (matrixOuterLoop code) s out cost ∧ cost ≤ n*(N*(bound+8)+12)+1 ∧
      out 51 = Data.list (matrixRows f N n ++ acc) ∧
      out 52 = Data.unary (k+matrixCount f N n) := by
  induction n generalizing k acc s with
  | zero => exact ⟨s,1,Exec.loop_nil h45,by simp,by simpa [matrixRows] using h51,by simpa [matrixCount] using h52⟩
  | succ n ih =>
    obtain ⟨mid,c,he,hc,hm45,hm51,hm52⟩ := matrixOuterBody_exec spec n k acc (by omega) s hctx h45 h49 h51 h52 h53
    have hmctx : MatrixContext base (mid ∘ matrixScanRegisters) := by
      intro r hr
      exact (he.frame _ (matrixOuterBody_fixed spec r hr)).trans (hctx r hr)
    have hm49 : mid 49 = Data.unary N := (he.frame _ (matrixOuterBody_upper code 49 (by decide) (by decide) (by decide) (by decide))).trans h49
    have hm53 : mid 53 = .nil := (he.frame _ (matrixOuterBody_upper code 53 (by decide) (by decide) (by decide) (by decide))).trans h53
    obtain ⟨out,c',he',hc',ho51,ho52⟩ := ih (k+matrixColumnCount f n N) (Data.list (matrixColumn f n N)::acc) (by omega) mid hmctx hm45 hm49 hm51 hm52 hm53
    refine ⟨out,1+c+c',Exec.loop_pair h45 he he',?_,?_,?_⟩
    · nlinarith
    · simpa [matrixRows,List.append_assoc] using ho51
    · simpa [matrixCount,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ho52

/-- Public dimension49, context40--43. Output complete column-major matrix51
and unary cardinality52. Neither the matrix nor the count is supplied as input. -/
def matrixScanCode (code : Code 48) : Code 64 :=
  .seq (opsCode [.copy 45 49,.clear 51,.clear 52,.clear 53]) (matrixOuterLoop code)
def matrixScanBudget (N bound : ℕ) := N*(N*(bound+8)+12)+11

theorem matrixScanCode_exec {code : Code 48} {N bound : ℕ} {f : ℕ → ℕ → Bool}
    {base : Store 48} (spec : MatrixKernelSpec code N bound f base) (s : Store 64)
    (hctx : MatrixContext base (s ∘ matrixScanRegisters)) (h49 : s 49 = Data.unary N) :
    ∃ out cost, Exec (matrixScanCode code) s out cost ∧ cost ≤ matrixScanBudget N bound ∧
      out 51 = Data.list (matrixRows f N N) ∧ out 52 = Data.unary (matrixCount f N N) := by
  let t := opsRun [.copy (45 : Fin 64) 49,.clear 51,.clear 52,.clear 53] s
  have ht := opsCode_exec [.copy (45 : Fin 64) 49,.clear 51,.clear 52,.clear 53] s
  have htctx : MatrixContext base (t ∘ matrixScanRegisters) := by
    intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> exact (ht.frame _ (by decide)).trans (hctx _ (by decide))
  obtain ⟨out,c,he,hc,ho51,ho52⟩ := matrixOuterLoop_exec spec N 0 [] (by omega) t htctx
    (by simp [t,opsRun,Op.apply,h49]) ((ht.frame _ (by decide)).trans h49) rfl rfl rfl
  refine ⟨out,c+10,?_,by unfold matrixScanBudget; omega,by simpa using ho51,by simpa using ho52⟩
  have hh := Exec.seq ht he
  convert hh using 1
  simp
  omega

end GeneralizedSorting.Machine
