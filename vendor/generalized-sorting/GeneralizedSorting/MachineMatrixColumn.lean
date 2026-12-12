import GeneralizedSorting.MachineStraightLine
import GeneralizedSorting.MachineRankAccess

namespace GeneralizedSorting.Machine
def matrixScanRegisters : Fin 48 → Fin 64 := Fin.castLE (by decide)
theorem matrixScanRegisters_injective : Function.Injective matrixScanRegisters := by decide

def matrixKernelFixed : Finset (Fin 48) := {40,41,42,43,44,45}
def MatrixContext (base : Store 48) (s : Store 48) : Prop :=
  ∀ r ∈ ({40,41,42,43} : Finset (Fin 48)), s r = base r

/-- The evaluator is executable code; this interface records its proof, rather
than adding a runtime primitive. The two scan coordinates are unary44/45. -/
structure MatrixKernelSpec (code : Code 48) (N bound : ℕ) (f : ℕ → ℕ → Bool)
    (base : Store 48) : Prop where
  fixed : ∀ r ∈ matrixKernelFixed, r ∉ code.writes
  eval : ∀ (a b : ℕ), a < N → b < N → ∀ s, MatrixContext base s →
    s 44 = Data.unary a → s 45 = Data.unary b →
    ∃ out cost, Exec code s out cost ∧ cost ≤ bound ∧ out 46 = Data.bit (f a b)

def matrixColumn (f : ℕ → ℕ → Bool) (b : ℕ) : ℕ → List Data
  | 0 => []
  | n+1 => matrixColumn f b n ++ [Data.bit (f n b)]
def matrixColumnCount (f : ℕ → ℕ → Bool) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => matrixColumnCount f b n + if f n b then 1 else 0

def matrixColumnBody (code : Code 48) : Code 64 :=
  .seq (.op (.right 44 44)) (.seq (code.rename matrixScanRegisters)
    (.seq (.op (.pair 50 46 50)) (.branch 46 .skip (.op (.pair 52 53 52)))))
def matrixColumnLoop (code : Code 48) : Code 64 := .loop 44 (matrixColumnBody code)

 theorem matrixKernel_frame {code : Code 48} {N bound : ℕ} {f : ℕ → ℕ → Bool}
    {base : Store 48} (spec : MatrixKernelSpec code N bound f base)
    (r : Fin 48) (hr : r ∈ matrixKernelFixed) :
    matrixScanRegisters r ∉ (code.rename matrixScanRegisters).writes := by
  rw [Code.rename_writes]
  intro h
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
  have hh := matrixScanRegisters_injective he
  subst i
  exact spec.fixed r hr hi

theorem matrixColumnBody_exec {code : Code 48} {N bound : ℕ} {f : ℕ → ℕ → Bool}
    {base : Store 48} (spec : MatrixKernelSpec code N bound f base)
    (a b k : ℕ) (acc : List Data) (ha : a < N) (hb : b < N) (s : Store 64)
    (hctx : MatrixContext base (s ∘ matrixScanRegisters))
    (h44 : s 44 = Data.unary (a+1)) (h45 : s 45 = Data.unary b)
    (h50 : s 50 = Data.list acc) (h52 : s 52 = Data.unary k) (h53 : s 53 = .nil) :
    ∃ out cost, Exec (matrixColumnBody code) s out cost ∧ cost ≤ bound+7 ∧
      out 44 = Data.unary a ∧ out 50 = Data.list (Data.bit (f a b)::acc) ∧
      out 52 = Data.unary (k+if f a b then 1 else 0) := by
  let t := (Op.right (44 : Fin 64) 44).apply s
  have ht := Exec.op (.right (44 : Fin 64) 44) s
  have ht44 : t 44 = Data.unary a := by simp [t,Op.apply,h44,Data.unary,Data.right]
  have ht45 : t 45 = Data.unary b := (ht.frame 45 (by decide)).trans h45
  have htctx : MatrixContext base (t ∘ matrixScanRegisters) := by
    intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> exact (ht.frame _ (by decide)).trans (hctx _ (by decide))
  obtain ⟨small,c,hsmall,hc,ho46⟩ := spec.eval a b ha hb (t ∘ matrixScanRegisters) htctx ht44 ht45
  obtain ⟨mid,hm,hp⟩ := hsmall.rename matrixScanRegisters matrixScanRegisters_injective t rfl
  have hm46 : mid 46 = Data.bit (f a b) := (congrFun hp 46).trans ho46
  have hm44 : mid 44 = Data.unary a := (hm.frame _ (matrixKernel_frame spec 44 (by decide))).trans ht44
  have hm50 : mid 50 = Data.list acc := (hm.frame _ (castLE_not_mem_writes (by decide) code 50 (by decide))).trans ((ht.frame _ (by decide)).trans h50)
  have hm52 : mid 52 = Data.unary k := (hm.frame _ (castLE_not_mem_writes (by decide) code 52 (by decide))).trans ((ht.frame _ (by decide)).trans h52)
  have hm53 : mid 53 = .nil := (hm.frame _ (castLE_not_mem_writes (by decide) code 53 (by decide))).trans ((ht.frame _ (by decide)).trans h53)
  let p := (Op.pair (50 : Fin 64) 46 50).apply mid
  have hpm := Exec.op (.pair (50 : Fin 64) 46 50) mid
  have hp46 : p 46 = Data.bit (f a b) := (hpm.frame _ (by decide)).trans hm46
  have hp50 : p 50 = Data.list (Data.bit (f a b)::acc) := by simp [p,Op.apply,hm46,hm50,Data.list]
  have hp44 : p 44 = Data.unary a := (hpm.frame _ (by decide)).trans hm44
  have hp52 : p 52 = Data.unary k := (hpm.frame _ (by decide)).trans hm52
  have hp53 : p 53 = .nil := (hpm.frame _ (by decide)).trans hm53
  cases bit : f a b with
  | false =>
    refine ⟨p,c+7,?_,by omega,hp44,by simpa [bit] using hp50,by simpa [bit] using hp52⟩
    have he := Exec.seq ht (Exec.seq hm (Exec.seq hpm (Exec.branch_nil
      (b := .op (.pair 52 53 52)) (hp46.trans (by rw [bit]; rfl)) (Exec.skip p))))
    convert he using 1
    omega
  | true =>
    let out := (Op.pair (52 : Fin 64) 53 52).apply p
    refine ⟨out,c+7,?_,by omega,?_,?_,?_⟩
    · have he := Exec.seq ht (Exec.seq hm (Exec.seq hpm (Exec.branch_pair
        (a := .skip) (hp46.trans (by rw [bit]; rfl)) (Exec.op (.pair 52 53 52) p))))
      convert he using 1
      omega
    · simpa [out,Op.apply] using hp44
    · simpa [out,Op.apply,bit] using hp50
    · simp [out,Op.apply,hp52,hp53,Data.unary]

theorem matrixColumnBody_fixed {code : Code 48} {N bound : ℕ} {f : ℕ → ℕ → Bool}
    {base : Store 48} (spec : MatrixKernelSpec code N bound f base)
    (r : Fin 48) (hr : r ∈ ({40,41,42,43,45} : Finset (Fin 48))) :
    matrixScanRegisters r ∉ (matrixColumnBody code).writes := by
  have hn := matrixKernel_frame spec r (by
    simp only [Finset.mem_insert,Finset.mem_singleton,matrixKernelFixed] at *
    tauto)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl <;>
    simpa [matrixColumnBody,Code.writes,Op.destination,matrixScanRegisters] using hn

theorem matrixColumnLoop_exec {code : Code 48} {N bound : ℕ} {f : ℕ → ℕ → Bool}
    {base : Store 48} (spec : MatrixKernelSpec code N bound f base)
    (n b k : ℕ) (acc : List Data) (hn : n ≤ N) (hb : b < N) (s : Store 64)
    (hctx : MatrixContext base (s ∘ matrixScanRegisters))
    (h44 : s 44 = Data.unary n) (h45 : s 45 = Data.unary b)
    (h50 : s 50 = Data.list acc) (h52 : s 52 = Data.unary k) (h53 : s 53 = .nil) :
    ∃ out cost, Exec (matrixColumnLoop code) s out cost ∧ cost ≤ n*(bound+8)+1 ∧
      out 50 = Data.list (matrixColumn f b n ++ acc) ∧
      out 52 = Data.unary (k+matrixColumnCount f b n) := by
  induction n generalizing k acc s with
  | zero => exact ⟨s,1,Exec.loop_nil h44,by simp,by simpa [matrixColumn] using h50,by simpa [matrixColumnCount] using h52⟩
  | succ n ih =>
    obtain ⟨mid,c,he,hc,hm44,hm50,hm52⟩ := matrixColumnBody_exec spec n b k acc (by omega) hb s hctx h44 h45 h50 h52 h53
    have hmctx : MatrixContext base (mid ∘ matrixScanRegisters) := by
      intro r hr
      apply (he.frame _ (matrixColumnBody_fixed spec r ?_)).trans (hctx r hr)
      simp only [Finset.mem_insert,Finset.mem_singleton] at *
      tauto
    have hm45 : mid 45 = Data.unary b := (he.frame _ (matrixColumnBody_fixed spec 45 (by decide))).trans h45
    have hm53 : mid 53 = .nil := (he.frame _ (by
      simp only [matrixColumnBody,Code.writes,Finset.mem_union,Finset.mem_singleton,Op.destination]
      have hh := castLE_not_mem_writes (by decide : 48 ≤ 64) code 53 (by decide)
      change (53 : Fin 64) ∉ (code.rename matrixScanRegisters).writes at hh
      simpa using hh)).trans h53
    obtain ⟨out,c',he',hc',ho50,ho52⟩ := ih (k+if f n b then 1 else 0) (Data.bit (f n b)::acc) (by omega) mid hmctx hm44 hm45 hm50 hm52 hm53
    refine ⟨out,1+c+c',Exec.loop_pair h44 he he',?_,?_,?_⟩
    · nlinarith
    · simpa [matrixColumn,List.append_assoc] using ho50
    · simpa [matrixColumnCount,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ho52

end GeneralizedSorting.Machine
