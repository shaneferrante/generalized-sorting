import GeneralizedSorting.QueryTestEdge
import GeneralizedSorting.MachineLookup

namespace GeneralizedSorting.Machine

def queryData {N : ℕ} {G : Input N} (q : Query G) : Data :=
  .pair (Data.unary q.tail.val) (Data.unary q.head.val)

def queryTableData {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G) : Data :=
  Data.list (List.ofFn (fun i => queryData (edgeAt i)))

def testLookupRegisters (i : Fin 3) : Fin 32 := i.castAdd 29

theorem testLookupRegisters_injective : Function.Injective testLookupRegisters := by
  intro i j hij
  apply Fin.ext
  exact congrArg (fun k : Fin 32 => k.val) hij

/-- Stored public edge table25 and unary index26; endpoints13/14. The table
and index registers are preserved, using independent lookup cursors0/1/2. -/
def testEndpointCode : Code 32 := .seq (.op (.copy 0 26)) (.seq (.op (.copy 1 25))
  (.seq (lookupCode.rename testLookupRegisters) (.seq (.op (.left 13 2)) (.op (.right 14 2)))))

theorem testEndpointCode_exec {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G) (i : Fin m)
    (s : Store 32) (h25 : s 25 = queryTableData edgeAt) (h26 : s 26 = Data.unary i.val) :
    ∃ out, Exec testEndpointCode s out (4 * i.val + 11) ∧
      out 13 = Data.unary (edgeAt i).tail.val ∧ out 14 = Data.unary (edgeAt i).head.val := by
  let a := (Op.copy (0 : Fin 32) 26).apply s
  let b := (Op.copy (1 : Fin 32) 25).apply a
  obtain ⟨small, he, ho, _, _⟩ := lookupCode_exec i.val (List.ofFn (fun j => queryData (edgeAt j)))
    (b ∘ testLookupRegisters) (by simpa [b, a, Op.apply, testLookupRegisters] using h26)
    (by simpa [b, a, Op.apply, testLookupRegisters, queryTableData] using h25)
  obtain ⟨mid, hm, hp⟩ := he.rename testLookupRegisters testLookupRegisters_injective b rfl
  have hm2 : mid 2 = queryData (edgeAt i) := by
    have hh := (congrFun hp 2).trans ho
    simpa using hh
  let c := (Op.left (13 : Fin 32) 2).apply mid
  let out := (Op.right (14 : Fin 32) 2).apply c
  refine ⟨out, ?_, ?_, ?_⟩
  · have hh := Exec.seq (Exec.op (.copy 0 26) s) (Exec.seq (Exec.op (.copy 1 25) a)
      (Exec.seq hm (Exec.seq (Exec.op (.left 13 2) mid) (Exec.op (.right 14 2) c))))
    convert hh using 1
    omega
  · simp [out, c, Op.apply, hm2, queryData, Data.left]
  · simp [out, c, Op.apply, hm2, queryData, Data.right]

theorem queryListData_nodes {N : ℕ} {G : Input N} (xs : List (Query G)) :
    (Data.list (xs.map queryData)).nodes ≤ xs.length * (2 * N + 2) := by
  induction xs with
  | nil => simp [Data.list, Data.nodes]
  | cons q rest ih =>
    have hu := q.tail.isLt
    have hv := q.head.isLt
    simp only [List.map_cons, Data.list, List.foldr_cons, Data.nodes, queryData,
      Data.unary_nodes, List.length_cons] at *
    nlinarith

theorem queryTableData_nodes {N m : ℕ} {G : Input N} (edgeAt : Fin m → Query G) :
    (queryTableData edgeAt).nodes ≤ m * (2 * N + 2) := by
  simpa [queryTableData, List.map_ofFn] using queryListData_nodes (List.ofFn edgeAt)

end GeneralizedSorting.Machine
