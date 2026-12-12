import GeneralizedSorting.MachineKnowledgeUpdate
import GeneralizedSorting.FrozenTest

namespace GeneralizedSorting.Machine

def knowledgeRegisters (i : Fin 18) : Fin 24 := i.castAdd 6

theorem knowledgeRegisters_injective : Function.Injective knowledgeRegisters := by
  intro i j hij
  apply Fin.ext
  exact congrArg (fun k : Fin 24 => k.val) hij

def knowledgeInsert24 : Code 24 := knowledgeInsertCode.rename knowledgeRegisters

theorem knowledgeInsert24_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (u v : Fin N)
    (s : Store 24) (h8 : s 8 = columnsData (directedColumns Q))
    (h13 : s 13 = Data.unary u.val) (h14 : s 14 = Data.unary v.val) :
    ∃ out, Exec knowledgeInsert24 s out (14 * u.val + 18 * v.val + 47) ∧
      out 8 = columnsData (directedColumns (insert (u, v) Q)) := by
  obtain ⟨small, he, ho⟩ := knowledgeInsertCode_exec Q u v (s ∘ knowledgeRegisters) h8 h13 h14
  obtain ⟨out, hx, hp⟩ := he.rename knowledgeRegisters knowledgeRegisters_injective s rfl
  exact ⟨out, hx, (congrFun hp 8).trans ho⟩

/-- Exchange stored endpoints using register19; the original endpoints are
restored after inserting a false-answer orientation. -/
def knowledgeSwap : Code 24 := .seq (.op (.copy 19 13))
  (.seq (.op (.copy 13 14)) (.op (.copy 14 19)))

theorem knowledgeSwap_exec (s : Store 24) :
    ∃ out, Exec knowledgeSwap s out 5 ∧ out 13 = s 14 ∧ out 14 = s 13 := by
  let a := (Op.copy (19 : Fin 24) 13).apply s
  let b := (Op.copy (13 : Fin 24) 14).apply a
  let out := (Op.copy (14 : Fin 24) 19).apply b
  exact ⟨out, Exec.seq (Exec.op (.copy 19 13) s)
    (Exec.seq (Exec.op (.copy 13 14) a) (Exec.op (.copy 14 19) b)), by simp [out, b, a, Op.apply],
    by simp [out, b, a, Op.apply]⟩

def knowledgeReverseInsert : Code 24 :=
  .seq knowledgeSwap (.seq knowledgeInsert24 knowledgeSwap)

theorem knowledgeReverseInsert_exec {N : ℕ} (Q : Finset (Fin N × Fin N)) (u v : Fin N)
    (s : Store 24) (h8 : s 8 = columnsData (directedColumns Q))
    (h13 : s 13 = Data.unary u.val) (h14 : s 14 = Data.unary v.val) :
    ∃ out, Exec knowledgeReverseInsert s out (14 * v.val + 18 * u.val + 59) ∧
      out 8 = columnsData (directedColumns (insert (v, u) Q)) ∧
      out 13 = s 13 ∧ out 14 = s 14 := by
  obtain ⟨a, ha, ha13, ha14⟩ := knowledgeSwap_exec s
  obtain ⟨b, hb, hb8⟩ := knowledgeInsert24_exec Q v u a
    ((ha.frame 8 (by decide)).trans h8) (ha13.trans h14) (ha14.trans h13)
  obtain ⟨out, ho, ho13, ho14⟩ := knowledgeSwap_exec b
  refine ⟨out, ?_, (ho.frame 8 (by decide)).trans hb8, ?_, ?_⟩
  · have hh := Exec.seq ha (Exec.seq hb ho)
    convert hh using 1
    omega
  · exact ho13.trans ((hb.frame 14 (by decide)).trans ha14)
  · exact ho14.trans ((hb.frame 13 (by decide)).trans ha13)

def signedKnowledgeCode : Code 24 := .branch 18 knowledgeReverseInsert knowledgeInsert24

def signedKnowledgeCost (u v : ℕ) (b : Bool) : ℕ :=
  if b then 14 * u + 18 * v + 48 else 14 * v + 18 * u + 60

theorem signedKnowledgeCode_exec {N : ℕ} {G : Input N} (q : Query G) (b : Bool)
    (Q : Finset (Fin N × Fin N)) (s : Store 24)
    (h8 : s 8 = columnsData (directedColumns Q))
    (h13 : s 13 = Data.unary q.tail.val) (h14 : s 14 = Data.unary q.head.val)
    (h18 : s 18 = Data.bit b) :
    ∃ out, Exec signedKnowledgeCode s out (signedKnowledgeCost q.tail.val q.head.val b) ∧
      out 8 = columnsData (directedColumns (insert (answerArc q b) Q)) ∧
      out 13 = s 13 ∧ out 14 = s 14 := by
  cases b with
  | false =>
    obtain ⟨out, he, ho, hu, hv⟩ := knowledgeReverseInsert_exec Q q.tail q.head s h8 h13 h14
    refine ⟨out, ?_, ho, hu, hv⟩
    have hh := Exec.branch_nil (b := knowledgeInsert24) h18 he
    convert hh using 1
    simp [signedKnowledgeCost]; omega
  | true =>
    obtain ⟨out, he, ho⟩ := knowledgeInsert24_exec Q q.tail q.head s h8 h13 h14
    refine ⟨out, ?_, ho, he.frame 13 (by decide), he.frame 14 (by decide)⟩
    have hh := Exec.branch_pair (a := knowledgeReverseInsert) h18 he
    convert hh using 1
    simp [signedKnowledgeCost]; omega

theorem signedKnowledgeCost_bound {N : ℕ} (u v : Fin N) (b : Bool) :
    signedKnowledgeCost u.val v.val b ≤ 32 * N + 60 := by
  cases b <;> simp only [signedKnowledgeCost, Bool.false_eq_true, if_false, if_true] <;> omega

end GeneralizedSorting.Machine
