import OptimalSorting.ReachedCallTrace

namespace OptimalSorting.RepairTape
open Model FairCompiler GeneralizedSorting CallTrace
variable {n : ℕ} {G : Graph n} {α β : Type}

theorem binary_draw (t : ℕ → Fin 2) (cap i : ℕ) :
    (boundedUniformProgram 2 (cap+1)).run t i=(some (t i),i+1) := by
  have digits : rejectionBits 2=1 := Nat.clog_eq_one (by decide) (by decide)
  let z := binaryValue (fun j : Fin (rejectionBits 2) => t (i+j.val))
  have single (w : ℕ) (hw : w=1) : (binaryValue (fun j : Fin w => t (i+j.val))).val=(t i).val := by
    subst w; simp [binaryValue_formula]
  have hval : z.val=(t i).val := single _ digits
  have acc : acceptBelow 2 z=some (t i) := by
    rw [acceptBelow,dif_pos (hval.trans_lt (t i).isLt)]
    exact congrArg some (Fin.ext hval)
  dsimp only [z] at acc
  rw [← retryTape_eq_run,retryTape,acc,digits]


def probeCap {n : ℕ} {G : Graph n} : FiniteProgram G Bool := .draw 2 (by decide) (fun _ => .done true)

theorem probeCap_run (h : Hidden G) (bits : ℕ → Bool) (t i : ℕ) :
    (Model.run h bits (compile (.done false) probeCap t) i).value=decide (0<t) := by
  rw [probeCap,compile,SamplerWork.withBits_run]
  cases t with
  | zero => rfl
  | succ t => simp [binary_draw,compile,Model.run]

theorem positive_after (h : Hidden G) (bits : ℕ → Bool) (p : FiniteProgram G α) (cap i : ℕ) (pos : 0<cap) :
    (Model.run h bits (compile (.done false) (p.bind fun _ => probeCap) cap) i).value=
    (Model.run h bits (compile (.done false) (p.bind fun _ => .done true) cap) i).value := by
  induction p generalizing cap i with
  | done x => exact (probeCap_run h bits cap i).trans (by simp [pos,compile,Model.run,FiniteProgram.bind])
  | ask e f ih => exact ih (h.answer e) _ _ pos
  | draw m hm f ih =>
    simp only [FiniteProgram.bind,compile,SamplerWork.withBits_run]
    cases ha : ((boundedUniformProgram m cap).run (SamplerWork.coinTape bits) i).1 with
    | none => rfl
    | some x => apply ih x; omega

theorem reached_cap_pos {p : FiniteProgram G α} {h : Hidden G} {bits : ℕ → Bool} {cap i : ℕ} {v : Result α}
    (law : Traces p h bits cap i v) (pos : 0<cap) {x : α} (hx : v.value=some x) : 0<v.cap := by
  have hh := positive_after h bits p cap i pos
  rw [law,law] at hh
  simpa only [Result.resume,hx,Option.elim_some,probeCap_run,compile,Model.run,decide_eq_true_eq] using hh

/-- The repair library reads the same oracle and bit tape as the sorter. -/
abbrev observe (h : Hidden G) (bits : ℕ → Bool) (p : QueryProgram (Repair.graph G) α) (i : ℕ) :=
  p.run (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) i

theorem next_ge (h : Hidden G) (bits : ℕ → Bool) (p : QueryProgram (Repair.graph G) α) (i : ℕ) :
    i≤(observe h bits p i).nextBit := (p.run_resource_bounds _ _ _).1

theorem ask_run (h : Hidden G) (bits : ℕ → Bool) (e : Query (Repair.graph G)) (k : Bool → FiniteProgram G α)
    (rescue : Program G β) (cont : α → FiniteProgram G β) (cap i : ℕ) :
    let z := Model.run h bits (compile rescue ((k (e.answer (Repair.hidden h))).bind cont) cap) i
    Model.run h bits (compile rescue ((Repair.askLegal e k).bind cont) cap) i=⟨z.value,z.queries+1,z.bits⟩ := by
  unfold Repair.askLegal
  split
  next he =>
    have eq := QueryListMachine.device_answer h (⟨(e.tail,e.head),he⟩ : Edge G)
    change e.answer (Repair.hidden h)=_ at eq
    simp only [FiniteProgram.bind,compile,Model.run,eq]
  next hn =>
    let a : Edge G := ⟨(e.head,e.tail),e.allowed.resolve_left hn⟩
    have ne := (Repair.hidden h).rank.injective.ne ((Repair.graph G).ne_of_adj e.allowed)
    have eq : e.answer (Repair.hidden h)=!(h.answer a) := by
      rw [← QueryListMachine.device_answer h a]
      simp only [Query.answer,QueryListMachine.device,a]
      rcases lt_or_gt_of_ne ne with ht | ht
      · simp [ht,ht.asymm]
      · simp [ht,ht.asymm]
    simp only [FiniteProgram.bind,compile,Model.run,eq,a]

def result (z : QueryRun α) (cap i : ℕ) : Result α := ⟨some z.value,z.queries,cap+(z.nextBit-i),z.nextBit⟩

theorem trace (h : Hidden G) (bits : ℕ → Bool) (p : QueryProgram (Repair.graph G) α) (cap i : ℕ) (pos : 0<cap) :
    Traces (Repair.translate p) h bits cap i (result (observe h bits p i) cap i) := by
  induction p generalizing cap i with
  | ret x => simpa only [Repair.translate,observe,QueryProgram.run,result,Nat.sub_self,Nat.add_zero] using @traces_pure _ _ _ x h bits cap i
  | ask e k ih =>
    intro β rescue cont
    rw [Repair.translate,ask_run,ih _ cap i pos]
    simp only [observe,QueryProgram.run,result,Result.resume,Option.elim_some]; congr 1; omega
  | flip k ih =>
    intro β rescue cont
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    simp only [Repair.translate,FiniteProgram.bind,compile,SamplerWork.withBits_run,binary_draw]
    rw [ih _ _ _ (by omega)]
    have hi := next_ge h bits (k (SamplerWork.coinTape bits i)) (i+1)
    simp only [observe,QueryProgram.run,result,Result.resume,Option.elim_some]
    rw [show t+1+1+((observe h bits (k (SamplerWork.coinTape bits i)) (i+1)).nextBit-(i+1))=
        t+1+((observe h bits (k (SamplerWork.coinTape bits i)) (i+1)).nextBit-i) by omega]
    simp only [Nat.succ_eq_add_one,observe] at hi ⊢; congr 1; omega

end OptimalSorting.RepairTape
