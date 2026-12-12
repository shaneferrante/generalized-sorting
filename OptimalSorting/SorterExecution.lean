import OptimalSorting.SorterMachine

namespace OptimalSorting.SorterMachine
open Model GeneralizedSorting Machine QueryRAM Polynomial CallTrace
open FillMachine (readDirection)
variable {n : ℕ} {G : Graph n}

theorem predict_exec : ∃ B : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (h : Hidden G) (_hn : 2≤n) (bits : ℕ → Bool)
    (i q : ℕ) (s : Store 106) (_hs : Inputs G s) (_n : s 76=Data.unary n) (_edges : s 77=publicEdges G) (_cap : s 79=Data.unary (n+32)),
    let z := Model.run h bits (rawSort G) i
    ∃ t c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 predict
      s i q t (i+z.bits) (q+z.queries) c ∧ c≤B.eval n ∧ t 15=vertices h.order := by
  obtain ⟨A,hA⟩ := CompletePredictorMachine.code_exec (X+32)
  obtain ⟨B,hB⟩ := recovery_exec
  refine ⟨A+B+rescueBound+2,?_⟩
  intro n G h hn bits i q s hs sn se sc
  obtain ⟨v,law,hi,_,u,k,hu,hk,ur⟩ := hA (Repair.allEdges G) hn (n+32) i q (by simp) h bits (s ∘ low (r:=104) (by decide)) sn
    (se.trans (full_list G)) sc
  obtain ⟨b,hb,r⟩ := hu.rename _ (low_inj _) s rfl
  have br : CompletePredictorMachine.Returned v (b ∘ low (by decide)) := r ▸ ur
  have bs : Inputs G b := ⟨(hb.frame 104 (above _ _ _ (by decide))).trans hs.size,(hb.frame 105 (above _ _ _ (by decide))).trans hs.edges⟩
  have raw := law (fallback G) Repair.recover
  have he : Model.run h bits (rawSort G) i=(v.map (readDirection (G:=G))).resume h bits i (fallback G) Repair.recover := by
    simpa only [rawSort,idealSort,if_pos hn] using raw
  cases hv : v.value with
  | none =>
    have b2 : b 2=.nil := by simpa [hv,Data.bit] using br.flag
    obtain ⟨t,l,ht,hl,t15⟩ := rescue_exec h bits v.next (q+v.queries) b bs
    have run := BlockExec.seq hb (BlockExec.branch_nil (b:=recovery) b2 ht)
    simp only [Result.map,Result.resume,hv,Option.map_none,Option.elim_none,fallback_exact,Nat.add_zero] at he
    rw [he]; dsimp only
    exact ⟨t,_,by simpa only [Nat.add_sub_of_le hi,Nat.add_assoc] using run,by simp only [eval_add,eval_ofNat]; omega,t15⟩
  | some S =>
    have b2 : b 2=Data.bit true := by simpa [hv] using br.flag
    have reached : (v.map (readDirection (G:=G))).value=some (readDirection S) := by simp [Result.map,hv]
    have cap := RepairTape.reached_cap_pos law (by omega) reached
    obtain ⟨t,l,ht,hl,t15⟩ := hB S h bits v.cap v.next (q+v.queries) cap b bs (br.matrix S hv)
    have run := BlockExec.seq hb (BlockExec.branch_pair (a:=rescue) b2 ht)
    simp only [Result.map,Result.resume,hv,Option.map_some,Option.elim_some] at he
    rw [he]; dsimp only
    exact ⟨t,_,by simpa only [← Nat.add_assoc,Nat.add_sub_of_le hi] using run,by simp only [eval_add,eval_ofNat]; omega,t15⟩

set_option maxRecDepth 12000 in
theorem code_exec : ∃ B : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (h : Hidden G) (bits : ℕ → Bool)
    (i q : ℕ) (s : Store 106) (_hs : Inputs G s),
    let z := Model.run h bits (rawSort G) i
    ∃ t c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 code
      s i q t (i+z.bits) (q+z.queries) c ∧ c≤B.eval n ∧ t 15=vertices h.order := by
  obtain ⟨A,hA⟩ := predict_exec
  refine ⟨A+rescueBound+79,?_⟩
  intro n G h bits i q s hs
  let a := opsRun beginOps s
  have ha : Exec (opsCode beginOps) s a 11 := opsCode_exec ..
  obtain ⟨b,hb,b79,_⟩ := unaryPushCode_exec (79:Fin 106) 0 (by decide) 32 n a (by exact hs.size) rfl
  have prep : Exec setup s b 77 := Exec.seq ha hb
  have bs : Inputs G b := ⟨(prep.frame 104 (by decide)).trans hs.size,(prep.frame 105 (by decide)).trans hs.edges⟩
  have b3 : b 3=(Data.unary n).right := (hb.frame 3 (by decide)).trans (by simp [a,beginOps,opsRun,Op.apply,hs.size])
  by_cases hn : 2≤n
  · obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le' hn
    have flag : b 3=.pair .nil (Data.unary m) := by rw [b3,hm]; rfl
    obtain ⟨t,l,ht,hl,t15⟩ := hA h hn bits i q b bs ((hb.frame 76 (by decide)).trans hs.size) ((hb.frame 77 (by decide)).trans hs.edges) b79
    exact ⟨t,_,BlockExec.seq (.base (.pure prep i)) (BlockExec.branch_pair (a:=rescue) flag ht),by simp only [eval_add,eval_ofNat]; omega,t15⟩
  · have flag : b 3=.nil := by rcases (show n=0 ∨ n=1 by omega) with hz|hz <;> rw [b3,hz] <;> rfl
    simp only [rawSort,idealSort,if_neg hn,SampledCoarseMachine.compiled_fixed,fallback_exact,Nat.add_zero]
    obtain ⟨t,l,ht,hl,t15⟩ := rescue_exec h bits i q b bs
    exact ⟨t,_,BlockExec.seq (.base (.pure prep i)) (BlockExec.branch_nil (b:=predict) flag ht),by simp only [eval_add,eval_ofNat]; omega,t15⟩

end OptimalSorting.SorterMachine
