import OptimalSorting.PhaseParameterProgram

namespace OptimalSorting.PhaseParametersMachine
open GeneralizedSorting.Machine ParameterProgram Phases DenseBlock Polynomial
open DenseParametersMachine (entry)
open PhaseParameterProgram (constants program)

def low {r : ℕ} (h : r≤103) : Fin r → Fin 103 := Fin.castLE h
theorem low_inj {r : ℕ} (h : r≤103) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 103 => j.val) e)
def zero : List (Op 103) := [.clear 30,.clear 31,.clear 32,.clear 33,.clear 34,.clear 35,.clear 36,.clear 37,
  .clear 38,.clear 39,.clear 40,.clear 41,.clear 42,.clear 43,.clear 44,.clear 45]
def load : List (Op 103) := [.copy 31 45,.copy 30 76,.clear 32,.clear 33,.clear 34,.clear 35,.clear 36,.clear 37,
  .clear 38,.clear 39,.clear 40,.clear 41,.clear 42,.clear 43,.clear 44,.clear 45]
def save : List (Op 103) := [.copy 80 45,.copy 81 40,.copy 98 43,.copy 99 42,.copy 100 76]
def code : Code 103 := .seq (opsCode zero) (.seq ((ParameterProgram.code constants).rename (low (by decide)))
  (.seq (opsCode load) (.seq ((ParameterProgram.code program).rename (low (by decide))) (opsCode save))))

structure Output (n : ℕ) (s : Store 103) : Prop where
  denseCut : s 80=Data.unary (denseThreshold*(L n)^6)
  denseK : s 81=Data.unary (denseCount (L n))
  finishCut : s 98=Data.unary (2^32*L n)
  finishK : s 99=Data.unary (finishCount (L n))
  vertices : s 100=Data.unary n

set_option maxRecDepth 12000 in
theorem code_exec : ∃ P : Polynomial ℕ, ∀ n, 2≤n → ∀ s : Store 103, s 76=Data.unary n →
    ∃ t c, Exec code s t c ∧ c≤P.eval n ∧ Output n t ∧ t 76=s 76 ∧ t 77=s 77 ∧ t 79=s 79 := by
  obtain ⟨A,hA⟩ := PhaseParameterProgram.cost_poly
  refine ⟨C (cost (entry 0 0) constants)+A+81,?_⟩
  intro n hn s h76
  let d := opsRun zero s
  have hd : Exec (opsCode zero) s d 33 := opsCode_exec ..
  have rep : ParameterProgram.Represents (d ∘ low (by decide)) (entry 0 0) := by
    intro j; fin_cases j <;> simp [d,zero,opsRun,Op.apply,low,Function.comp_apply,slot,entry,Data.unary]
  obtain ⟨u,c,hu,hc,uout⟩ := ParameterProgram.code_exec constants _ _ rep
  obtain ⟨a,ha,r⟩ := hu.rename _ (low_inj _) d rfl
  have a45 : a 45=Data.unary denseThreshold := (congrFun r (slot (15:Fin 16))).trans ((uout 15).trans (congrArg Data.unary PhaseParameterProgram.constant_value))
  have a76 : a 76=Data.unary n := (ha.frame 76 (GeneralizedSorting.Machine.castLE_not_mem_writes (by decide) _ _ (by decide))).trans h76
  let b := opsRun load a
  have hb : Exec (opsCode load) a b 33 := opsCode_exec ..
  have rep' : ParameterProgram.Represents (b ∘ low (by decide)) (entry n denseThreshold) := by
    intro j; fin_cases j <;> simp [b,load,opsRun,Op.apply,low,Function.comp_apply,slot,entry,a76,a45,Data.unary]
  obtain ⟨u,l,hu,hl,out⟩ := ParameterProgram.code_exec program _ _ rep'
  obtain ⟨f,hf,r'⟩ := hu.rename _ (low_inj _) b rfl
  let t := opsRun save f
  have ht : Exec (opsCode save) f t 11 := opsCode_exec ..
  have hload : ∀ v : Fin 103, 46≤v.val → v∉(opsCode load).writes := by decide
  have hzero : ∀ v : Fin 103, 46≤v.val → v∉(opsCode zero).writes := by decide
  have keep (j : Fin 103) (hj : 46≤j.val) : f j=s j :=
    (hf.frame j (GeneralizedSorting.Machine.castLE_not_mem_writes (by decide) _ j hj)).trans
    ((hb.frame j (hload j hj)).trans
    ((ha.frame j (GeneralizedSorting.Machine.castLE_not_mem_writes (by decide) _ j hj)).trans
    (hd.frame j (hzero j hj))))
  have read (j : Fin 16) := (congrFun r' (slot j)).trans (out j)
  obtain ⟨dc,dk,fc,fk⟩ := PhaseParameterProgram.outputs n
  have bound := hA n hn
  refine ⟨t,_,Exec.seq hd (Exec.seq ha (Exec.seq hb (Exec.seq hf ht))),by simp only [eval_add,eval_C,eval_ofNat]; omega,?_,
    keep 76 (by decide),keep 77 (by decide),keep 79 (by decide)⟩
  exact ⟨(read 15).trans (congrArg Data.unary dc),(read 10).trans (congrArg Data.unary dk),
    (read 13).trans (congrArg Data.unary fc),(read 12).trans (congrArg Data.unary fk),(keep 76 (by decide)).trans h76⟩

end OptimalSorting.PhaseParametersMachine
