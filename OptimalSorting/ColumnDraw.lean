import OptimalSorting.VectorDraw
import OptimalSorting.PairSampler

namespace OptimalSorting.ColumnDraw
open Model SampleCount FiniteProgram FairCompiler VectorDraw GeneralizedSorting
variable {n : ℕ} {G : Graph n} {α β γ : Type}

def groups (d k : ℕ) (tape : ℕ → Fin 2) : (m : ℕ) → ℕ → ℕ → Outcome (Tape m (Tape k (Fin d)))
  | 0, cap, i => ⟨some (fun j => j.elim0), cap, i⟩
  | m+1, cap, i =>
    let r := choices d tape k cap i
    match r.value with
    | none => ⟨none,r.cap,r.next⟩
    | some v =>
      let z := groups d k tape m r.cap r.next
      ⟨z.value.map (Fin.cons (α := fun _ => Tape k (Fin d)) v),z.cap,z.next⟩

theorem next_ge (d k : ℕ) (tape : ℕ → Fin 2) (m cap i : ℕ) : i ≤ (groups d k tape m cap i).next := by
  induction m generalizing cap i with
  | zero => exact le_rfl
  | succ m ih =>
    simp only [groups]; split
    · exact VectorDraw.next_ge ..
    · exact (VectorDraw.next_ge ..).trans (ih _ _)

theorem cap_bound (d k : ℕ) (tape : ℕ → Fin 2) (m cap i : ℕ) : (groups d k tape m cap i).cap ≤ cap+m*k := by
  induction m generalizing cap i with
  | zero => simp [groups]
  | succ m ih =>
    let r := choices d tape k cap i
    have h := VectorDraw.cap_bound d tape k cap i
    change r.cap ≤ cap+k at h
    simp only [groups,← show r = choices d tape k cap i from rfl,Nat.succ_mul]
    split
    · exact h.trans (by omega)
    · exact (ih _ _).trans (by omega)

theorem bind_assoc (p : FiniteProgram G α) (f : α → FiniteProgram G β) (g : β → FiniteProgram G γ) :
    (p.bind f).bind g = p.bind (fun x => (f x).bind g) := by
  induction p with
  | done => rfl
  | ask e k ih => change FiniteProgram.ask e _ = FiniteProgram.ask e _; congr 1; funext b; exact ih b
  | draw d hd k ih => change FiniteProgram.draw d hd _ = FiniteProgram.draw d hd _; congr 1; funext j; exact ih j

theorem compile_groups {d : ℕ} (hd : 0<d) (h : Hidden G) (bits : ℕ → Bool) (rescue : Program G β)
    (k m cap i : ℕ) (finish : Tape m (Tape k (Fin d)) → FiniteProgram G β) :
    let v := groups d k (SamplerWork.coinTape bits) m cap i
    let after := match v.value with
      | none => rescue
      | some w => compile rescue (finish w) v.cap
    let z := Model.run h bits after v.next
    Model.run h bits (compile rescue (((((slot d hd).vector k).vector m)).bind finish) cap) i =
      ⟨z.value,z.queries,v.next-i+z.bits⟩ := by
  induction m generalizing i cap with
  | zero => simp [groups,vector,FiniteProgram.bind]
  | succ m ih =>
    let p : FiniteProgram G _ := (slot d hd).vector k
    let step := fun x => (p.vector m).bind (fun w => finish (Fin.cons (α := fun _ => Tape k (Fin d)) x w))
    have hp : ((p.vector (m+1)).bind finish) = p.bind step := by
      unfold vector; rw [bind_assoc]; congr 1; funext x; exact bind_map .. 
    have hh := compile_vector hd id h bits rescue k cap i step
    change Model.run h bits (compile rescue ((p.vector (m+1)).bind finish) cap) i = _
    rw [hp]
    change Model.run h bits (compile rescue (p.bind step) cap) i = _ at hh
    rw [hh]
    let tape := SamplerWork.coinTape bits
    let r := choices d tape k cap i
    have h1 : i ≤ r.next := VectorDraw.next_ge ..
    let v := groups d k tape m r.cap r.next
    have h2 : r.next ≤ v.next := next_ge ..
    simp only [groups,← show tape = SamplerWork.coinTape bits from rfl,← show r = choices d tape k cap i from rfl]
    cases hr : r.value with
    | none => simp
    | some x =>
      have hg := ih r.cap r.next (fun w => finish (Fin.cons (α := fun _ => Tape k (Fin d)) x w))
      simp only [id_eq,step,p,hg,← show tape = SamplerWork.coinTape bits from rfl,
        ← show v = groups d k tape m r.cap r.next from rfl]
      cases v.value <;> simp only [Option.map_none,Option.map_some] <;> congr 1 <;> omega

def asFamily (C : Finset ℕ) (v : Tape C.card α) : C → α :=
  (Equiv.arrowCongr (C.orderIsoOfFin rfl).toEquiv (Equiv.refl α)) v

theorem compile_columns {d : ℕ} (hd : 0<d) (C : Finset ℕ) (h : Hidden G) (bits : ℕ → Bool)
    (rescue : Program G β) (k cap i : ℕ) (finish : (C → Tape k (Fin d)) → FiniteProgram G β) :
    let v := groups d k (SamplerWork.coinTape bits) C.card cap i
    let z := Model.run h bits (match v.value with
      | none => rescue
      | some w => compile rescue (finish (asFamily C w)) v.cap) v.next
    Model.run h bits (compile rescue ((columnsDraw C ((slot d hd).vector k)).bind finish) cap) i =
      ⟨z.value,z.queries,v.next-i+z.bits⟩ := by
  unfold columnsDraw family
  rw [bind_map]
  have hh := compile_groups hd h bits rescue k C.card cap i (fun v => finish (asFamily C v))
  cases hv : (groups d k (SamplerWork.coinTape bits) C.card cap i).value <;> simpa only [hv,asFamily] using hh

theorem sorted_family (C : Finset ℕ) (w : Tape C.card α) (fallback : α) (f : α → β) :
    (SearchProgram.Layout.sortRows C).map (fun y => f (Independent.extend C (asFamily C w) fallback y)) =
      List.ofFn (fun j => f (w j)) := by
  have hs : SearchProgram.Layout.sortRows C = List.ofFn (fun j => ((C.orderIsoOfFin rfl j : C) : ℕ)) := by
    apply List.ext_getElem
    · simp [SearchProgram.Layout.sortRows]
    · intro i hi hj
      simp [Finset.coe_orderIsoOfFin_apply,Finset.orderEmbOfFin_apply,SearchProgram.Layout.sortRows]
  rw [hs,List.map_ofFn]
  congr 1; funext j
  change f (Independent.extend C (asFamily C w) fallback ((C.orderIsoOfFin rfl) j).val) = f (w j)
  rw [Independent.extend,dif_pos ((C.orderIsoOfFin rfl) j).property]
  change f (w ((C.orderIsoOfFin rfl).symm ((C.orderIsoOfFin rfl) j))) = f (w j)
  rw [OrderIso.symm_apply_apply]

end OptimalSorting.ColumnDraw
