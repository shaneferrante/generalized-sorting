import OptimalSorting.CallTrace

namespace OptimalSorting.ScreenedPairMachine
open Model Incidences Finset SampleCount PairParameters GeneralizedSorting GeneralizedSorting.Machine
open PhysicalCellMachine PairDrawMachine PairSampling SamplerPairMachine FirstWitnessMachine CallTrace
variable {n : ℕ} {G : Graph n}

def routed (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width) (quota threshold K : ℕ)
    {k l N : ℕ} (scr : Draws a A k l N → Model.Run (Finset ℕ)) (sub : ∀ w, (scr w).value⊆A) (h : Hidden G) (w : Draws a A k l N) :
    Model.Run (Option (Finset ℕ)) := ⟨(afterScreen a A ha hd quota threshold K scr sub h w).value,total a A ha hd quota threshold K scr sub h w,0⟩

def trace (seed : Bool) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width) (hp : (padding n a.width).Nonempty)
    (k l N t threshold K cap i : ℕ) (h : Hidden G) (tape : ℕ → Fin 2) :=
  sampled (path a A hd hp k l N seed tape cap i) (routed a A ha hd (2*t) threshold K
    (screen a A ha hd t k l N h seed) (screen_sub a A ha hd t k l N h seed) h)

private theorem sampled_congr {α β : Type} (v : VectorDraw.Outcome α) (f g : α → Model.Run β)
    (hv : ∀ w, (f w).value=(g w).value ∧ (f w).queries=(g w).queries) : sampled v f = sampled v g := by
  cases v with
  | mk value cap i =>
    cases value with
    | none => rfl
    | some w => simp only [sampled,Option.map_some,Option.getD_some,(hv w).1,(hv w).2]

theorem call_traces (seed : Bool) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N t threshold K cap i : ℕ) (hthreshold : seed=false → threshold=t)
    (h : Hidden G) (bits : ℕ → Bool) (args : Store 49) (hin : Args a A k (length seed l) N args) :
    Traces (call a A ha hd hp k l N t threshold K seed) h bits cap i
      (trace seed a A ha hd hp k l N t threshold K cap i h (SamplerWork.coinTape bits)) := by
  cases seed with
  | false =>
    obtain rfl := hthreshold rfl
    let b := ordinary a A hd hp k l N
    let sc := fun z => a.ordinaryScreen A ha (2*threshold) threshold (Independent.extend (a.columns A false) z (Array.blankTape _ l hd))
    let post := a.screenedPair (C := a.columns A false) (B := a.columns A true) (N := N) sc A (padding n a.width) ha
      (2*threshold) threshold K (Array.blankTape _ k hd)
    have hh := @after_component _ _ _ _ _ b args (ordinary_checked a A ha hd hp k l N args hin) post h bits cap i
    intro γ rescue cont
    change Model.run h bits (FairCompiler.compile rescue ((b.program.bind (fun x => FiniteProgram.ofFixed (fun _ => false) (post x) 0)).bind cont) cap) i = _
    rw [hh rescue cont]
    apply congrArg (fun v => CallTrace.Result.resume v h bits i rescue cont)
    apply sampled_congr
    intro w
    let scr := screen a A ha hd threshold k l N h false
    have he := PairedPassMachine.source_run a A (scr w).value ha (screen_sub a A ha hd threshold k l N h false w) hd hp
      (2*threshold) threshold K w h (fun _ => false) (0+(scr w).bits)
    simp only [post,Array.screenedPair,Model.run_bind]
    have hval := congrArg Model.Run.value he
    have hq := congrArg (fun z => (scr w).queries+z.queries) he
    exact ⟨hval,hq⟩
  | true =>
    let b := SeedDraw.seeded a A hd hp k l N
    let sc := fun z => a.seedScreen A ha (2*t) (Independent.extend (a.columns A false) z (⟨0,hd⟩,Array.blankTape _ l hd))
    let post := a.screenedPair (C := a.columns A false) (B := a.columns A true) (N := N) sc A (padding n a.width) ha
      (2*t) threshold K (Array.blankTape _ k hd)
    have hh := @after_component _ _ _ _ _ b args (SeedDraw.seeded_checked a A ha hd hp k l N args hin) post h bits cap i
    intro γ rescue cont
    change Model.run h bits (FairCompiler.compile rescue ((b.program.bind (fun x => FiniteProgram.ofFixed (fun _ => false) (post x) 0)).bind cont) cap) i = _
    rw [hh rescue cont]
    apply congrArg (fun v => CallTrace.Result.resume v h bits i rescue cont)
    apply sampled_congr
    intro w
    let scr := screen a A ha hd t k l N h true
    have he := PairedPassMachine.source_run a A (scr w).value ha (screen_sub a A ha hd t k l N h true w) hd hp
      (2*t) threshold K w h (fun _ => false) (0+(scr w).bits)
    simp only [post,Array.screenedPair,Model.run_bind]
    have hval := congrArg Model.Run.value he
    have hq := congrArg (fun z => (scr w).queries+z.queries) he
    exact ⟨hval,hq⟩

end OptimalSorting.ScreenedPairMachine
