import OptimalSorting.PairDrawMachine

namespace OptimalSorting.PairSampling
open Model Incidences Finset SampleCount GeneralizedSorting GeneralizedSorting.Machine RandomRAM
open SamplerProduct SamplerPairMachine PairDrawMachine PairParameters FiniteProgram
variable {n : ℕ} {G : Graph n} {α β δ ε : Type}

/-- A component records the finite sampler, its concrete instruction block,
and their common tape interpretation. Products execute left to right. -/
structure Component (G : Graph n) (raw value : Type) where
  program : FiniteProgram G value
  machine : Block 49
  path : (ℕ → Fin 2) → Step raw
  encode : raw → Data
  interpret : raw → value
  cost : ℕ → ℕ
  draws : ℕ
  outputSize : ℕ

structure Checked (b : Component G α δ) (args : Store 49) : Prop where
  physical : ∀ tape, Implements tape args b.machine (b.path tape) b.encode b.cost
  agrees : ∀ h bits, Realizes h bits b.program (b.path (SamplerWork.coinTape bits)) b.interpret
  advances : ∀ tape, Advances (b.path tape)
  cap : ∀ tape, CapBound (b.path tape) b.draws
  mono : Monotone b.cost
  output : ∀ x, (b.encode x).nodes ≤ b.outputSize

def pair (a : Component G α δ) (b : Component G β ε) : Component G (α × β) (δ × ε) where
  program := product a.program b.program
  machine := join a.machine b.machine
  path := fun tape => both (a.path tape) (b.path tape)
  encode := fun z => Data.pair (a.encode z.1) (b.encode z.2)
  interpret := fun z => (a.interpret z.1,b.interpret z.2)
  cost := joinCost a.cost b.cost a.draws
  draws := a.draws+b.draws
  outputSize := a.outputSize+b.outputSize+1

theorem pair_checked {a : Component G α δ} {b : Component G β ε} {args : Store 49} (ha : Checked a args)
    (hb : Checked b args) : Checked (pair a b) args where
  physical tape := join_impl (ha.physical tape) (hb.physical tape) (ha.cap tape) hb.mono
  agrees h bits := realizes_both (ha.agrees h bits) (hb.agrees h bits) (ha.advances _) (hb.advances _)
  advances tape := advances_both (ha.advances tape) (hb.advances tape)
  cap tape := cap_both (ha.cap tape) (hb.cap tape)
  mono := join_mono ha.mono hb.mono _
  output z := by have := ha.output z.1; have := hb.output z.2; simp only [pair,Data.nodes]; omega

def columns (a : Incidences.Array G) (R : Finset ℕ) (hd : 0 < a.width) (k l : ℕ) (rev screen : Bool) :
    Component G (Tape (a.columns R rev).card (Tape (size screen k l) (Fin a.width)))
      ((a.columns R rev) → Tape (size screen k l) (Fin a.width)) where
  program := columnsDraw (a.columns R rev) ((slot a.width hd).vector (size screen k l))
  machine := columnBlock rev screen
  path := fun tape => ColumnDraw.groups a.width (size screen k l) tape (a.columns R rev).card
  encode := columnPayload a R rev
  interpret := ColumnDraw.asFamily (a.columns R rev)
  cost := columnCost n a.edges.length a.width (size screen k l)
  draws := a.edges.length * size screen k l
  outputSize := SplitMachine.outputSize n a.edges.length + a.edges.length*((size screen k l)*(a.width+1)+1)+1

theorem columns_checked (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (hd : 0 < a.width) (k l N : ℕ)
    (rev screen : Bool) (args : Store 49) (hin : Args a R k l N args) : Checked (columns a R hd k l rev screen) args where
  physical tape := column_impl a R hr k l N args hin tape rev screen
  agrees h bits := by
    intro γ rescue finish cap i
    have hh := ColumnDraw.compile_columns hd (a.columns R rev) h bits rescue (size screen k l) cap i finish
    cases hv : (ColumnDraw.groups a.width (size screen k l) (SamplerWork.coinTape bits) (a.columns R rev).card cap i).value <;>
      simpa only [columns,hv] using hh
  advances tape cap i := ColumnDraw.next_ge .. 
  cap tape cap i := (ColumnDraw.cap_bound ..).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (SampledColumnsMachine.card_bound a R hr rev)) _)
  mono := by
    intro i j h
    dsimp only [columns,columnCost,SampledColumnsMachine.budget,ColumnSamplerMachine.budget,ColumnSamplerMachine.unitCost,
      VectorMachine.budget,VectorMachine.unitCost,UniformDrawMachine.budget]; gcongr
  output w := by
    have hh := SampledColumnsMachine.labels_nodes a R hr rev
    have ht := (SampledColumnsMachine.tape_nodes (a.columns R rev) w).trans
      (Nat.mul_le_mul_right ((size screen k l)*(a.width+1)+1) (SampledColumnsMachine.card_bound a R hr rev))
    simp only [columns,columnPayload,Data.nodes]; omega
def witnesses (n D N : ℕ) {G : Graph n} (hp : (padding n D).Nonempty) :
    Component G (Tape N (Fin (WitnessMachine.domain n D))) (Tape N (padding n D)) where
  program := (fromSet _ hp).vector N
  machine := witnessBlock
  path := fun tape => VectorDraw.choices (WitnessMachine.domain n D) tape N
  encode := WitnessMachine.indices
  interpret := fun w j => WitnessMachine.item n D (w j)
  cost := witnessCost n D N
  draws := N
  outputSize := N*(2*n*D+1)

theorem witness_checked (a : Incidences.Array G) (R : Finset ℕ) (k l N : ℕ) (args : Store 49)
    (hin : Args a R k l N args) (hp : (padding n a.width).Nonempty) : Checked (witnesses n a.width N hp (G := G)) args where
  physical tape := witness_impl a R k l N args hin tape
  agrees h bits := by
    intro γ rescue finish cap i
    have hh := WitnessMachine.compile_witnesses _ N cap i hp h bits rescue finish
    cases hv : (VectorDraw.choices (WitnessMachine.domain n a.width) (SamplerWork.coinTape bits) N cap i).value <;>
      simpa only [witnesses,hv] using hh
  advances tape cap i := VectorDraw.next_ge ..
  cap tape cap i := VectorDraw.cap_bound ..
  mono := by
    intro i j h
    dsimp only [witnesses,witnessCost,WitnessMachine.budget,VectorMachine.budget,VectorMachine.unitCost,
      UniformDrawMachine.budget]; gcongr
  output w := by
    apply SampledColumnsMachine.ofFn_nodes
    intro j; rw [Data.unary_nodes]; exact (w j).isLt.le.trans_eq (WitnessMachine.domain_eq ..)

def pass (a : Incidences.Array G) (R : Finset ℕ) (hd : 0<a.width) (hp : (padding n a.width).Nonempty) (k l N : ℕ)
    (rev : Bool) := pair (columns a R hd k l rev false) (witnesses n a.width N hp)
def passes (a : Incidences.Array G) (R : Finset ℕ) (hd : 0<a.width) (hp : (padding n a.width).Nonempty) (k l N : ℕ) :=
  pair (pass a R hd hp k l N false) (pass a R hd hp k l N true)
def ordinary (a : Incidences.Array G) (R : Finset ℕ) (hd : 0<a.width) (hp : (padding n a.width).Nonempty) (k l N : ℕ) :=
  pair (columns a R hd k l false true) (passes a R hd hp k l N)

theorem passes_checked (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N : ℕ) (args : Store 49) (hin : Args a R k l N args) :
    Checked (passes a R hd hp k l N) args := by
  have hw := witness_checked a R k l N args hin hp
  exact pair_checked (pair_checked (columns_checked a R hr hd k l N false false args hin) hw)
    (pair_checked (columns_checked a R hr hd k l N true false args hin) hw)

theorem ordinary_checked (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N : ℕ) (args : Store 49) (hin : Args a R k l N args) :
    Checked (ordinary a R hd hp k l N) args :=
  pair_checked (columns_checked a R hr hd k l N false true args hin) (passes_checked a R hr hd hp k l N args hin)

theorem ordinary_program (a : Incidences.Array G) (R : Finset ℕ) (hd : 0<a.width) (hp : (padding n a.width).Nonempty)
    (k l N : ℕ) : (ordinary a R hd hp k l N).program = product
      (columnsDraw (a.columns R false) ((slot a.width hd).vector l))
      (pairTapes (a.columns R false) (a.columns R true) _ hp a.width k N hd) := rfl

end OptimalSorting.PairSampling
