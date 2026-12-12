import OptimalSorting.PairSampling

namespace OptimalSorting.SeedDraw
open Model Incidences Finset SampleCount PairParameters FiniteProgram VectorDraw PairSampling
variable {n : ℕ} {G : Graph n} {α β γ : Type}

theorem map_map (p : FiniteProgram G α) (f : α → β) (g : β → γ) :
    (p.map f).map g = p.map (fun x => g (f x)) := bind_map .. 

theorem vector_map (p : FiniteProgram G α) (f : α → β) (k : ℕ) :
    (p.map f).vector k = (p.vector k).map (fun w j => f (w j)) := by
  induction k with
  | zero =>
    change FiniteProgram.done _ = FiniteProgram.done _
    congr 1; funext j; exact j.elim0
  | succ k ih =>
    simp only [vector,bind_map,ih,map_map]
    unfold FiniteProgram.map
    rw [ColumnDraw.bind_assoc]
    congr 1; funext x
    rw [ColumnDraw.bind_assoc]
    congr 1; funext w
    congr 1; funext j
    exact Fin.cases rfl (fun _ => rfl) j

def split {d k : ℕ} (w : Tape (k+1) (Fin d)) : Array.SeedTape d k := (w 0,Fin.tail w)

theorem seed_vector {d : ℕ} (hd : 0<d) (k : ℕ) : product (slot d hd (G := G)) ((slot d hd).vector k) =
    ((slot d hd).vector (k+1)).map split := by
  let p := (slot d hd (G := G)).vector k
  change (slot d hd).bind (fun x => p.map (fun y => (x,y))) =
    ((slot d hd).bind (fun x => p.map (Fin.cons (α := fun _ => Fin d) x))).bind (fun z => .done (split z))
  rw [ColumnDraw.bind_assoc]
  congr 1; funext x
  rw [bind_map]
  unfold FiniteProgram.map
  congr 1

def splitFamily {d k : ℕ} (C : Finset ℕ) (w : C → Tape (k+1) (Fin d)) := fun y => split (w y)

theorem seed_columns {d : ℕ} (hd : 0<d) (C : Finset ℕ) (k : ℕ) :
    columnsDraw C (product (slot d hd (G := G)) ((slot d hd).vector k)) =
      (columnsDraw C ((slot d hd).vector (k+1))).map (splitFamily C) := by
  rw [seed_vector]
  unfold columnsDraw family
  rw [vector_map,map_map,map_map]
  rfl

/-- A serialized seed tape has its anchor first, followed by the independent
marking offsets. This is exactly the paper program's product of a slot and vector. -/
def seedColumns (a : Incidences.Array G) (R : Finset ℕ) (hd : 0<a.width) (k l : ℕ) :=
  let b := columns a R hd k (l+1) false true
  { b with
    program := columnsDraw (a.columns R false) (product (slot a.width hd) ((slot a.width hd).vector l))
    interpret := fun z => splitFamily (a.columns R false) (b.interpret z) : Component G _ _ }

theorem columns_checked (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (hd : 0<a.width)
    (k l N : ℕ) (args : GeneralizedSorting.Machine.Store 49) (hin : PairDrawMachine.Args a R k (l+1) N args) :
    Checked (seedColumns a R hd k l) args := by
  let b := columns a R hd k (l+1) false true
  have hb := PairSampling.columns_checked a R hr hd k (l+1) N false true args hin
  refine ⟨hb.physical,?_,hb.advances,hb.cap,hb.mono,hb.output⟩
  intro h bits γ rescue finish cap i
  have hh := hb.agrees h bits rescue (fun v => finish (splitFamily _ v)) cap i
  dsimp only [seedColumns]
  rw [seed_columns,bind_map]
  cases hv : (ColumnDraw.groups a.width (l+1) (SamplerWork.coinTape bits) (a.columns R false).card cap i).value <;>
    simpa only [PairSampling.columns,PairDrawMachine.size,ite_true,hv] using hh

def seeded (a : Incidences.Array G) (R : Finset ℕ) (hd : 0<a.width) (hp : (padding n a.width).Nonempty) (k l N : ℕ) :=
  pair (seedColumns a R hd k l) (passes a R hd hp k (l+1) N)

theorem seeded_checked (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N : ℕ) (args : GeneralizedSorting.Machine.Store 49)
    (hin : PairDrawMachine.Args a R k (l+1) N args) : Checked (seeded a R hd hp k l N) args :=
  pair_checked (columns_checked a R hr hd k l N args hin) (passes_checked a R hr hd hp k (l+1) N args hin)

theorem seeded_program (a : Incidences.Array G) (R : Finset ℕ) (hd : 0<a.width) (hp : (padding n a.width).Nonempty)
    (k l N : ℕ) : (seeded a R hd hp k l N).program = product
      (columnsDraw (a.columns R false) (product (slot a.width hd) ((slot a.width hd).vector l)))
      (pairTapes (a.columns R false) (a.columns R true) _ hp a.width k N hd) := rfl

end OptimalSorting.SeedDraw
