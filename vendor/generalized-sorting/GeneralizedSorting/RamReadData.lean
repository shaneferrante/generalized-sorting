import GeneralizedSorting.RamWords
import GeneralizedSorting.MachineHeapDecode

namespace GeneralizedSorting.RAM

/-- Bounded semantic observation, not a machine instruction or charged output
serializer. The machine returns a represented heap pointer. -/
def State.readData {R : ℕ} (s : State R) : ℕ → ℕ → Machine.Data
  | 0, _ => .nil
  | fuel + 1, address => if address = 0 then .nil else
      .pair (s.readData fuel (s.memory .left address)) (s.readData fuel (s.memory .right address))

theorem encodeHeap_readData {R : ℕ} (h : Machine.HeapState R) (fuel address : ℕ) :
    (encodeHeap h).readData fuel address = h.heap.readData fuel address := by
  induction fuel generalizing address with
  | zero => rfl
  | succ fuel ih =>
    simp only [State.readData, Machine.Heap.readData, ih]
    rfl

def WordState.readData {R w : ℕ} (s : WordState R w) : ℕ → Word w → Machine.Data
  | 0, _ => .nil
  | fuel + 1, address => if address.val = 0 then .nil else
      .pair (s.readData fuel (s.memory .left address)) (s.readData fuel (s.memory .right address))

theorem WordRep.readData {R w : ℕ} (s : State R) (t : WordState R w) (hr : WordRep s t)
    (fuel : ℕ) (address : Word w) : t.readData fuel address = s.readData fuel address.val := by
  induction fuel generalizing address with
  | zero => rfl
  | succ fuel ih => simp [WordState.readData, State.readData, ih, hr.2]

theorem storeRep_readData {R : ℕ} (h : Machine.HeapState R) (s : Machine.Store R)
    (hr : Machine.StoreRep h s) (r : Fin R) (fuel : ℕ) (hf : (s r).nodes ≤ fuel) :
    (encodeHeap h).readData fuel ((encodeHeap h).regs r.castSucc) = s r := by
  rw [encodeHeap_readData]
  simpa only [encodeHeap, Fin.lastCases_castSucc] using (hr r).readData fuel hf

end GeneralizedSorting.RAM
