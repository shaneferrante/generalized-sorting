import GeneralizedSorting.MachineHeap

namespace GeneralizedSorting.Machine

/-- A bounded observer for validation. No machine-time charge is claimed here. -/
def Heap.readData (H : Heap) : ℕ → ℕ → Data
  | 0, _ => .nil
  | fuel + 1, a => if a = 0 then .nil else
      .pair (H.readData fuel (H.fetch a).1) (H.readData fuel (H.fetch a).2)

theorem Represents.readData {H : Heap} {a : ℕ} {d : Data} (h : Represents H a d)
    (fuel : ℕ) (hf : d.nodes ≤ fuel) : H.readData fuel a = d := by
  induction h generalizing fuel with
  | nil => cases fuel <;> simp [Heap.readData]
  | @pair i l r a b hi hl hr ihl ihr =>
    cases fuel with
    | zero => simp [Data.nodes] at hf
    | succ fuel =>
      have ha : a.nodes ≤ fuel := by simp only [Data.nodes] at hf; omega
      have hb : b.nodes ≤ fuel := by simp only [Data.nodes] at hf; omega
      simp [Heap.readData, Heap.fetch, hi, ihl fuel ha, ihr fuel hb]

end GeneralizedSorting.Machine
