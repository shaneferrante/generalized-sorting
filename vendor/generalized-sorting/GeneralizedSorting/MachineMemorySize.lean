import GeneralizedSorting.MachineMemoryAccess

namespace GeneralizedSorting.Machine

/-- A prefix encoding over a fixed binary alphabet; no unbounded-word symbol. -/
def Data.binary : Data → List Bool
  | .nil => [false]
  | .pair a b => true :: (a.binary ++ b.binary)

theorem Data.binary_length (a : Data) : a.binary.length = 2 * a.nodes + 1 := by
  induction a with
  | nil => rfl
  | pair a b iha ihb => simp only [binary, List.length_cons, List.length_append, iha, ihb, nodes]; omega

def Data.parseBinary : ℕ → List Bool → Option (Data × List Bool)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: rest => some (.nil, rest)
  | fuel + 1, true :: rest => do
      let (a, afterA) ← parseBinary fuel rest
      let (b, afterB) ← parseBinary fuel afterA
      pure (.pair a b, afterB)

theorem Data.parseBinary_binary (a : Data) (rest : List Bool) (fuel : ℕ)
    (hf : a.nodes + 1 ≤ fuel) : parseBinary fuel (a.binary ++ rest) = some (a, rest) := by
  induction a generalizing rest fuel with
  | nil => cases fuel <;> simp_all [nodes, binary, parseBinary]
  | pair a b iha ihb =>
    cases fuel with
    | zero => simp [nodes] at hf
    | succ fuel =>
      have ha : a.nodes + 1 ≤ fuel := by simp only [nodes] at hf; omega
      have hb : b.nodes + 1 ≤ fuel := by simp only [nodes] at hf; omega
      simp [binary, parseBinary, List.append_assoc, iha (b.binary ++ rest) fuel ha, ihb rest fuel hb]

theorem Data.binary_injective : Function.Injective Data.binary := by
  intro a b h
  have ha := parseBinary_binary a [] (a.nodes + b.nodes + 1) (by omega)
  have hb := parseBinary_binary b [] (a.nodes + b.nodes + 1) (by omega)
  rw [h] at ha
  rw [hb] at ha
  exact congrArg Prod.fst (Option.some.inj ha).symm

theorem list_nodes_bound {α : Type*} (xs : List α) (f : α → Data) (B : ℕ)
    (h : ∀ x ∈ xs, (f x).nodes ≤ B) : (Data.list (xs.map f)).nodes ≤ xs.length * (B + 1) := by
  induction xs with
  | nil => simp [Data.list, Data.nodes]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    change (Data.pair (f x) (Data.list (xs.map f))).nodes ≤ (xs.length + 1) * (B + 1)
    simp only [Data.nodes]
    nlinarith

theorem heapData_nodes_bound (H : Heap) (h : H.Bounded) :
    (Data.list (H.map cellData)).nodes ≤ 2 * H.length ^ 2 + 2 * H.length := by
  have hb : ∀ p ∈ H, (cellData p).nodes ≤ 2 * H.length + 1 := by
    intro p hp
    obtain ⟨hl, hr⟩ := h p hp
    simp only [cellData, Data.nodes, Data.unary_nodes]
    omega
  have hh := list_nodes_bound H cellData (2 * H.length + 1) hb
  nlinarith

theorem heapData_binary_bound (H : Heap) (h : H.Bounded) :
    (Data.list (H.map cellData)).binary.length ≤ 4 * H.length ^ 2 + 4 * H.length + 1 := by
  rw [Data.binary_length]
  have hh := heapData_nodes_bound H h
  omega

theorem registerData_nodes_bound {R : ℕ} (rf : RegisterFile R) (B : ℕ)
    (h : ∀ x ∈ rf.values, x ≤ B) :
    (Data.list (rf.values.map Data.unary)).nodes ≤ R * (B + 1) := by
  have hh := list_nodes_bound rf.values Data.unary B (by simpa only [Data.unary_nodes] using h)
  simpa only [rf.length] using hh

theorem registerData_binary_bound {R : ℕ} (rf : RegisterFile R) (B : ℕ)
    (h : ∀ x ∈ rf.values, x ≤ B) :
    (Data.list (rf.values.map Data.unary)).binary.length ≤ 2 * R * (B + 1) + 1 := by
  rw [Data.binary_length]
  have hh := registerData_nodes_bound rf B h
  nlinarith

theorem RegisterFile.mem_bound {R : ℕ} (rf : RegisterFile R) (B : ℕ)
    (h : ∀ i, rf.read i ≤ B) : ∀ x ∈ rf.values, x ≤ B := by
  intro x hx
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hx
  have hR : i < R := by simpa only [rf.length] using hi
  have hh := h ⟨i, hR⟩
  simpa [RegisterFile.read, List.getElem?_eq_getElem hi, he] using hh

def FiniteHeapState.memoryData {R : ℕ} (s : FiniteHeapState R) : Data :=
  .pair (Data.list (s.heap.map cellData)) (Data.list (s.registers.values.map Data.unary))

theorem FiniteHeapState.memoryData_binary_bound {R : ℕ} (s : FiniteHeapState R) (B : ℕ)
    (hH : s.heap.Bounded) (hsize : s.heap.length ≤ B) (hr : ∀ i, s.registers.read i ≤ B) :
    s.memoryData.binary.length ≤ 4 * B ^ 2 + 4 * B + 2 * R * (B + 1) + 3 := by
  have hh := heapData_nodes_bound s.heap hH
  have hregs := registerData_nodes_bound s.registers B (s.registers.mem_bound B hr)
  have hsquare : s.heap.length ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hsize 2
  rw [Data.binary_length]
  simp only [memoryData, Data.nodes]
  nlinarith

theorem finiteRun_memory_bound {R : ℕ} (fuel : ℕ) (h : FiniteConfig R) (s : Config R)
    (hr : ConfigRep h.decode s) (hH : h.state.heap.Bounded) :
    let B := h.state.heap.length + fuel
    (finiteRun fuel h).state.memoryData.binary.length ≤ 4 * B ^ 2 + 4 * B + 2 * R * (B + 1) + 3 := by
  have hg := heapRun_growth fuel h.decode
  have hb := heapRun_bounded fuel h.decode s hr hH
  have hregs := fun i => heapRun_register_bound fuel h.decode s hr i
  rw [← finiteRun_decode] at hg hb hregs
  exact (finiteRun fuel h).state.memoryData_binary_bound _ hb hg hregs

end GeneralizedSorting.Machine
