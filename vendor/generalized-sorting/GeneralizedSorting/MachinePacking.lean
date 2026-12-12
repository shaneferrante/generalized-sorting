import GeneralizedSorting.MachineSimulation
import GeneralizedSorting.MachineLookup

namespace GeneralizedSorting.Machine

theorem Represents.prefix {H K : Heap} {r : ℕ} {a : Data} (hr : Represents H r a)
    (hp : H.IsPrefix K) : Represents K r a := by
  obtain ⟨extra, rfl⟩ := hp
  exact hr.append extra

/-- Tree-to-heap encoding. It allocates exactly one cell per pair in the
explicit input value. This is an encoding algorithm, not a free lookup oracle. -/
def pack (H : Heap) : Data → Heap × ℕ
  | .nil => (H, 0)
  | .pair a b =>
      let left := pack H a
      let right := pack left.1 b
      (right.1 ++ [(left.2, right.2)], right.1.length + 1)

theorem pack_spec (H : Heap) (a : Data) :
    H.IsPrefix (pack H a).1 ∧ (pack H a).1.length = H.length + a.nodes ∧
      Represents (pack H a).1 (pack H a).2 a := by
  induction a generalizing H with
  | nil => exact ⟨List.prefix_refl _, by simp [pack, Data.nodes], Represents.nil⟩
  | pair a b iha ihb =>
    obtain ⟨hpa, hla, hra⟩ := iha H
    obtain ⟨hpb, hlb, hrb⟩ := ihb (pack H a).1
    have hp : (pack (pack H a).1 b).1.IsPrefix ((pack (pack H a).1 b).1 ++ [((pack H a).2, (pack (pack H a).1 b).2)]) :=
      List.prefix_append _ _
    refine ⟨hpa.trans (hpb.trans hp), ?_, ?_⟩
    · simp only [pack, List.length_append, List.length_singleton, Data.nodes]
      omega
    · simp only [pack]
      apply Represents.pair (l := (pack H a).2) (r := (pack (pack H a).1 b).2)
      · simp
      · exact (hra.prefix hpb).append _
      · exact hrb.append _

def lookupHeapInitial (k : ℕ) (xs : List Data) : HeapState 3 :=
  let index := pack [] (Data.unary k)
  let list := pack index.1 (Data.list xs)
  ⟨list.1, ![index.2, list.2, 0]⟩

theorem lookupHeapInitial_rep (k : ℕ) (xs : List Data) :
    StoreRep (lookupHeapInitial k xs) (lookupInitial k xs) := by
  obtain ⟨_, _, hi⟩ := pack_spec [] (Data.unary k)
  obtain ⟨hp, _, hl⟩ := pack_spec (pack [] (Data.unary k)).1 (Data.list xs)
  intro r
  fin_cases r
  · exact hi.prefix hp
  · exact hl
  · exact Represents.nil

theorem lookupHeapInitial_size (k : ℕ) (xs : List Data) :
    (lookupHeapInitial k xs).heap.length = k + (Data.list xs).nodes := by
  have hi := (pack_spec [] (Data.unary k)).2.1
  have hl := (pack_spec (pack [] (Data.unary k)).1 (Data.list xs)).2.1
  simpa [lookupHeapInitial, hi, Data.unary_nodes] using hl

theorem lookupHeap_run (k : ℕ) (xs : List Data) :
    let out := heapRun (4 * k + 3) ⟨[lookupCode], lookupHeapInitial k xs⟩
    out.pending = [] ∧ Represents out.state.heap (out.state.regs 2) (xs[k]?.getD .nil) ∧
      out.state.heap.length ≤ 5 * k + (Data.list xs).nodes + 3 := by
  obtain ⟨t, he, ht, _, _⟩ := lookupCode_exec k xs (lookupInitial k xs) rfl rfl
  obtain ⟨hp, hr, hg⟩ := he.heapRun (lookupHeapInitial k xs) (lookupHeapInitial_rep k xs)
  refine ⟨hp, ?_, ?_⟩
  · simpa only [ht] using hr 2
  · rw [lookupHeapInitial_size] at hg
    omega

end GeneralizedSorting.Machine
