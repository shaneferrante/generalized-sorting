import GeneralizedSorting.Model
import GeneralizedSorting.MachineLookup
import Mathlib.Logic.Equiv.Fin.Basic

/-! A finite explicit public graph encoding. Encoding an already supplied
abstract graph is a specification bridge; actual machine input is the bit list.
The table lookup theorem below takes its unary row-major address as input;
computing that address is a separate charged implementation obligation. -/

namespace GeneralizedSorting

def graphIndex {N : ℕ} (u v : Fin N) : Fin (N * N) := finProdFinEquiv (u, v)
def graphBitAt {N : ℕ} (bits : List Bool) (u v : Fin N) : Bool :=
  bits[(graphIndex u v).val]?.getD false

structure GraphEncoding (N : ℕ) where
  bits : List Bool
  length : bits.length = N * N
  symmetric : ∀ u v : Fin N, graphBitAt bits u v = graphBitAt bits v u
  diagonal : ∀ u : Fin N, graphBitAt bits u u = false

def GraphEncoding.graph {N : ℕ} (enc : GraphEncoding N) : Input N where
  Adj u v := graphBitAt enc.bits u v = true
  symm := by intro u v h; simpa only [enc.symmetric v u] using h
  loopless := by intro u h; simp only [enc.diagonal u, Bool.false_eq_true] at h

instance {N : ℕ} (enc : GraphEncoding N) : DecidableRel enc.graph.Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ = true))

def graphBits {N : ℕ} (G : Input N) [DecidableRel G.Adj] : List Bool :=
  List.ofFn (fun i : Fin (N * N) => decide (G.Adj (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2))

theorem graphBits_at {N : ℕ} (G : Input N) [DecidableRel G.Adj] (u v : Fin N) :
    graphBitAt (graphBits G) u v = decide (G.Adj u v) := by
  unfold graphBitAt graphBits
  rw [List.getElem?_ofFn, dif_pos (graphIndex u v).isLt]
  change decide (G.Adj (finProdFinEquiv.symm (graphIndex u v)).1
    (finProdFinEquiv.symm (graphIndex u v)).2) = _
  simp only [graphIndex, Equiv.symm_apply_apply]

def GraphEncoding.ofGraph {N : ℕ} (G : Input N) [DecidableRel G.Adj] : GraphEncoding N where
  bits := graphBits G
  length := by simp [graphBits]
  symmetric := by intro u v; simp only [graphBits_at]; simp [G.adj_comm]
  diagonal := by intro u; simp [graphBits_at]

theorem GraphEncoding.ofGraph_graph {N : ℕ} (G : Input N) [DecidableRel G.Adj] :
    (GraphEncoding.ofGraph G).graph = G := by
  ext u v
  simp [GraphEncoding.graph, GraphEncoding.ofGraph, graphBits_at]

theorem graphIndex_value {N : ℕ} (u v : Fin N) : (graphIndex u v).val = u.val * N + v.val := by
  simp [graphIndex, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

namespace Machine

def Data.bit : Bool → Data
  | false => .nil
  | true => .pair .nil .nil

def Data.readBit : Data → Bool
  | .nil => false
  | .pair _ _ => true

theorem Data.readBit_bit (b : Bool) : (Data.bit b).readBit = b := by cases b <;> rfl

def graphData {N : ℕ} (enc : GraphEncoding N) : Data := Data.list (enc.bits.map Data.bit)

theorem bit_list_nodes (bits : List Bool) :
    (Data.list (bits.map Data.bit)).nodes ≤ 2 * bits.length := by
  induction bits with
  | nil => simp [Data.list, Data.nodes]
  | cons b bits ih =>
    cases b <;> simp [Data.list, Data.bit, Data.nodes] at * <;> omega

theorem graphData_nodes {N : ℕ} (enc : GraphEncoding N) : (graphData enc).nodes ≤ 2 * N ^ 2 := by
  simpa [graphData, enc.length, Nat.pow_two, Nat.mul_assoc] using bit_list_nodes enc.bits

theorem graph_lookup_run {N : ℕ} (enc : GraphEncoding N) (u v : Fin N) :
    (run (4 * (graphIndex u v).val + 3)
      ⟨[lookupCode], lookupInitial (graphIndex u v).val (enc.bits.map Data.bit)⟩).pending = [] ∧
    (run (4 * (graphIndex u v).val + 3)
      ⟨[lookupCode], lookupInitial (graphIndex u v).val (enc.bits.map Data.bit)⟩).store 2 =
      Data.bit (graphBitAt enc.bits u v) := by
  have hh := lookupCode_run (graphIndex u v).val (enc.bits.map Data.bit)
  refine ⟨hh.1, hh.2.trans ?_⟩
  simp only [List.getElem?_map, graphBitAt]
  cases hx : enc.bits[(graphIndex u v).val]? <;> rfl

theorem graph_lookup_steps {N : ℕ} (u v : Fin N) :
    4 * (graphIndex u v).val + 3 ≤ 4 * N ^ 2 + 3 := by
  have hi := (graphIndex u v).isLt
  rw [Nat.pow_two]
  omega

end Machine
end GeneralizedSorting
