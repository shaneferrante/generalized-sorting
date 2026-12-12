import GeneralizedSorting.RepairLoop
import GeneralizedSorting.QueryLimit

namespace GeneralizedSorting

def repairOutput {N : ℕ} (s : RepairState N) : Option (Equiv.Perm (Fin N)) :=
  if hc : TopologicalCertificate s.known then some (certifiedRank s.known hc) else none

theorem repairOutput_correct {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (s : RepairState N) (hs : RepairInvariant P h s)
    (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v) (ha : s.processed = Finset.univ) :
    repairOutput s = some h.rank := by
  have hc : TopologicalCertificate s.known := (topologicalCertificate_iff _).mpr ⟨⟨h.rank, hs.truthful⟩⟩
  have hcomp : Compatible s.known (certifiedRank s.known hc) := hc.2.2.2
  have hi : InducedComplete h Finset.univ s.known := by
    simpa [ha] using repairInvariant_induced P h s hs hcover
  simp [repairOutput, hc, complete_order_unique h s.known hi _ hcomp]

def cappedRepair {N : ℕ} {G : Input N} (P : PredictedEdges G) (trials fuel budget : ℕ) :
    QueryProgram G (Option (Equiv.Perm (Fin N))) :=
  ((repairLoop P trials fuel (repairInitial P)).limit budget).map (fun result => result.join.bind repairOutput)

theorem cappedRepair_correct {N : ℕ} {G : Input N} (P : PredictedEdges G) (h : HiddenOrder G)
    (trials fuel budget : ℕ) (hcover : ∀ u v, G.Adj u v → underlyingEdges P.arcs u v)
    (rank : Equiv.Perm (Fin N))
    (ho : some rank ∈ ((cappedRepair P trials fuel budget).law (fun q => q.answer h)).support) :
    rank = h.rank := by
  rw [cappedRepair, QueryProgram.law_map] at ho
  obtain ⟨result, hr, he⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  cases result with
  | none => simp at he
  | some result =>
    have hp := QueryProgram.limit_support _ _ budget result hr
    cases result with
    | none => simp at he
    | some s =>
      obtain ⟨hs, ha⟩ := repairLoop_support P h trials fuel (repairInitial P) (repairInitial_invariant P h) s hp
      have hc := repairOutput_correct P h s hs hcover ha
      simpa [hc] using he.symm

theorem cappedRepair_queries {N : ℕ} {G : Input N} (P : PredictedEdges G) (trials fuel budget : ℕ) :
    (cappedRepair P trials fuel budget).queryCount ≤ budget :=
  (((repairLoop P trials fuel (repairInitial P)).limit budget).map_queries_le _).trans
    (QueryProgram.limit_queries _ budget)

theorem cappedRepair_bits {N : ℕ} {G : Input N} (P : PredictedEdges G) (trials fuel budget : ℕ) :
    (cappedRepair P trials fuel budget).bitCount ≤ fuel * (trials * rejectionBits (N ^ 2)) :=
  (((repairLoop P trials fuel (repairInitial P)).limit budget).map_bits_le _).trans
    ((QueryProgram.limit_bits _ budget).trans (repairLoop_bits P trials fuel (repairInitial P)))

end GeneralizedSorting
