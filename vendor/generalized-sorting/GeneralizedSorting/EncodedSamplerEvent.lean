import GeneralizedSorting.PublicSamplerLaw
import GeneralizedSorting.MachineRankAccess

namespace GeneralizedSorting.Machine

theorem Data.list_injective : Function.Injective Data.list := by
  intro xs
  induction xs with
  | nil => intro ys h; cases ys <;> simp_all [Data.list]
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [Data.list] at h
    | cons y ys =>
      have hh : x = y ∧ Data.list xs = Data.list ys := by simpa [Data.list] using h
      exact congrArg₂ List.cons hh.1 (ih hh.2)

theorem rankData_injective {N : ℕ} : Function.Injective (fun r : Equiv.Perm (Fin N) => Data.list (rankValues r)) := by
  intro r s h
  have ht := Data.list_injective h
  apply Equiv.ext
  intro v
  apply Fin.ext
  have hv := congrArg (fun xs : List Data => (xs[v.val]?.getD .nil).nodes) ht
  simpa only [rankValues_lookup, Data.unary_nodes] using hv

end GeneralizedSorting.Machine

namespace GeneralizedSorting.RandomRAM
open scoped BigOperators

/-- Probability of the encoded images of an extension event. Injectivity
below ensures these distinct outputs are counted exactly once. -/
noncomputable def encodedExtensionEvent {N : ℕ} (Q : Finset (Fin N × Fin N))
    (law : PMF Machine.Data) (A : Finset (Extension Q)) : ℝ :=
  ∑ y ∈ A, (law (Machine.Data.list (Machine.rankValues y.val))).toReal

theorem encodedExtensionEvent_map {N : ℕ} (Q : Finset (Fin N × Fin N))
    (law : PMF (Extension Q)) (A : Finset (Extension Q)) :
    encodedExtensionEvent Q (law.map (fun y => Machine.Data.list (Machine.rankValues y.val))) A =
      eventProbability law A := by
  classical
  have heq (x y : Extension Q) : Machine.Data.list (Machine.rankValues x.val) =
      Machine.Data.list (Machine.rankValues y.val) ↔ x = y := by
    constructor
    · intro h; exact Subtype.ext (Machine.rankData_injective h)
    · rintro rfl; rfl
  simp only [encodedExtensionEvent, PMF.map_apply, heq, tsum_fintype]
  simp [eventProbability, finiteExpect, Finset.sum_ite_mem]

theorem publicSamplerProgram_event_bound {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p : ℕ) (hp : 0 < p) (A : Finset (Extension Q)) :
    |encodedExtensionEvent Q ((publicSamplerProgram Q p).law.map
        (fun result => result.state.readData (N * (N + 1)) (result.state.regs 9))) A -
      eventProbability (PMF.uniformOfFintype (Extension Q)) A| ≤ 2 * (p : ℝ)⁻¹ := by
  rw [publicSamplerProgram_law, encodedExtensionEvent_map]
  exact publicSamplerSpec_event_bound Q p hp A

theorem publicSamplerWord_event_bound {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p : ℕ) (hp : 0 < p) (A : Finset (Extension Q)) :
    |encodedExtensionEvent Q ((fairBits (publicSamplerBits N p)).map (fun digits =>
        let result := publicSamplerWordRun Q p (tapeOfDigits digits) 0
        result.1.state.readData (N * (N + 1)) (result.1.state.regs 9))) A -
      eventProbability (PMF.uniformOfFintype (Extension Q)) A| ≤ 2 * (p : ℝ)⁻¹ := by
  rw [publicSamplerWord_law, encodedExtensionEvent_map]
  exact publicSamplerSpec_event_bound Q p hp A

end GeneralizedSorting.RandomRAM
