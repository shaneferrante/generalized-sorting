import OptimalSorting.CrossTableRAM
import OptimalSorting.TopologicalRAM

namespace OptimalSorting.SearchPrecedence
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine SearchProgram.Layout
variable {n : ℕ} {G : Graph n}

/-- Witness columns with a known comparison pointing into column y. -/
def predecessors (p : SearchProgram.Layout G) (I : Finset ℕ) (known : ℕ → Finset ℕ) (y : ℕ) :=
  (I.filter fun j => p.row j ∈ known y).image p.col

def edges (M : ℕ) (p : SearchProgram.Layout G) (I : Finset ℕ) (known : ℕ → Finset ℕ) : Finset (Arc M) :=
  univ.filter fun z => z.1.val ∈ predecessors p I known z.2.val

def restrict (M : ℕ) (S : Finset ℕ) : Finset (Fin M) := univ.filter fun x => x.val ∈ S

theorem source_iff (p : SearchProgram.Layout G) (I R : Finset ℕ) (known : ℕ → Finset ℕ) (y : ℕ) :
    y ∈ (p.view known).sources I R ↔ y ∈ R ∧ ∀ x∈R, x ∉ predecessors p I known y := by
  simp only [Search.sources,SearchProgram.Layout.view,mem_filter,predecessors,mem_image,not_exists,not_and]
  constructor
  · rintro ⟨hy,h⟩
    exact ⟨hy,fun x hx j hj he => h j hj.1 hj.2 (he ▸ hx)⟩
  · rintro ⟨hy,h⟩
    exact ⟨hy,fun j hj hrow hcol => h _ hcol j ⟨hj,hrow⟩ rfl⟩

theorem sources_eq (M : ℕ) (p : SearchProgram.Layout G) (I R : Finset ℕ) (known : ℕ → Finset ℕ) (hr : R⊆range M) :
    Model.sources (edges M p I known) (restrict M R) = restrict M ((p.view known).sources I R) := by
  ext y
  simp only [Model.sources,restrict,edges,mem_filter,mem_univ,true_and,source_iff]
  constructor
  · rintro ⟨hy,h⟩
    exact ⟨hy,fun x hx => h ⟨x,mem_range.mp (hr hx)⟩ hx⟩
  · rintro ⟨hy,h⟩
    exact ⟨hy,fun x hx => h x.val hx⟩

theorem min_restrict (M : ℕ) (S : Finset ℕ) (hs : S.Nonempty) (hb : S⊆range M) :
    let m := S.min' hs
    let x : Fin M := ⟨m,mem_range.mp (hb (S.min'_mem hs))⟩
    ∃ h : (restrict M S).Nonempty, (restrict M S).min' h = x := by
  let x : Fin M := ⟨S.min' hs,mem_range.mp (hb (S.min'_mem hs))⟩
  have hx : x∈restrict M S := mem_filter.mpr ⟨mem_univ _,min'_mem _ hs⟩
  let hh : (restrict M S).Nonempty := ⟨x,hx⟩
  exact ⟨hh,le_antisymm (min'_le _ _ hx) (min'_le S _ (mem_filter.mp (min'_mem _ hh)).2)⟩

theorem topo_list (M : ℕ) (p : SearchProgram.Layout G) (I R : Finset ℕ) (known : ℕ → Finset ℕ) (hr : R⊆range M) (k : ℕ) :
    (topoListFuel (edges M p I known) k (restrict M R)).map Fin.val = (p.view known).topo I R k := by
  rw [TopologicalRAM.same_list]
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    let S := (p.view known).sources I R
    have hb : S⊆range M := (filter_subset ..).trans hr
    have he := sources_eq M p I R known hr
    by_cases hs : S.Nonempty
    · obtain ⟨hn,hmin⟩ := min_restrict M S hs hb
      let y := S.min' hs
      let x : Fin M := ⟨y,mem_range.mp (hb (min'_mem S hs))⟩
      have erase : (restrict M R).erase x = restrict M (R.erase y) := by
        ext u; simp [restrict,x,Fin.ext_iff]
      simp only [Model.topSort,he,Search.topo,← show S = (p.view known).sources I R from rfl,dif_pos hs,dif_pos hn,hmin,List.map_cons]
      change y :: (Model.topSort (edges M p I known) ((restrict M R).erase x) k).map Fin.val = y :: _
      rw [erase,ih (R.erase y) ((erase_subset ..).trans hr)]
    · have hn : ¬(restrict M S).Nonempty := by rintro ⟨x,hx⟩; exact hs ⟨x.val,(mem_filter.mp hx).2⟩
      simp only [Model.topSort,he,Search.topo,← show S = (p.view known).sources I R from rfl,dif_neg hs,dif_neg hn,List.map_nil]

theorem topo_exec (M : ℕ) (p : SearchProgram.Layout G) (I R : Finset ℕ) (known : ℕ → Finset ℕ) (hr : R⊆range M)
    (k : ℕ) (s : Store 17) (hedges : s 11 = columnsData (directedColumns (edges M p I known)))
    (hmask : s 12 = Data.list ((remainingBits (restrict M R)).map Data.bit)) (hfuel : s 13 = Data.unary k) :
    ∃ out c, Exec topoCode s out c ∧ c ≤ k*(12*M*M+38*M+46)+7 ∧
      out 15 = Data.list (((p.view known).topo I R k).map Data.unary) := by
  obtain ⟨out,c,ho,hc,h15⟩ := topoCode_correct (edges M p I known) (restrict M R) k s hedges hmask hfuel
  refine ⟨out,c,ho,hc,?_⟩
  rw [← topo_list M p I R known hr k,List.map_map]
  exact h15

end OptimalSorting.SearchPrecedence
