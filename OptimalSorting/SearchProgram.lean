import OptimalSorting.Traversal
import OptimalSorting.Model

/-! The legal edge-query implementation of the two traversals in Section 4.
Only the specification `truth` reads the hidden order. -/
namespace OptimalSorting.SearchProgram
open Finset Model

structure Layout {n : ℕ} (G : Graph n) where
  neighbors : ℕ → Finset ℕ
  row : ℕ → ℕ
  col : ℕ → ℕ
  quotaSize : ℕ
  /-- The Boolean specifies which physical answer makes this incidence good. -/
  lookup : ℕ → ℕ → Option (Edge G × Bool)
  present : ∀ u y, (lookup u y).isSome ↔ u ∈ neighbors y

namespace Layout

variable {n : ℕ} {G : Graph n} (p : Layout G)

def view (known : ℕ → Finset ℕ) : Search :=
  ⟨p.neighbors,known,p.row,p.col,p.quotaSize⟩

def truth (h : Hidden G) : Search :=
  p.view fun y => (p.neighbors y).filter fun u =>
    (match p.lookup u y with
    | some (e,a) => h.answer e == a
    | none => false : Bool) = true

/-- Probe a finite list of real incidences, accumulating its good rows. -/
def scan {α : Type} (y : ℕ) (finish : Finset ℕ → Program G α) :
    List ℕ → Finset ℕ → Program G α
  | [], good => finish good
  | u :: us, good =>
    match p.lookup u y with
    | none => scan y finish us good
    | some (e,a) => .ask e fun b => scan y finish us (if b = a then insert u good else good)

theorem scan_run {α : Type} (h : Hidden G) (tape : ℕ → Bool) (i y : ℕ)
    (finish : Finset ℕ → Program G α) (rs : List ℕ) (good : Finset ℕ)
    (hrows : ∀ u ∈ rs, u ∈ p.neighbors y) :
    let r := run h tape (finish (good ∪ (rs.toFinset ∩ (p.truth h).good y))) i
    run h tape (p.scan y finish rs good) i = ⟨r.value,r.queries+rs.length,r.bits⟩ := by
  induction rs generalizing good with
  | nil => simp [scan]
  | cons u us ih =>
    have hu := hrows u (by simp)
    have ht := fun z (hz : z ∈ us) => hrows z (List.mem_cons_of_mem _ hz)
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ((p.present u y).mpr hu)
    obtain ⟨e,a⟩ := v
    have hgood : u ∈ (p.truth h).good y ↔ h.answer e = a := by simp [truth,view,hu,hv]
    by_cases ha : h.answer e = a
    · have he : good ∪ ((u::us).toFinset ∩ (p.truth h).good y) =
          insert u good ∪ (us.toFinset ∩ (p.truth h).good y) := by
        ext; simp only [mem_union,mem_inter,List.toFinset_cons,mem_insert]; grind
      rw [he]; simp [scan,hv,run,ha,ih _ ht,Nat.add_assoc]
    · have he : good ∪ ((u::us).toFinset ∩ (p.truth h).good y) =
          good ∪ (us.toFinset ∩ (p.truth h).good y) := by
        ext; simp only [mem_union,mem_inter,List.toFinset_cons,mem_insert]; grind
      rw [he]; simp [scan,hv,run,ha,ih _ ht,Nat.add_assoc]

def sortRows (U : Finset ℕ) := U.sort (· ≤ ·)

def learn {α : Type} (y : ℕ) (U : Finset ℕ) (finish : Finset ℕ → Program G α) :=
  p.scan y finish (sortRows U) ∅

theorem learn_run {α : Type} (h : Hidden G) (tape : ℕ → Bool) (i y : ℕ)
    (U : Finset ℕ) (hU : U ⊆ p.neighbors y) (finish : Finset ℕ → Program G α) :
    let r := run h tape (finish (U ∩ (p.truth h).good y)) i
    run h tape (p.learn y U finish) i = ⟨r.value,r.queries+U.card,r.bits⟩ := by
  simpa [learn, sortRows] using p.scan_run h tape i y finish (sortRows U) ∅
    (fun z hz => hU ((Finset.mem_sort _).mp hz))

/-- Query the cross incidences once per distinct witness row and candidate column. -/
def cross {α : Type} (rows : Finset ℕ) (finish : (ℕ → Finset ℕ) → Program G α) :
    List ℕ → (ℕ → Finset ℕ) → Program G α
  | [], known => finish known
  | y::ys, known => p.learn y (rows ∩ p.neighbors y) fun good =>
      cross rows finish ys (Function.update known y good)

def crossCost (rows : Finset ℕ) (ys : List ℕ) :=
  (ys.map fun y => (rows ∩ p.neighbors y).card).sum

theorem cross_run {α : Type} (h : Hidden G) (tape : ℕ → Bool) (i : ℕ)
    (rows : Finset ℕ) (finish : (ℕ → Finset ℕ) → Program G α)
    (ys : List ℕ) (known : ℕ → Finset ℕ) :
    let table := fun y => if y ∈ ys then rows ∩ (p.truth h).good y else known y
    let r := run h tape (finish table) i
    run h tape (p.cross rows finish ys known) i = ⟨r.value,r.queries+p.crossCost rows ys,r.bits⟩ := by
  induction ys generalizing known with
  | nil => simp [cross,crossCost]
  | cons y ys ih =>
    have hsub : (p.truth h).good y ⊆ p.neighbors y := filter_subset ..
    have he : rows ∩ p.neighbors y ∩ (p.truth h).good y = rows ∩ (p.truth h).good y := by
      ext u; simp only [mem_inter]; specialize @hsub u; tauto
    have hfun : (fun z => if z ∈ ys then rows ∩ (p.truth h).good z else
        Function.update known y (rows ∩ (p.truth h).good y) z) =
        (fun z => if z ∈ y::ys then rows ∩ (p.truth h).good z else known z) := by
      funext z; by_cases hzy : z = y <;> simp [hzy, Function.update, List.mem_cons]
    simp only [cross,p.learn_run h tape i y _ inter_subset_right,he,ih,hfun]
    simp [crossCost,Nat.add_left_comm,Nat.add_comm]

/-- Being active is computable from exactly the consumed rows and public neighborhoods. -/
def active (A touched : Finset ℕ) (y : ℕ) : Prop :=
  y ∉ A ∧ p.quotaSize < (p.neighbors y \ touched).card

instance (A touched : Finset ℕ) (y : ℕ) : Decidable (p.active A touched y) :=
  inferInstanceAs (Decidable (_ ∧ _))

def consumed (g : Search) (A : Finset ℕ) := A.biUnion g.good

theorem untouched_eq (g : Search) (A : Finset ℕ) (x : ℕ) :
    g.untouched A x = g.neighbors x \ consumed g A := by
  ext; simp [Search.untouched,consumed]

theorem active_iff (h : Hidden G) (A : Finset ℕ) (y : ℕ) :
    p.active A (consumed (p.truth h) A) y ↔ (p.truth h).Active A y := by
  rw [Search.Active,untouched_eq]; rfl

theorem consume_update (h : Hidden G) (A : Finset ℕ) (y : ℕ) :
    let T := consumed (p.truth h) A
    T ∪ ((p.neighbors y \ T) ∩ (p.truth h).good y) = consumed (p.truth h) (insert y A) := by
  have hs : (p.truth h).good y ⊆ p.neighbors y := filter_subset ..
  ext u; specialize @hs u
  simp only [consumed,biUnion_insert,mem_union,mem_sdiff,mem_inter]; tauto

/-- Stop before probing a selection past the cap. -/
def raw {α : Type} (cap : ℕ) (failure : Program G α) (finish : Finset ℕ → Program G α) :
    List ℕ → Finset ℕ → Finset ℕ → Program G α
  | [], A, _ => finish A
  | y::ys, A, T =>
    if p.active A T y then
      if A.card < cap then
        p.learn y (p.neighbors y \ T) fun good => raw cap failure finish ys (insert y A) (T ∪ good)
      else failure
    else raw cap failure finish ys A T


def endSet (g : Search) (A : Finset ℕ) (ys : List ℕ) := A ∪ (g.raw A ys).toFinset

theorem raw_value {α : Type} (h : Hidden G) (tape : ℕ → Bool) (i cap : ℕ)
    (failure : Program G α) (finish : Finset ℕ → Program G α)
    (ys : List ℕ) (A : Finset ℕ) (hcap : A.card ≤ cap) :
    let S := endSet (p.truth h) A ys
    (run h tape (p.raw cap failure finish ys A (consumed (p.truth h) A)) i).value =
      (run h tape (if S.card ≤ cap then finish S else failure) i).value := by
  induction ys generalizing A with
  | nil => simp [raw,endSet,Search.raw,hcap]
  | cons y ys ih =>
    by_cases ha : (p.truth h).Active A y
    · have he : endSet (p.truth h) A (y::ys) = endSet (p.truth h) (insert y A) ys := by
        simp [endSet, Search.raw,ha]
      rw [he]
      simp only [raw, p.active_iff, if_pos ha]
      by_cases hk : A.card < cap
      · rw [if_pos hk]
        rw [p.learn_run _ _ _ _ _ sdiff_subset,p.consume_update]
        exact ih _ (by rw [card_insert_of_notMem ha.1]; omega)
      · have hbig : cap < (endSet (p.truth h) (insert y A) ys).card := by
          have hsub : insert y A ⊆ endSet (p.truth h) (insert y A) ys := subset_union_left
          have hc := card_le_card hsub
          rw [card_insert_of_notMem ha.1] at hc
          omega
        simp [hk,hbig.not_ge]
    · simpa only [raw,p.active_iff,if_neg ha,endSet,Search.raw] using ih A hcap

def Agrees (g : Search) (known : ℕ → Finset ℕ) (I C : Finset ℕ) : Prop :=
  ∀ i ∈ I, ∀ y ∈ C, g.row i ∈ known y ↔ g.row i ∈ g.good y

theorem topo_agrees (h : Hidden G) (I C : Finset ℕ) (known : ℕ → Finset ℕ)
    (ht : Agrees (p.truth h) known I C) (k : ℕ) (R : Finset ℕ) (hr : R ⊆ C) :
    (p.view known).topo I R k = (p.truth h).topo I R k := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have he : (p.view known).sources I R = (p.truth h).sources I R := by
      ext y; simp only [Search.sources,mem_filter]
      constructor <;> rintro ⟨hy,hp⟩ <;> refine ⟨hy,fun i hi hg => hp i hi ?_⟩
      · exact (ht i hi y (hr hy)).mpr hg
      · exact (ht i hi y (hr hy)).mp hg
    simp only [Search.topo,he]
    split
    · congr 1; exact ih _ ((erase_subset ..).trans hr)
    · rfl

def choices (known : ℕ → Finset ℕ) (I S A T : Finset ℕ) :=
  (S \ A).filter fun y => ∀ i ∈ I, p.row i ∈ known y → ¬ p.active A T (p.col i)

theorem choices_eq (h : Hidden G) (known : ℕ → Finset ℕ) (I S A : Finset ℕ)
    (ht : Agrees (p.truth h) known I S) :
    p.choices known I S A (consumed (p.truth h) A) = (p.truth h).choices S I A := by
  ext y
  simp only [choices,Search.choices,mem_filter,Search.Feasible,Search.Blocks,p.active_iff]
  constructor
  · rintro ⟨hy,hp⟩
    exact ⟨hy,fun i hi ⟨hg,ha⟩ => hp i hi ((ht i hi y (mem_sdiff.mp hy).1).mpr hg) ha⟩
  · rintro ⟨hy,hp⟩
    exact ⟨hy,fun i hi hg ha => hp i hi ⟨(ht i hi y (mem_sdiff.mp hy).1).mp hg,ha⟩⟩

/-- For each row, only its first good neighbor in the canonical order matters. -/
def layers (g : Search) (T : Finset ℕ) : List ℕ → List (Finset ℕ)
  | [] => []
  | y::ys => (g.good y \ T) :: layers g (T ∪ g.good y) ys

def replay {α : Type} (known : ℕ → Finset ℕ) (I S : Finset ℕ) :
    ℕ → Finset ℕ → Finset ℕ → (List (Finset ℕ) → Program G α) → Program G α
  | 0, _, _, finish => finish []
  | k+1, A, T, finish =>
    let C := p.choices known I S A T
    if hc : C.Nonempty then
      let y := C.min' hc
      p.learn y (p.neighbors y \ T) fun good =>
        replay known I S k (insert y A) (T ∪ good) (fun tail => finish (good :: tail))
    else finish []

theorem replay_value {α : Type} (h : Hidden G) (tape : ℕ → Bool) (i : ℕ)
    (known : ℕ → Finset ℕ) (I S : Finset ℕ) (ht : Agrees (p.truth h) known I S)
    (k : ℕ) (A : Finset ℕ) (finish : List (Finset ℕ) → Program G α) :
    let T := consumed (p.truth h) A
    let result := layers (p.truth h) T ((p.truth h).replay S I A k)
    (run h tape (p.replay known I S k A T finish) i).value = (run h tape (finish result) i).value := by
  induction k generalizing A finish with
  | zero => rfl
  | succ k ih =>
    simp only [replay,p.choices_eq h known I S A ht,Search.replay]
    split
    next hc =>
      let y := ((p.truth h).choices S I A).min' hc
      let T := consumed (p.truth h) A
      have he : (p.neighbors y \ T) ∩ (p.truth h).good y = (p.truth h).good y \ T := by
        have hs : (p.truth h).good y ⊆ p.neighbors y := filter_subset ..
        ext u; specialize @hs u; simp only [mem_inter,mem_sdiff]; tauto
      have hu : consumed (p.truth h) (insert y A) = T ∪ (p.truth h).good y := by
        simp [consumed, T, union_comm]
      rw [p.learn_run _ _ _ _ _ sdiff_subset,p.consume_update,ih]
      change (run h tape (finish (((p.neighbors y \ T) ∩ (p.truth h).good y) :: _)) i).value = _
      rw [he,hu]; rfl
    next => rfl

def layerQuota (k : ℕ) (U : Finset ℕ) : List (Finset ℕ) → Finset ℕ
  | [] => Search.takeIds k U
  | a::as =>
    let late := layerQuota k (U \ a) as
    late ∪ Search.takeIds (k - late.card) (U ∩ a)

theorem layerQuota_eq (g : Search) (ys : List ℕ) (T U : Finset ℕ) (hd : Disjoint U T) :
    layerQuota g.quotaSize U (layers g T ys) = g.quota U ys := by
  induction ys generalizing T U with
  | nil => rfl
  | cons y ys ih =>
    have he : U \ (g.good y \ T) = U \ g.good y := by
      ext u; have h : u ∈ U → u ∉ T := fun hu => disjoint_left.mp hd hu; simp only [mem_sdiff]; tauto
    have hi : U ∩ (g.good y \ T) = U ∩ g.good y := by
      ext u; have h : u ∈ U → u ∉ T := fun hu => disjoint_left.mp hd hu; simp only [mem_inter,mem_sdiff]; tauto
    have hn : Disjoint (U \ g.good y) (T ∪ g.good y) := by
      apply disjoint_left.mpr; intro u h₁ h₂
      rcases mem_union.mp h₂ with ht | hg
      · exact disjoint_left.mp hd (mem_sdiff.mp h₁).1 ht
      · exact (mem_sdiff.mp h₁).2 hg
    simp only [layers,layerQuota,Search.quota,he,hi,ih _ _ hn]


structure Report where
  selected : Finset ℕ
  labels : List (Finset ℕ)

def Report.covers (r : Report) (neighbors : ℕ → Finset ℕ) (t u x : ℕ) : Prop :=
  x ∈ r.selected ∨ u ∈ layerQuota t (neighbors x) r.labels

def search (I : Finset ℕ) (cap : ℕ) : Program G (Option Report) :=
  let C := I.image p.col
  p.cross (I.image p.row) (fun known =>
    let ys := (p.view known).topo I C C.card
    p.raw cap (.done none) (fun S =>
      p.replay known I S S.card ∅ ∅ (fun labels => .done (some ⟨S,labels⟩))) ys ∅ ∅)
    (sortRows C) (fun _ => ∅)

theorem topo_subset (g : Search) (I R : Finset ℕ) (k : ℕ) :
    (g.topo I R k).toFinset ⊆ R := by
  induction k generalizing R with
  | zero => simp [Search.topo]
  | succ k ih =>
    simp only [Search.topo]
    split
    next hs =>
      let y := (g.sources I R).min' hs
      have hy : y ∈ R := (filter_subset ..) (min'_mem (g.sources I R) hs)
      rw [List.toFinset_cons]
      exact insert_subset hy ((ih (R.erase y)).trans (erase_subset ..))
    next => simp

/-- The completed report and the exact cap-failure event coincide with the search
used in the finite-sample compression theorem, for every tape. -/
theorem search_value (h : Hidden G) (tape : ℕ → Bool) (i cap : ℕ) (I : Finset ℕ) :
    let g := p.truth h
    let S := g.selected I
    (run h tape (p.search I cap) i).value =
      if S.card ≤ cap then some ⟨S,layers g ∅ (g.canonical S I)⟩ else none := by
  let g := p.truth h
  let C := I.image p.col
  let table := fun y => if y ∈ sortRows C then I.image p.row ∩ g.good y else ∅
  have ht : Agrees g table I C := by
    intro j hj y hy
    have hrow : p.row j ∈ I.image p.row := mem_image_of_mem _ hj
    simp [table,sortRows,hy,g,truth,view,hrow]
  have htop := p.topo_agrees h I C table ht C.card C (Subset.refl C)
  have hsel : g.selected I ⊆ C :=
    (g.raw_subset ∅ (g.topo I C C.card)).trans (topo_subset ..)
  have ht' : Agrees g table I (g.selected I) := fun j hj y hy => ht j hj y (hsel hy)
  unfold search
  rw [p.cross_run]
  change (run h tape (p.raw cap _ _ ((p.view table).topo I C C.card) ∅ ∅) i).value = _
  rw [htop]
  have he : consumed g ∅ = ∅ := by simp [consumed]
  have rawAtEmpty (finish : Finset ℕ → Program G (Option Report)) :=
    p.raw_value h tape i cap (.done none) finish (g.topo I C C.card) ∅ (by simp)
  simp only [show consumed (p.truth h) ∅ = ∅ from he] at rawAtEmpty
  rw [rawAtEmpty]
  have hS : endSet g ∅ (g.topo I C C.card) = g.selected I := by simp [endSet,Search.selected,Search.candidates,C,g,truth,view]
  change (run h tape (if (endSet g ∅ (g.topo I C C.card)).card ≤ cap then _ else _) i).value = _
  rw [hS]
  by_cases hc : (g.selected I).card ≤ cap
  · rw [if_pos hc,if_pos hc]
    have replayAtEmpty := p.replay_value h tape i table I _ ht' (g.selected I).card ∅
      (fun labels => .done (some (Report.mk (g.selected I) labels)))
    simp only [show consumed (p.truth h) ∅ = ∅ from he] at replayAtEmpty
    exact replayAtEmpty
  · rw [if_neg hc,if_neg hc]; rfl

theorem report_covers (h : Hidden G) (tape : ℕ → Bool) (i cap : ℕ)
    (I : Finset ℕ) (r : Report) (hr : (run h tape (p.search I cap) i).value = some r) (u x : ℕ) :
    r.covers p.neighbors p.quotaSize u x ↔ (p.truth h).search I u x := by
  rw [p.search_value] at hr
  split at hr
  · cases hr
    let g := p.truth h
    change (_ ∨ u ∈ layerQuota g.quotaSize (g.neighbors x) (layers g ∅ (g.canonical (g.selected I) I))) ↔
      (_ ∨ u ∈ g.quota (g.neighbors x) (g.canonical (g.selected I) I))
    rw [layerQuota_eq _ _ _ _ (by simp)]
  · contradiction

end Layout
end OptimalSorting.SearchProgram
