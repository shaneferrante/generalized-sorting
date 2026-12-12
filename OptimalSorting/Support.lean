import OptimalSorting.PartialProgram

namespace OptimalSorting.FiniteProgram
open Model SampleCount
variable {n : ℕ} {G : Graph n} {α β : Type}

/-- A property of the result on every branch, including every sequence of
allowed comparison answers and finite sampling outcomes. -/
def Ensures (post : α → Prop) : FiniteProgram G α → Prop
  | .done x => post x
  | .ask _ f => ∀ b, Ensures post (f b)
  | .draw _ _ f => ∀ x, Ensures post (f x)

theorem ensures_bind (p : FiniteProgram G α) (next : α → FiniteProgram G β)
    (post : β → Prop) : Ensures post (p.bind next) ↔ Ensures (fun x => Ensures post (next x)) p := by
  induction p with
  | done => rfl
  | ask e f ih => simp [bind,Ensures,ih]
  | draw d hd f ih => simp [bind,Ensures,ih]

theorem ensures_of_all (p : FiniteProgram G α) {post : α → Prop} (hp : ∀ x, post x) : Ensures post p := by
  induction p with
  | done x => exact hp x
  | ask e f ih => exact ih
  | draw d hd f ih => exact ih

theorem ensures_mono (p : FiniteProgram G α) {A B : α → Prop} (hp : Ensures A p) (h : ∀ x, A x → B x) :
    Ensures B p := by
  induction p with
  | done x => exact h x hp
  | ask e k ih => exact fun b => ih b (hp b)
  | draw d hd k ih => exact fun x => ih x (hp x)

theorem eval_mono_on (h : Hidden G) (c : ℝ) (f g : α → ℝ) (p : FiniteProgram G α)
    (hp : Ensures (fun x => f x ≤ g x) p) : eval h c f p ≤ eval h c g p := by
  induction p with
  | done => exact hp
  | ask e k ih => exact add_le_add_left (ih (h.answer e) (hp _)) _
  | draw d hd k ih => exact average_mono _ _ (fun x => ih x (hp x))

end OptimalSorting.FiniteProgram

namespace OptimalSorting.Partial
open Model FiniteProgram Incidences
variable {n : ℕ} {G : Graph n}

theorem predictor_subset (F : Finset (Edge G)) (r : ℕ) :
    Ensures (fun z => z.pending ⊆ F) (predictor F r) := by
  unfold predictor
  split
  next hF =>
    split
    next hn =>
      dsimp only
      split
      next hd =>
        apply (ensures_bind ..).mpr
        apply ensures_of_all
        intro xs
        unfold fromCoarse map
        apply (ensures_bind ..).mpr
        apply ensures_of_all
        exact finish_subset F _ _
      next => exact Finset.Subset.refl _
    next => exact Finset.Subset.refl _
  next => exact Finset.Subset.refl _

end OptimalSorting.Partial
