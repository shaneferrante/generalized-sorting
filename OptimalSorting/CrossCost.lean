import OptimalSorting.WitnessRisk

namespace OptimalSorting
open Finset SampleCount

section Means
variable {α : Type*} [Fintype α]

theorem average_add (f g : α → ℝ) :
    average (fun a => f a + g a) = average f + average g := by
  simp [average, Finset.sum_add_distrib, add_div]

theorem average_mul (c : ℝ) (f : α → ℝ) :
    average (fun a => c*f a) = c*average f := by
  simp [average, ← Finset.mul_sum, mul_div_assoc]

theorem average_const [Nonempty α] (c : ℝ) : average (fun _ : α => c) = c := by
  simp [average, (Fintype.card_pos (α := α)).ne']

theorem average_sum {β : Type*} (s : Finset β) (f : β → α → ℝ) :
    average (fun a => ∑ b ∈ s, f b a) = ∑ b ∈ s, average (f b) := by
  unfold average
  rw [Finset.sum_comm, Finset.sum_div]

theorem average_mono (f g : α → ℝ) (h : ∀ a, f a ≤ g a) : average f ≤ average g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (by positivity)

end Means
namespace CrossCost

/-- Tapes draw padded slot identifiers; both real and dummy slots have equal mass. -/
def hits {α : Type*} [DecidableEq α] {n : ℕ} (S : Finset α) (w : Tape n α) :=
  (univ.filter fun i => w i ∈ S).card

theorem hits_cons {α : Type*} [DecidableEq α] {n : ℕ} (S : Finset α) (a : α) (w : Tape n α) :
    hits S (Fin.cons a w) = (if a ∈ S then 1 else 0) + hits S w := by
  simp only [hits, Finset.card_filter]
  rw [Fin.sum_univ_succ]; simp

noncomputable def mass {α : Type*} [Fintype α] (S : Finset α) : ℝ :=
  S.card / (Fintype.card α : ℝ)

theorem indicator_mean {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    average (fun a : α => if a ∈ S then (1:ℝ) else 0) = mass S := by
  simp [average, mass, Finset.sum_ite_mem]

theorem mean_hits {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] (n : ℕ) (S : Finset α) :
    average (fun w : Tape n α => (hits S w : ℝ)) = n * mass S := by
  induction n with
  | zero => simp [hits, average]
  | succ n ih =>
    rw [average_cons]
    simp_rw [hits_cons, Nat.cast_add, apply_ite (Nat.cast : ℕ → ℝ)]
    simp only [Nat.cast_one, Nat.cast_zero, average_add, average_const, ih, indicator_mean]
    ring

/-- Exact second mixed moment of hit counts. Equal draw positions contribute the
intersection; distinct positions contribute the product. This includes good cross edges. -/
theorem mean_hit_product {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (n : ℕ) (S T : Finset α) :
    average (fun w : Tape n α => (hits S w : ℝ) * hits T w) =
      n * mass (S ∩ T) + (n:ℝ)*((n:ℝ)-1) * mass S * mass T := by
  induction n with
  | zero => simp [hits, average]
  | succ n ih =>
    rw [average_cons]
    let s := fun a : α => if a ∈ S then (1:ℝ) else 0
    let t := fun a : α => if a ∈ T then (1:ℝ) else 0
    have hst (a : α) : s a * t a = if a ∈ S ∩ T then 1 else 0 := by
      by_cases hs : a ∈ S <;> by_cases ht : a ∈ T <;> simp [s,t,hs,ht]
    have he (a : α) (w : Tape n α) :
        (hits S (Fin.cons a w) : ℝ)*hits T (Fin.cons a w) =
        (if a ∈ S ∩ T then 1 else 0) + (s a * hits T w + (t a * hits S w + (hits S w : ℝ)*hits T w)) := by
      rw [← hst]; simp only [hits_cons, Nat.cast_add, apply_ite (Nat.cast : ℕ → ℝ),
        Nat.cast_one, Nat.cast_zero, s,t]; ring
    simp_rw [he]
    simp only [average_add, average_const, average_mul, mean_hits, ih, indicator_mean]
    simp_rw [mul_comm (s _) ((n:ℝ) * mass T), mul_comm (t _) ((n:ℝ) * mass S)]
    simp only [average_mul, s,t, indicator_mean, Nat.cast_add_one]
    ring

/-- The precedence builder queries a physical cross edge only if both bad families were hit. -/
def crossQueries {α β : Type*} [DecidableEq α] (edges : Finset β) (rowBad colBad : β → Finset α)
    {n : ℕ} (w : Tape n α) := (edges.filter fun e => 0 < hits (rowBad e) w ∧ 0 < hits (colBad e) w).card

theorem cross_query_bound {α β : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (edges : Finset β) (rowBad colBad : β → Finset α) (n : ℕ) :
    average (fun w : Tape n α => (crossQueries edges rowBad colBad w : ℝ)) ≤
      ∑ e ∈ edges, (n * mass (rowBad e ∩ colBad e) +
        (n:ℝ)*((n:ℝ)-1) * mass (rowBad e) * mass (colBad e)) := by
  calc
    _ ≤ average (fun w : Tape n α => ∑ e ∈ edges, ((hits (rowBad e) w : ℝ)*hits (colBad e) w)) := by
      apply average_mono
      intro w
      rw [crossQueries, Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_le_sum
      intro e _
      split
      next h =>
        norm_cast
        exact Nat.mul_pos h.1 h.2
      next => simp; positivity
    _ = _ := by rw [average_sum]; simp_rw [mean_hit_product]

/-- The screen's overlap controls the sum of degree products on every remaining subgraph.
Weights b are arbitrary upper bounds on current column error degree. -/
theorem overlap_cross_weight (rows : Finset ℕ) (neighbors : ℕ → Finset ℕ)
    (high : Finset ℕ) (a b : ℕ → ℕ) (D s W : ℕ)
    (hd : ∀ u ∈ rows, (neighbors u).card ≤ D)
    (hov : ∀ u ∈ rows, 8*(neighbors u ∩ high).card ≤ s)
    (hhi : ∀ u ∈ rows, ∀ v ∈ neighbors u, b v ≤ D)
    (hlo : ∀ u ∈ rows, ∀ v ∈ neighbors u, v ∉ high → 2*b v ≤ s)
    (hw : ∑ u ∈ rows, a u ≤ W) :
    8*(∑ u ∈ rows, ∑ v ∈ neighbors u, a u*b v) ≤ 5*W*s*D := by
  have hrow (u) (hu : u ∈ rows) : 8*(∑ v ∈ neighbors u, b v) ≤ 5*s*D := by
    let H := neighbors u ∩ high
    let U := neighbors u \ H
    have hsub : H ⊆ neighbors u := Finset.inter_subset_left
    have hpart := Finset.sum_sdiff hsub (f := b)
    have hlo' : 2*(∑ v ∈ U, b v) ≤ U.card*s := calc
      _ = ∑ v ∈ U, 2*b v := Finset.mul_sum ..
      _ ≤ ∑ _ ∈ U, s := Finset.sum_le_sum fun v hv => hlo u hu v (Finset.mem_sdiff.mp hv).1
        (fun hh => (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hv).1,hh⟩))
      _ = _ := by simp
    have hhi' : (∑ v ∈ H, b v) ≤ H.card*D :=
      (Finset.sum_le_sum fun v hv => hhi u hu v (hsub hv)).trans_eq (by simp)
    have h1 := Nat.mul_le_mul_right s ((Finset.card_le_card (Finset.sdiff_subset : U ⊆ neighbors u)).trans (hd u hu))
    have h2 := Nat.mul_le_mul_right D (hov u hu)
    change (∑ v ∈ U, b v) + (∑ v ∈ H, b v) = _ at hpart
    change 8*H.card*D ≤ s*D at h2
    change U.card*s ≤ D*s at h1
    nlinarith
  simp_rw [← Finset.mul_sum]
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ u ∈ rows, a u*(5*s*D) := by
      apply Finset.sum_le_sum
      intro u hu
      have hh := Nat.mul_le_mul_left (a u) (hrow u hu)
      nlinarith
    _ ≤ _ := by rw [← Finset.sum_mul]; nlinarith [Nat.mul_le_mul_right (5*s*D) hw]

end CrossCost
end OptimalSorting
