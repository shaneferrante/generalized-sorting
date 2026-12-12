import OptimalSorting.Program
import OptimalSorting.Independent

/-! Uniform finite choices give a compositional semantics for adaptive calls.
Each primitive draw is an integer in a public interval. Product and function
tapes below are sampled one coordinate at a time. -/
namespace OptimalSorting
open Model SampleCount

inductive FiniteProgram {n : ℕ} (G : Graph n) (α : Type) where
  | done (value : α)
  | ask (e : Edge G) (next : Bool → FiniteProgram G α)
  | draw (d : ℕ) (positive : 0 < d) (next : Fin d → FiniteProgram G α)

namespace FiniteProgram
variable {n : ℕ} {G : Graph n} {α β γ : Type}

def bind (p : FiniteProgram G α) (next : α → FiniteProgram G β) : FiniteProgram G β :=
  match p with
  | .done x => next x
  | .ask e f => .ask e (fun b => (f b).bind next)
  | .draw d hd f => .draw d hd (fun x => (f x).bind next)

/-- A legal comparison has price c; the terminal value is measured by f. -/
noncomputable def eval (h : Hidden G) (c : ℝ) (f : α → ℝ) : FiniteProgram G α → ℝ
  | .done x => f x
  | .ask e g => c + eval h c f (g (h.answer e))
  | .draw _ _ g => average fun x => eval h c f (g x)

theorem eval_bind (h : Hidden G) (c : ℝ) (f : β → ℝ) (p : FiniteProgram G α) (g : α → FiniteProgram G β) :
    eval h c f (p.bind g) = eval h c (fun x => eval h c f (g x)) p := by
  induction p with
  | done => rfl
  | ask e k ih => simp [bind,eval,ih]
  | draw d hd k ih => simp [bind,eval,ih]

theorem eval_mono (h : Hidden G) (c : ℝ) (f g : α → ℝ) (hfg : ∀ x, f x ≤ g x) (p : FiniteProgram G α) :
    eval h c f p ≤ eval h c g p := by
  induction p with
  | done => exact hfg _
  | ask e k ih => exact add_le_add_left (ih _) _
  | draw d hd k ih => exact average_mono _ _ ih

theorem eval_const (h : Hidden G) (c : ℝ) (p : FiniteProgram G α) :
    eval h 0 (fun _ => c) p = c := by
  induction p with
  | done => rfl
  | ask e k ih => simp [eval,ih]
  | draw d hd k ih => letI := Fin.pos_iff_nonempty.mp hd; simp [eval,ih,average_const]

theorem eval_add (h : Hidden G) (c b : ℝ) (f g : α → ℝ) (p : FiniteProgram G α) :
    eval h (c+b) (fun x => f x+g x) p = eval h c f p + eval h b g p := by
  induction p with
  | done => rfl
  | ask e k ih => simp only [eval,ih]; ring
  | draw d hd k ih => simp [eval,ih,average_add]

theorem eval_scale (h : Hidden G) (c b : ℝ) (f : α → ℝ) (p : FiniteProgram G α) :
    eval h (c*b) (fun x => c*f x) p = c*eval h b f p := by
  induction p with
  | done => rfl
  | ask e k ih => simp only [eval,ih]; ring
  | draw d hd k ih => simp [eval,ih,average_mul]

def ofFixed (bits : ℕ → Bool) : Program G α → ℕ → FiniteProgram G α
  | .done x, _ => .done x
  | .ask e f, i => .ask e (fun b => ofFixed bits (f b) i)
  | .coin f, i => ofFixed bits (f (bits i)) (i+1)

theorem eval_fixed (h : Hidden G) (bits : ℕ → Bool) (p : Program G α) (i : ℕ) (c : ℝ) (f : α → ℝ) :
    eval h c f (ofFixed bits p i) = c*(run h bits p i).queries + f (run h bits p i).value := by
  induction p generalizing i with
  | done => simp [ofFixed,eval,run]
  | ask e k ih => simp [ofFixed,eval,run,ih]; ring
  | coin k ih => simp [ofFixed,run,ih]

/-- A sampler has zero comparison cost and exactly the specified finite law. -/
def Uniform [Fintype α] (p : FiniteProgram G α) : Prop :=
  ∀ (h : Hidden G) (c : ℝ) (f : α → ℝ), eval h c f p = average f

def slot (d : ℕ) (hd : 0 < d) : FiniteProgram G (Fin d) := .draw d hd .done

theorem uniform_slot (d : ℕ) (hd : 0 < d) : Uniform (G := G) (slot d hd) := by
  intro h c f; rfl

def map (p : FiniteProgram G α) (g : α → β) := p.bind fun x => .done (g x)

theorem uniform_equiv [Fintype α] [Fintype β] {p : FiniteProgram G α} (hp : Uniform p) (e : α ≃ β) :
    Uniform (p.map e) := by
  intro h c f
  rw [map,eval_bind,hp]; exact Coarse.average_equiv e f

def product (p : FiniteProgram G α) (q : FiniteProgram G β) :=
  p.bind fun x => q.map fun y => (x,y)

theorem uniform_product [Fintype α] [Fintype β] {p : FiniteProgram G α} {q : FiniteProgram G β}
    (hp : Uniform p) (hq : Uniform q) : Uniform (product p q) := by
  intro h c f
  rw [product,eval_bind,hp,Coarse.average_pair f]
  simp only [map,eval_bind,eval,hq h c]

def vector (p : FiniteProgram G α) : (m : ℕ) → FiniteProgram G (Tape m α)
  | 0 => .done (fun i => Fin.elim0 i)
  | m+1 => p.bind fun x => (vector p m).map (Fin.cons (α := fun _ : Fin (m+1) => α) x)

theorem uniform_vector [Fintype α] [Nonempty α] {p : FiniteProgram G α} (hp : Uniform p) (m : ℕ) :
    Uniform (p.vector m) := by
  induction m with
  | zero => intro h c f; simp [vector,eval,average]; congr 1
  | succ m ih =>
    intro h c f
    rw [vector,eval_bind,hp,average_cons]
    simp only [map,eval_bind,eval,ih h c]

def family {ι : Type} {m : ℕ} (enumerate : Fin m ≃ ι) (p : FiniteProgram G α) :=
  (p.vector m).map (Equiv.arrowCongr enumerate (Equiv.refl α))

theorem uniform_family {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} [Fintype α] [Nonempty α]
    (enumerate : Fin m ≃ ι) {p : FiniteProgram G α} (hp : Uniform p) : Uniform (family enumerate p) :=
  uniform_equiv (uniform_vector hp m) _

end FiniteProgram
end OptimalSorting
