import OptimalSorting.QueryTheorem

namespace OptimalSorting.DrawWork
open Finset Model FiniteProgram FairCompiler GeneralizedSorting
variable {n : ℕ} {G : Graph n} {α β : Type}

/-- Sum of the integer range sizes along a worst branch. This bounds both
the number of draws and the number of bits in one round of each draw. -/
def work : FiniteProgram G α → ℕ
  | .done _ => 0
  | .ask _ k => max (work (k false)) (work (k true))
  | .draw d _ k => d+univ.sup (fun x => work (k x))

theorem child (k : Bool → FiniteProgram G α) (a : Bool) : work (k a) ≤ max (work (k false)) (work (k true)) := by
  cases a
  · exact le_max_left ..
  · exact le_max_right ..

theorem bind_bound (p : FiniteProgram G α) (k : α → FiniteProgram G β) (b : ℕ) (hk : ∀ a, work (k a) ≤ b) :
    work (p.bind k) ≤ work p + b := by
  induction p with
  | done a => simpa [FiniteProgram.bind,work] using hk a
  | ask e f ih =>
    change max _ _ ≤ max _ _ + b
    exact max_le ((ih false).trans (Nat.add_le_add_right (le_max_left ..) b))
      ((ih true).trans (Nat.add_le_add_right (le_max_right ..) b))
  | draw d hd f ih =>
    change d+univ.sup _ ≤ (d+univ.sup _)+b
    rw [Nat.add_assoc]; apply Nat.add_le_add_left
    exact Finset.sup_le (fun i _ => (ih i).trans (Nat.add_le_add_right (le_sup (f := fun j => work (f j)) (mem_univ i)) b))

theorem map_bound (p : FiniteProgram G α) (f : α → β) : work (p.map f) ≤ work p := by
  simpa using bind_bound p (fun a => .done (f a)) 0 (fun _ => le_rfl)

theorem product_bound (p : FiniteProgram G α) (q : FiniteProgram G β) : work (product p q) ≤ work p+work q :=
  bind_bound p _ _ (fun _ => map_bound q _)

theorem vector_bound (p : FiniteProgram G α) (m : ℕ) : work (p.vector m) ≤ m*work p := by
  induction m with
  | zero => simp [vector,work]
  | succ m ih =>
    apply (bind_bound p _ _ (fun _ => (map_bound (p.vector m) _).trans ih)).trans_eq
    ring

theorem slot_bound (d : ℕ) (hd : 0 < d) : work (G := G) (slot d hd) = d := by
  change d+univ.sup (fun _ : Fin d => 0) = d
  simp [show (univ.sup (fun _ : Fin d => 0)) = 0 from Nat.eq_zero_of_le_zero (Finset.sup_le (fun _ _ => le_rfl))]
theorem fixed_zero (bits : ℕ → Bool) (p : Program G α) (i : ℕ) : work (ofFixed bits p i) = 0 := by
  induction p generalizing i with
  | done => rfl
  | ask e k ih => simp [ofFixed,work,ih]
  | coin k ih => exact ih _ _

theorem onDraw_bound (p : FiniteProgram G α) (g : α → Program G β) : work (onDraw p g) ≤ work p := by
  simpa using bind_bound p _ 0 (fun _ => (fixed_zero ..).le)

theorem bits_withBits (bits : BitProgram α) (k : α → Program G β) (b : ℕ) (hb : ∀ a, bitDepth (k a) ≤ b) :
    bitDepth (withBits bits k) ≤ bits.bitCount+b := by
  induction bits with
  | ret a => simpa [withBits,BitProgram.bitCount] using hb a
  | flip f ih =>
    simp only [withBits,bitDepth,BitProgram.bitCount,Bool.false_eq_true,if_false,if_true]
    rw [Nat.add_assoc,← max_add_add_right]
    exact Nat.add_le_add_left (max_le_max (ih 0) (ih 1)) 1

/-- The increasing rejection limit costs at most a quadratic in the
cumulative range size, on every tape and every answer branch. -/
theorem compiled_bits (p : FiniteProgram G α) (rescue : Program G α) (t : ℕ) :
    bitDepth (compile rescue p t) ≤ work p*(t+work p)+bitDepth rescue := by
  induction p generalizing t with
  | done => simp [compile,work,bitDepth]
  | ask e k ih =>
    rw [compile,bitDepth]
    apply max_le
    · exact (ih false t).trans (by dsimp only [work]; gcongr <;> exact le_max_left ..)
    · exact (ih true t).trans (by dsimp only [work]; gcongr <;> exact le_max_right ..)
  | draw d hd k ih =>
    let w := univ.sup fun x => work (k x)
    have hx (x : Fin d) : work (k x) ≤ w := le_sup (f := fun i => work (k i)) (mem_univ x)
    rw [compile]
    apply (bits_withBits _ _ (w*(t+1+w)+bitDepth rescue) ?_).trans
    · change _ ≤ (d+w)*(t+(d+w))+bitDepth rescue
      have hs := (boundedUniformProgram_bits d t).trans (Nat.mul_le_mul_left t (rejectionBits_le d))
      have hw : w*(t+1+w) ≤ w*(t+d+w) := Nat.mul_le_mul_left _ (by omega)
      nlinarith only [hs,hw,Nat.zero_le (d*w),Nat.zero_le (d*d)]
    · intro a; cases a with
      | none => exact Nat.le_add_left .. 
      | some x => exact (ih x _).trans (by gcongr <;> exact hx x)

end OptimalSorting.DrawWork
