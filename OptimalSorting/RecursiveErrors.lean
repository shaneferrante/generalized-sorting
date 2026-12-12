import OptimalSorting.RecursiveProgram

namespace OptimalSorting.RecursiveProgram
open Finset Model FiniteProgram Dense Real
variable {n : ℕ} {G : Graph n} {E : Type} [DecidableEq E]

def countErrors (bad : E → Bool) (F : Finset E) : ℝ := (F.filter fun e => bad e).card

omit [DecidableEq E] in
theorem count_mono (bad : E → Bool) {F U : Finset E} (hu : U ⊆ F) : countErrors bad U ≤ countErrors bad F :=
  Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hu))

def firstInput (p : FiniteProgram G (Finset E)) (node : Node G E) (i : ℕ) :=
  p.bind fun F => (node i F).map (fun J => F \ J)

def secondInput (p : FiniteProgram G (Finset E)) (node : Node G E) (r : ℕ) :=
  (firstInput p node (r+1)).bind fun U => (visit node r U).map Subtype.val

noncomputable def committed (h : Hidden G) (p : FiniteProgram G (Finset E)) (node : Node G E)
    (bad : E → Bool) (r : ℕ) :=
  mean h p (fun F => mean h (visit node r F) (fun Y => countErrors bad (F \ Y.val)))

theorem split_count (bad : E → Bool) (F J : Finset E) (A : Result (F \ J)) (B : Result A.val) :
    countErrors bad (F \ ((F ∩ J) ∪ B.val)) =
      countErrors bad ((F \ J) \ A.val) + countErrors bad (A.val \ B.val) := by
  let U := F \ J
  have he : F \ ((F ∩ J) ∪ B.val) = (U \ A.val) ∪ (A.val \ B.val) := by
    ext x
    have ha : x ∈ A.val → x ∈ U := fun hx => A.property hx
    have hb : x ∈ B.val → x ∈ A.val := fun hx => B.property hx
    simp only [U,mem_sdiff] at ha
    simp only [U,mem_sdiff,mem_inter,mem_union]; tauto
  have hd : Disjoint (U \ A.val) (A.val \ B.val) := disjoint_left.mpr (fun x hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1)
  unfold countErrors; rw [he,filter_union,card_union_of_disjoint (hd.mono (filter_subset ..) (filter_subset ..)),Nat.cast_add]

theorem split_committed (h : Hidden G) (p : FiniteProgram G (Finset E)) (node : Node G E) (bad : E → Bool) (r : ℕ) :
    committed h p node bad (r+1) = committed h (firstInput p node (r+1)) node bad r +
      committed h (secondInput p node r) node bad r := by
  simp only [committed,secondInput,firstInput,visit,mean_bind,mean_map,split_count,mean_add,mean_const]

theorem second_errors_le (h : Hidden G) (p : FiniteProgram G (Finset E)) (node : Node G E)
    (r : ℕ) (bad : E → Bool) : mean h (secondInput p node r) (countErrors bad) ≤
      mean h (firstInput p node (r+1)) (countErrors bad) := by
  rw [secondInput,mean_bind]
  apply eval_mono
  intro U; rw [mean_map]
  exact (eval_mono h 0 _ _ (fun A : Result U => count_mono bad A.property) _).trans_eq (mean_const ..)

/-- Conditional Equation (13) integrates over an arbitrary entry history via
Jensen. The history may already contain both ancestor searches and child calls. -/
theorem first_errors_le (h : Hidden G) (p : FiniteProgram G (Finset E)) (node : Node G E)
    (r : ℕ) (bad : E → Bool) (c b v : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (hv : 0 ≤ v)
    (hp : mean h p (countErrors bad) ≤ v)
    (hnode : ∀ F, mean h (node (r+1) F) (fun J => countErrors bad (F \ J)) ≤ c*log (2+countErrors bad F/b)) :
    mean h (firstInput p node (r+1)) (countErrors bad) ≤ c*log (2+v/b) := by
  let X := fun F => 2+countErrors bad F/b
  have hx (F) : 0 < X F := by dsimp [X,countErrors]; positivity
  have hv' : 0 < 2+v/b := by positivity
  have hx' : mean h p X ≤ 2+v/b := by
    have he : X = fun F => 2+(1/b)*countErrors bad F := by funext; dsimp only [X]; ring
    rw [he,mean_add,mean_const,mean_scale,one_div_mul_eq_div]
    exact add_le_add_left (div_le_div_of_nonneg_right hp hb.le) _
  have hj := mean_log h p X hx _ hv' hx'
  have hh := eval_mono h 0 _ _ hnode p
  change mean h p _ ≤ mean h p (fun F => c*log (X F)) at hh
  rw [mean_scale] at hh
  simpa only [firstInput,mean_bind,mean_map] using hh.trans (mul_le_mul_of_nonneg_left hj hc)

theorem subtree_mistakes (h : Hidden G) (node : Node G E) (bad : E → Bool) (c A : ℝ)
    (hn : 0 < (n:ℝ)) (hc : 0 ≤ c) (hA : 2 ≤ A) (hAc : 9*c ≤ A)
    (H : ℕ) (hnode : ∀ i < H, ∀ F, mean h (node (i+1) F) (fun J => countErrors bad (F \ J)) ≤
      c*n*Q (i+1)*log (2+countErrors bad F/(n*Q (i+1):ℝ)))
    (r : ℕ) (p : FiniteProgram G (Finset E))
    (hp : mean h p (countErrors bad) ≤ A^2*n*(Q r:ℝ)^6) (hr : r ≤ H) :
    committed h p node bad r ≤ 64*A^2*n*(B r) := by
  induction r generalizing p with
  | zero =>
    simpa [committed,visit,mean,eval,Q,B,show (2:ℝ)^6=64 by norm_num,mul_comm,mul_left_comm,mul_assoc] using hp
  | succ r ih =>
    let q := (Q (r+1):ℝ)
    have hq : 1 ≤ q := by dsimp only [q]; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ Q (r+1))
    have hqp : 0 < q := by linarith
    have hl := first_errors_le h p node r bad (c*n*q) (n*q) (A^2*n*q^6) (by positivity) (by positivity)
      (by positivity) hp (hnode r (by omega))
    have he : A^2*n*q^6/(n*q) = A^2*q^5 := by field_simp
    rw [he] at hl
    have hstep := Refinement.log_step hc hA hAc hq
    have h₁ := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ (n:ℝ)*q)
    have hs : q^3 = (Q r:ℝ)^6 := by simp [q,Q_succ]; ring
    have hchild : mean h (firstInput p node (r+1)) (countErrors bad) ≤ A^2*n*(Q r:ℝ)^6 := by
      rw [← hs]; nlinarith only [hl,h₁]
    rw [split_committed]
    exact (add_le_add (ih _ hchild (by omega)) (ih _ ((second_errors_le ..).trans hchild) (by omega))).trans_eq (by simp [B,pow_succ]; ring)

theorem root_mistakes (h : Hidden G) (node : Node G E) (bad : E → Bool) (c A : ℝ)
    (hn : 0 < (n:ℝ)) (hc : 0 ≤ c) (hA : 2 ≤ A) (hAc : 9*c ≤ A)
    (H : ℕ) (hnode : ∀ i < H, ∀ F, mean h (node (i+1) F) (fun J => countErrors bad (F \ J)) ≤
      c*n*Q (i+1)*log (2+countErrors bad F/(n*Q (i+1):ℝ)))
    (r : ℕ) (p : FiniteProgram G (Finset E)) (hp : mean h p (countErrors bad) ≤ (n:ℝ)^2)
    (hL : log (2+(n:ℝ)) ≤ (Q (r+1):ℝ)^2) (hr : r+1 ≤ H) :
    committed h p node bad (r+1) ≤ 64*A^2*n*(B (r+1)) := by
  let q := (Q (r+1):ℝ)
  have hq : 1 ≤ q := by dsimp only [q]; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ Q (r+1))
  have hqp : 0 < q := by linarith
  have hl := first_errors_le h p node r bad (c*n*q) (n*q) ((n:ℝ)^2) (by positivity) (by positivity) (by positivity) hp (hnode r (by omega))
  have hdiv : (n:ℝ)^2/(n*q) ≤ n := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg (n:ℝ))])
  have hh := mul_le_mul_of_nonneg_left ((log_le_log (by positivity : 0 < 2+(n:ℝ)^2/(n*q)) (add_le_add_left hdiv 2)).trans hL)
    (by positivity : 0 ≤ c*(n:ℝ)*q)
  have hs : q^3 = (Q r:ℝ)^6 := by simp [q,Q_succ]; ring
  have hchild : mean h (firstInput p node (r+1)) (countErrors bad) ≤ A^2*n*(Q r:ℝ)^6 := by
    rw [← hs]; have hA' : c ≤ A^2 := by nlinarith [sq_nonneg (A-1)]
    have hm := mul_le_mul_of_nonneg_right hA' (by positivity : 0 ≤ (n:ℝ)*q^3)
    change _ ≤ c*n*q*q^2 at hh
    nlinarith only [hl,hh,hm]
  rw [split_committed]
  exact (add_le_add (subtree_mistakes h node bad c A hn hc hA hAc H hnode r _ hchild (by omega))
    (subtree_mistakes h node bad c A hn hc hA hAc H hnode r _ ((second_errors_le ..).trans hchild) (by omega))).trans_eq (by simp [B,pow_succ]; ring)

end OptimalSorting.RecursiveProgram
