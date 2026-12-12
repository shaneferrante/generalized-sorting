import OptimalSorting.HighProbabilityBlock

namespace OptimalSorting.HighProbability
open Model FiniteProgram Finset Partial PairParameters Phases Dense DenseNode DenseBlock
variable {n : ℕ} {G : Graph n}

/-- A public schedule. Each block earns its dyadic size reduction before
the next block starts; early stopping skips the remaining block sizes. -/
def sizes (l j : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 =>
    if j < 2*l then
      let b := B (blockDepth l j)
      b :: sizes l (j+b) k
    else []

theorem sizes_schedule (l j k : ℕ) (hl : 4 ≤ l) (hmax : j ≤ 3*l) (cover : 2*l ≤ j+k) :
    let bs := sizes l j k
    legalBlocks j bs ∧ 2*l ≤ j+bs.sum ∧ j+bs.sum ≤ 3*l := by
  induction k generalizing j with
  | zero => simpa [sizes,legalBlocks] using And.intro cover hmax
  | succ k ih =>
    rw [sizes]
    split
    next small =>
      obtain ⟨hb,hj,hbl,_,_,_⟩ := block_schedule (j := j) hl
      let b := B (blockDepth l j)
      have rest := ih (j+b) (by dsimp only [b]; omega) (by dsimp only [b]; omega)
      dsimp only
      refine ⟨⟨by omega,hj,rest.1⟩,?_,?_⟩
      · simpa [Nat.add_assoc,b] using rest.2.1
      · simpa [Nat.add_assoc,b] using rest.2.2
    next large => simp [legalBlocks]; omega

def densePhasePlan (j : ℕ) : ℕ → Prediction G → PredictPlan G (Prediction G)
  | 0, p => .done p
  | k+1, p =>
    if j < 2*L n ∧ n*blockCut n ≤ p.pending.card then
      let r := blockDepth (L n) j
      (denseBlockPlan p.pending r (leafAllowance (L n) j)).bind
        (fun z => densePhasePlan (j+B r) k (Preparation.merge p z))
    else .done p

theorem densePhase_capped (j k : ℕ) (p : Prediction G) :
    RetryPlan.Capped (callFactor*n) (densePhasePlan j k p) := by
  induction k generalizing j p with
  | zero => trivial
  | succ k ih =>
    rw [densePhasePlan]; split
    · exact RetryPlan.capped_bind _ _ _ (denseBlock_capped ..) (fun _ => ih ..)
    · trivial

def leafFactor := errorScale^2*2^6

def densePost (h : Hidden G) (F : Finset (Edge G)) (p : Prediction G) (j k : ℕ) (z : Prediction G) : Prop :=
  z.pending ⊆ F ∧ z.pending.card ≤ n*blockCut n ∧ mistakes h F z ≤ mistakes h F p+
    leafFactor*n*allowanceSum (L n) j (sizes (L n) j k)

private theorem exhausted (f j : ℕ) (frac : 2^j*f ≤ n^2) (full : 2*L n ≤ j) :
    f = 0 := by
  have v := Nat.le_pow_clog (by decide : 1<2) (n+2)
  change n+2 ≤ 2^(L n) at v
  have up : n^2 < 2^j := calc
    n^2 < (2^(L n))^2 := Nat.pow_lt_pow_left (by omega) (by decide)
    _ = 2^(2*L n) := by rw [← pow_mul,Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) full
  by_contra! hp
  have bad := (Nat.le_mul_of_pos_right (2^j) (Nat.pos_of_ne_zero hp)).trans frac
  omega

theorem densePhase_valid (h : Hidden G) (F : Finset (Edge G)) (hn : 2 ≤ n) (hl : 4 ≤ L n)
    (j k : ℕ) (p : Prediction G) (sub : p.pending ⊆ F) (frac : 2^j*p.pending.card ≤ n^2)
    (full : 2*L n ≤ j+k) :
    RetryPlan.Valid h (rare n) (densePost h F p j k) (17*(sizes (L n) j k).sum) (densePhasePlan j k p) := by
  induction k generalizing j p with
  | zero =>
    apply RetryPlan.Valid.done
    have empty := exhausted _ _ frac (by omega)
    simp [densePost,sizes,allowanceSum,sub,empty]
  | succ k ih =>
    rw [densePhasePlan]
    split
    next active =>
      let r := blockDepth (L n) j
      let b := B r
      let ρ := leafAllowance (L n) j
      have sizeEq : sizes (L n) j (k+1) = b::sizes (L n) (j+b) k := by simp [sizes,active.1,b,r]
      rw [sizeEq,List.sum_cons,Nat.mul_add]
      apply RetryPlan.valid_bind (block_valid h p.pending j hn hl active.2 frac) _ _ (fun z hz => ?_)
      let m := Preparation.merge p z
      have ms : m.pending ⊆ F := inter_subset_right.trans sub
      have shr : 2^(j+b)*m.pending.card ≤ n^2 := calc
        _ = 2^j*(Q r*m.pending.card) := by rw [pow_add]; dsimp only [Q,b]; ring
        _ ≤ 2^j*(Q r*z.pending.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_card inter_subset_left))
        _ ≤ 2^j*p.pending.card := Nat.mul_le_mul_left _ hz.2.1
        _ ≤ _ := frac
      have bpos : 1 ≤ b := Nat.one_le_two_pow
      have child := ih (j+b) m ms shr (by omega)
      apply RetryPlan.valid_mono child
      rintro x ⟨xs,xv,xe⟩
      refine ⟨xs,xv,?_⟩
      have before := Preparation.merge_errors h F p z sub
      change mistakes h F m = _ at before
      have here := hz.2.2
      have scale : B r*allowedErrors n ρ 2 = leafFactor*n*(b*ρ) := by unfold allowedErrors leafFactor; dsimp only [b]; ring
      rw [scale] at here
      change mistakes h F x ≤ mistakes h F p + leafFactor*n*allowanceSum (L n) j (sizes (L n) j (k+1))
      rw [sizeEq,allowanceSum,Nat.mul_add]
      change mistakes h p.pending z ≤ leafFactor*n*(b*leafAllowance (L n) j) at here
      omega
    next inactive =>
      apply RetryPlan.Valid.done
      refine ⟨sub,?_,Nat.le_add_right ..⟩
      by_cases hbig : n*blockCut n ≤ p.pending.card
      · have fullJ : 2*L n ≤ j := by omega
        rw [exhausted _ _ frac fullJ]; exact Nat.zero_le _
      · omega

def startPrediction (F : Finset (Edge G)) : Prediction G := ⟨F,fun _ => false⟩

/-- All dense blocks together take at most 51 L accepted calls and commit
at most 9 L times the per-vertex leaf constant. -/
theorem densePhase_from_public (h : Hidden G) (F : Finset (Edge G)) (hn : 2 ≤ n) (hl : 4 ≤ L n) :
    RetryPlan.Valid h (rare n) (fun z => z.pending ⊆ F ∧ z.pending.card ≤ n*blockCut n ∧
      mistakes h F z ≤ (9*leafFactor)*n*L n) (51*L n) (densePhasePlan 0 (2*L n) (startPrediction F)) := by
  let l := L n
  let bs := sizes l 0 (2*l)
  obtain ⟨legal,_,total⟩ := sizes_schedule l 0 (2*l) hl (by omega) (by omega)
  have sumB : bs.sum ≤ 3*l := by simpa only [Nat.zero_add] using total
  have cost : 17*bs.sum ≤ 51*l := by omega
  have errors := (block_allowance_sum l bs legal).trans (Nat.add_le_add_right sumB _)
  have d := densePhase_valid h F hn hl 0 (2*l) (startPrediction F) (Subset.refl _)
    (by simpa [startPrediction] using edge_count F) (by omega)
  have expanded := RetryPlan.valid_weaken d (51*l-17*bs.sum)
  change RetryPlan.Valid _ _ _ (17*bs.sum+(51*l-17*bs.sum)) _ at expanded
  rw [Nat.add_sub_of_le cost] at expanded
  apply RetryPlan.valid_mono expanded
  rintro z ⟨sub,small,err⟩
  refine ⟨sub,small,?_⟩
  have hz : mistakes h F (startPrediction F) = 0 := by simp [startPrediction,mistakes]
  rw [hz,zero_add] at err
  change mistakes h F z ≤ leafFactor*n*allowanceSum l 0 bs at err
  exact err.trans ((Nat.mul_le_mul_left _ errors).trans_eq (by dsimp only [l]; ring))

end OptimalSorting.HighProbability
