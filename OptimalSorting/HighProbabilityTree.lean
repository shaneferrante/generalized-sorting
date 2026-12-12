import OptimalSorting.HighProbabilityCalls

/-! The two children run in sequence and the second one receives exactly the
pending subset returned by the first. Its mistake allowance follows by
restriction of the validated bulk. -/
namespace OptimalSorting.HighProbability
open Model FiniteProgram Finset Partial PairParameters Phases Dense DenseNode RecursiveProgram
variable {n : ℕ} {G : Graph n}

def refinePlan (pred : Edge G → Bool) (ρ : ℕ) : (r : ℕ) → (F : Finset (Edge G)) → PredictPlan G (Result F)
  | 0, F => .done ⟨∅,empty_subset F⟩
  | r+1, F => (nodePlan F pred r ρ).bind fun z =>
    let U := F \ z.pending
    (refinePlan pred ρ r U).bind fun A =>
      (refinePlan pred ρ r A.val).bind fun B =>
        .done ⟨(F ∩ z.pending) ∪ B.val,union_subset inter_subset_left (B.property.trans (A.property.trans sdiff_subset))⟩

theorem refine_capped (pred : Edge G → Bool) (ρ r : ℕ) (F : Finset (Edge G)) :
    RetryPlan.Capped (callFactor*n) (refinePlan pred ρ r F) := by
  induction r generalizing F with
  | zero => trivial
  | succ r ih =>
    apply RetryPlan.capped_bind _ _ _ (call_capped _) (fun z => ?_)
    apply RetryPlan.capped_bind _ _ _ (ih _) (fun A => ?_)
    exact RetryPlan.capped_bind _ _ _ (ih _) (fun _ => trivial)

def treePost (h : Hidden G) (pred : Edge G → Bool) (ρ S r : ℕ) (F : Finset (Edge G)) (A : Result F) : Prop :=
  (A.val.card:ℝ) ≤ (F.card:ℝ)/(2*(Q r:ℝ))+(2*(B r:ℝ)-1)*S ∧
    (wrong h pred (F \ A.val)).card ≤ B r * allowedErrors n ρ 2

private theorem join_errors (h : Hidden G) (pred : Edge G → Bool) (F J : Finset (Edge G))
    (A : Result (F\J)) (B : Result A.val) :
    (wrong h pred (F \ ((F ∩ J) ∪ B.val))).card =
      (wrong h pred ((F\J) \ A.val)).card + (wrong h pred (A.val \ B.val)).card := by
  have hh := split_count (fun e => h.answer e != pred e) F J A B
  simpa [countErrors,wrong,← Nat.cast_add] using hh

private theorem join_volume (r f j u a b S : ℕ)
    (hj : (j:ℝ) ≤ (f:ℝ)/(4*(Q (r+1):ℝ))+S) (hu : u ≤ f)
    (ha : (a:ℝ) ≤ (u:ℝ)/(2*(Q r:ℝ))+(2*(B r:ℝ)-1)*S)
    (hb : (b:ℝ) ≤ (a:ℝ)/(2*(Q r:ℝ))+(2*(B r:ℝ)-1)*S) :
    (j:ℝ)+b ≤ (f:ℝ)/(2*(Q (r+1):ℝ))+(2*(B (r+1):ℝ)-1)*S := by
  let d := 1/(2*(Q r:ℝ))
  let e := (2*(B r:ℝ)-1)*S
  have qR : (1:ℝ) ≤ Q r := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ Q r)
  have dp : 0 ≤ d := by dsimp only [d]; positivity
  have dl : d ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have bR : (1:ℝ) ≤ B r := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ B r)
  have ep : 0 ≤ e := mul_nonneg (by linarith) (by positivity)
  have hd : d*d = 1/(4*(Q (r+1):ℝ)) := by dsimp [d]; rw [Q_succ,Nat.cast_mul]; ring
  have bh : (2*(B (r+1):ℝ)-1)*S = 2*e+S := by dsimp [e,B]; push_cast; ring
  have huR : (u:ℝ) ≤ f := by exact_mod_cast hu
  have a' : (a:ℝ) ≤ d*f+e := ha.trans (by dsimp only [d,e]; rw [one_div_mul_eq_div]; gcongr)
  have b' : (b:ℝ) ≤ d*(d*f+e)+e := hb.trans (by
    have z := mul_le_mul_of_nonneg_left a' dp
    change _ ≤ _+e
    exact add_le_add_right ((show (a:ℝ)/(2*(Q r:ℝ))=d*a by dsimp only [d]; ring).le.trans z) _)
  rw [mul_add,← mul_assoc,hd] at b'
  rw [bh]
  have eq : 1/(4*(Q (r+1):ℝ))*f = (f:ℝ)/(4*(Q (r+1):ℝ)) := by ring
  have two : (f:ℝ)/(2*(Q (r+1):ℝ)) = 2*((f:ℝ)/(4*(Q (r+1):ℝ))) := by ring
  linarith only [hj,b',eq,two,mul_le_of_le_one_left ep dl]

theorem tree_valid (h : Hidden G) (pred : Edge G → Bool) (ρ H r : ℕ)
    (F : Finset (Edge G)) (hn : 2 ≤ n) (hρ : 1 ≤ ρ) (hq : Q H ≤ L n) (hr : r ≤ H)
    (inherited : (wrong h pred F).card ≤ inheritedCap n)
    (entry : (wrong h pred F).card ≤ allowedErrors n ρ (Q r))
    (afford : F.card*L n ≤ n*(n*ρ)) :
    RetryPlan.Valid h (rare n) (treePost h pred ρ (extraVolume n (Q H)) r F)
      (B r-1) (refinePlan pred ρ r F) := by
  let S := extraVolume n (Q H)
  classical
  induction r generalizing F with
  | zero =>
    apply RetryPlan.Valid.done
    constructor
    · simp [Q,B]; positivity
    · simpa [B,Q] using entry
  | succ r ih =>
    let q := Q (r+1)
    have small := DenseBlock.scale_mono hr
    have localValid := node_call h F pred r ρ hn hρ (small.trans hq) inherited entry afford
    have positive : 1 ≤ B r := Nat.one_le_two_pow
    have levels : B (r+1)-1 = 1+((B r-1)+((B r-1)+0)) := by
      change 2^(r+1)-1 = 1+((2^r-1)+((2^r-1)+0))
      rw [pow_succ]; change 1 ≤ 2^r at positive; omega
    rw [levels,refinePlan]
    apply RetryPlan.valid_bind localValid _ _ (fun z hz => ?_)
    let J := z.pending
    let U := F\J
    have hu : U ⊆ F := sdiff_subset
    have wu (X : Finset (Edge G)) (sub : X ⊆ U) := card_le_card (wrong_mono h pred sub)
    have childValid (X : Finset (Edge G)) (sub : X ⊆ U) :=
      ih X (by omega) ((card_le_card (wrong_mono h pred (sub.trans hu))).trans inherited)
        ((wu X sub).trans hz.2) ((Nat.mul_le_mul_right _ (card_le_card (sub.trans hu))).trans afford)
    apply RetryPlan.valid_bind (childValid U (Subset.refl _)) _ _ (fun A ha => ?_)
    apply RetryPlan.valid_bind (childValid A.val A.property) _ _ (fun C hc => ?_)
    apply RetryPlan.Valid.done
    constructor
    · have hj := hz.1
      change J.card ≤ F.card/(4*q) + extraVolume n q at hj
      have qpos : 0 < q := Nat.two_pow_pos _
      have div : ((F.card/(4*q):ℕ):ℝ) ≤ (F.card:ℝ)/(4*(q:ℝ)) := (le_div_iff₀ (by positivity)).mpr
        (by exact_mod_cast Nat.div_mul_le_self F.card (4*q))
      have es : extraVolume n q ≤ S := by dsimp only [S,extraVolume]; gcongr
      have jf : (J.card:ℝ) ≤ (F.card:ℝ)/(4*(q:ℝ))+S :=
        (by exact_mod_cast hj : (J.card:ℝ) ≤ (F.card/(4*q):ℕ)+extraVolume n q).trans
          (add_le_add div (by exact_mod_cast es))
      have j := join_volume r F.card J.card U.card A.val.card C.val.card S jf (card_le_card hu) ha.1 hc.1
      apply le_trans _ j
      exact_mod_cast (card_union_le (F ∩ J) C.val).trans (Nat.add_le_add_right (card_le_card inter_subset_right) _)
    · rw [join_errors h pred F J A C]
      have z := Nat.add_le_add ha.2 hc.2
      exact z.trans_eq (by simp [B,pow_succ]; ring)

end OptimalSorting.HighProbability
