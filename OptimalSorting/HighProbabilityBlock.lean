import OptimalSorting.HighProbabilityTree

namespace OptimalSorting.HighProbability
open Model FiniteProgram Finset Partial PairParameters Phases Dense DenseNode RecursiveProgram DenseBlock
variable {n : ℕ} {G : Graph n}

def preliminaryCut (n : ℕ) := denseThreshold*(L n)^6
def seedFactor : ℕ := (32*512^2*28)*16^2
def volumeFactor : ℕ := 16*(16384+8192+seedFactor+(1+seedFactor)*inheritedFactor+1)
def blockFactor : ℕ := 4*(denseThreshold + 2*volumeFactor)
def blockCut (n : ℕ) := blockFactor*(L n)^9

theorem block_slack (n b q f : ℕ) (hn : 2 ≤ n) (hb : b ≤ L n) (hq : q ≤ L n)
    (big : n*blockCut n ≤ f) :
    4*q*(n*preliminaryCut n + 2*b*extraVolume n q) ≤ f := by
  let l := L n
  have lp := two_le_L hn
  have grow (i j : ℕ) (le : i ≤ j) : l^i ≤ l^j := Nat.pow_le_pow_right (by dsimp [l]; omega) le
  have qs : q ≤ l^7 := hq.trans (Nat.le_pow (by decide : 0<7))
  have se : seedDraws n (nodeScale n) = seedFactor*l^5 := by dsimp [seedDraws,nodeScale,seedFactor,l]; ring
  have cu : nodeCutoff n ≤ (8192+seedFactor)*l^5 := by
    dsimp only [nodeCutoff,nodeScale] at *
    rw [se]
    have z := Nat.mul_le_mul_left 8192 (grow 2 5 (by decide))
    change 512*(16*l^2)+_ ≤ _
    nlinarith only [z]
  have inh : inheritedCap n = inheritedFactor*n*l^2 := rfl
  have one : 1 ≤ n*l^7 := Nat.mul_pos (by omega) (pow_pos (by dsimp [l]; omega) _)
  have plus : 1+seedDraws n (nodeScale n) ≤ (1+seedFactor)*l^5 := by
    rw [se,add_mul,one_mul]
    exact Nat.add_le_add_right (one_le_pow₀ (by dsimp [l]; omega : 1 ≤ l)) _
  have v : extraVolume n q ≤ volumeFactor*n*l^7 := calc
    extraVolume n q ≤ 16*(1024*n*(16*l^7) + n*((8192+seedFactor)*l^7) + ((1+seedFactor)*l^5)*(inheritedFactor*n*l^2) + n*l^7) := by
      unfold extraVolume
      have c7 := cu.trans (Nat.mul_le_mul_left _ (grow 5 7 (by decide)))
      have left := Nat.add_le_add (Nat.mul_le_mul_left (1024*n) (Nat.mul_le_mul_left 16 qs)) (Nat.mul_le_mul_left n c7)
      exact Nat.mul_le_mul_left 16 (Nat.add_le_add (Nat.add_le_add left (Nat.mul_le_mul plus inh.le)) one)
    _ = _ := by unfold volumeFactor; ring
  apply le_trans _ big
  calc
    _ ≤ 4*l*(n*(denseThreshold*l^8) + 2*l*(volumeFactor*n*l^7)) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 hq) (Nat.add_le_add (Nat.mul_le_mul_left n
        (Nat.mul_le_mul_left _ (grow 6 8 (by decide)))) (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb) v))
    _ = _ := by unfold blockCut blockFactor; dsimp [l]; ring

def chain (k : ℕ) (p : Prediction G) : PredictPlan G (Prediction G) :=
  match k with
  | 0 => .done p
  | j+1 =>
    if preliminaryCut n ≤ p.pending.card ⌈/⌉ n then
      (runCall (validated p.pending (preliminary p.pending) (preliminaryBudget n) (preliminaryAllowance n))).bind
        (fun z => chain j (Preparation.merge p z))
    else .done p

theorem chain_capped (k : ℕ) (p : Prediction G) : RetryPlan.Capped (callFactor*n) (chain k p) := by
  induction k generalizing p with
  | zero => trivial
  | succ k ih =>
    rw [chain]; split
    · exact RetryPlan.capped_bind _ _ _ (call_capped _) (fun _ => ih _)
    · trivial

def chainPost (h : Hidden G) (F : Finset (Edge G)) (p : Prediction G) (k : ℕ) (z : Prediction G) : Prop :=
  z.pending ⊆ F ∧ (z.pending.card:ℝ) ≤ (p.pending.card:ℝ)*(7/8:ℝ)^k + n*preliminaryCut n ∧
    mistakes h F z ≤ mistakes h F p + k*preliminaryAllowance n

theorem chain_valid (h : Hidden G) (F : Finset (Edge G)) (hn : 2 ≤ n) (k : ℕ) (p : Prediction G)
    (sub : p.pending ⊆ F) : RetryPlan.Valid h (rare n) (chainPost h F p k) k (chain k p) := by
  induction k generalizing p with
  | zero => apply RetryPlan.Valid.done; simp [chainPost,sub]; positivity
  | succ k ih =>
    rw [chain]
    split
    next high =>
      rw [show k+1 = 1+(k+0) by omega]
      apply RetryPlan.valid_bind (preliminary_call h p.pending hn high) _ _ (fun z hz => ?_)
      let m := Preparation.merge p z
      have ms : m.pending ⊆ F := inter_subset_right.trans sub
      have mv : (m.pending.card:ℝ) ≤ (p.pending.card:ℝ)*(7/8:ℝ) := by
        have hv : (8:ℝ)*z.pending.card ≤ 7*p.pending.card := by exact_mod_cast hz.2.1
        have le : (m.pending.card:ℝ) ≤ z.pending.card := by exact_mod_cast card_le_card (inter_subset_left : m.pending ⊆ z.pending)
        linarith
      have me := Preparation.merge_errors h F p z sub
      have recur := ih m ms
      have convertPost : ∀ x, chainPost h F m k x → chainPost h F p (1+(k+0)) x := by
        rintro x ⟨xs,xv,xe⟩
        refine ⟨xs,?_,?_⟩
        · have v := mul_le_mul_of_nonneg_right mv (show 0 ≤ (7/8:ℝ)^k by positivity)
          simp only [Nat.add_zero,pow_add,pow_one]
          linarith only [xv,v,show (p.pending.card:ℝ)*(7/8)*(7/8:ℝ)^k =
            (p.pending.card:ℝ)*((7/8)*(7/8:ℝ)^k) by ring]
        · change mistakes h F m = _ at me
          have zbound := hz.2.2
          rw [Nat.add_zero,add_mul,one_mul]
          omega
      exact RetryPlan.valid_mono recur convertPost
    next low =>
      apply RetryPlan.Valid.done
      have cap := (density_bounds p.pending (by omega)).1
      have v : p.pending.card ≤ n*preliminaryCut n := cap.trans (Nat.mul_le_mul_left n (Nat.le_of_not_ge low))
      refine ⟨sub,?_,by omega⟩
      exact (by exact_mod_cast v : (p.pending.card:ℝ) ≤ n*preliminaryCut n).trans (le_add_of_nonneg_left (by positivity))

def denseBlockPlan (F : Finset (Edge G)) (r ρ : ℕ) : PredictPlan G (Prediction G) :=
  (chain (16*B r) ⟨F,fun _ => false⟩).bind fun p =>
    (refinePlan p.direction ρ r (F\p.pending)).bind fun Y =>
      .done ⟨(p.pending ∩ F) ∪ Y.val,p.direction⟩

theorem denseBlock_capped (F : Finset (Edge G)) (r ρ : ℕ) :
    RetryPlan.Capped (callFactor*n) (denseBlockPlan F r ρ) := by
  apply RetryPlan.capped_bind _ _ _ (chain_capped ..) (fun p => ?_)
  exact RetryPlan.capped_bind _ _ _ (refine_capped ..) (fun _ => trivial)

def blockPost (h : Hidden G) (F : Finset (Edge G)) (r ρ : ℕ) (z : Prediction G) : Prop :=
  z.pending ⊆ F ∧ Q r*z.pending.card ≤ F.card ∧ mistakes h F z ≤ B r*allowedErrors n ρ 2

private theorem chain_fraction (r : ℕ) (hb : 2 ≤ B r) :
    (7/8:ℝ)^(16*B r) ≤ 1/(4*(Q r:ℝ)) := by
  have f := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (7/8)^16)
    (by norm_num : (7/8:ℝ)^16 ≤ 1/4) (B r)
  rw [← pow_mul] at f
  apply f.trans
  rw [one_div_pow]
  have qp : 0 < Q r := Nat.two_pow_pos _
  apply one_div_le_one_div_of_le (by positivity)
  have q4 : 4 ≤ Q r := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have z : 4*Q r ≤ 4^(B r) := by
    calc
      _ ≤ Q r*Q r := Nat.mul_le_mul_right _ q4
      _ = (2*2)^(B r) := (mul_pow ..).symm
      _ = _ := rfl
  exact_mod_cast z

theorem block_valid (h : Hidden G) (F : Finset (Edge G)) (j : ℕ) (hn : 2 ≤ n)
    (hl : 4 ≤ L n) (big : n*blockCut n ≤ F.card) (frac : 2^j*F.card ≤ n^2) :
    let r := blockDepth (L n) j
    let ρ := leafAllowance (L n) j
    RetryPlan.Valid h (rare n) (blockPost h F r ρ) (17*B r) (denseBlockPlan F r ρ) := by
  let l := L n
  let r := blockDepth l j
  let ρ := leafAllowance l j
  let q := Q r
  let b := B r
  obtain ⟨b2,bj,bl,q4,ql,ls⟩ := block_schedule (j := j) hl
  change l ≤ ρ*q^2 at ls
  have ρp : 1 ≤ ρ := by
    by_contra! small
    rw [show ρ=0 by omega,Nat.zero_mul] at ls
    change L n ≤ 0 at ls; omega
  have bq : b ≤ q := Nat.lt_two_pow_self.le
  have qpos : 0<q := Nat.two_pow_pos _
  let p0 : Prediction G := ⟨F,fun _ => false⟩
  have emptyErr : mistakes h F p0 = 0 := by simp [mistakes,p0]
  have chainCert := chain_valid h F hn (16*b) p0 (Subset.refl _)
  have needed : 16*b + (b-1+0) ≤ 17*b := by omega
  have eq : 17*b = (16*b+(b-1+0)) + (17*b-(16*b+(b-1+0))) := by omega
  change RetryPlan.Valid h (rare n) (blockPost h F r ρ) (17*b) (denseBlockPlan F r ρ)
  rw [eq]
  apply RetryPlan.valid_weaken
  unfold denseBlockPlan
  apply RetryPlan.valid_bind chainCert _ _ (fun p hp => ?_)
  let U := F \ p.pending
  let W := (wrong h p.direction U).card
  have chainE := hp.2.2
  rw [emptyErr,zero_add] at chainE
  change W ≤ 16*b*preliminaryAllowance n at chainE
  have inherited : W ≤ inheritedCap n := by
    apply chainE.trans
    have hB := Nat.mul_le_mul_right (preliminaryAllowance n) (Nat.mul_le_mul_left 16 bl)
    apply hB.trans
    dsimp only [inheritedCap,inheritedFactor,preliminaryAllowance]; nlinarith only [show 0 ≤ n*(L n)^2 by positivity]
  have root : W ≤ allowedErrors n ρ q := by
    apply chainE.trans
    have bb := Nat.mul_le_mul bq ls
    have growth : q*q^2 ≤ q^6 := (show q*q^2=q^3 by ring).le.trans (Nat.pow_le_pow_right qpos (by decide : 3 ≤ 6))
    have z : b*l ≤ ρ*q^6 := bb.trans ((show q*(ρ*q^2) = ρ*(q*q^2) by ring).le.trans (Nat.mul_le_mul_left ρ growth))
    calc
      16*b*preliminaryAllowance n = (16*128*720001)*n*(b*l) := by unfold preliminaryAllowance; dsimp only [l]; ring
      _ ≤ errorScale^2*n*(ρ*q^6) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 16*128*720001 ≤ errorScale^2)) z
      _ = _ := by unfold allowedErrors; ring
  have aff : U.card*l ≤ n*(n*ρ) := calc
    _ ≤ F.card*l := Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
    _ = l*F.card := Nat.mul_comm ..
    _ ≤ n^2*ρ := affordable_leaf frac
    _ = _ := by ring
  have tree := tree_valid h p.direction ρ r r U hn ρp ql le_rfl inherited root aff
  apply RetryPlan.valid_bind tree _ _ (fun Y hy => ?_)
  apply RetryPlan.Valid.done
  let z : Prediction G := ⟨(p.pending ∩ F) ∪ Y.val,p.direction⟩
  change blockPost h F r ρ z
  refine ⟨union_subset inter_subset_right (Y.property.trans sdiff_subset),?_,?_⟩
  · have fracPrep := mul_le_mul_of_nonneg_left (chain_fraction r b2) (by positivity : 0 ≤ (F.card:ℝ))
    have prep := hp.2.1
    change (p.pending.card:ℝ) ≤ F.card*(7/8:ℝ)^(16*b) + n*preliminaryCut n at prep
    have treeV := hy.1
    change (Y.val.card:ℝ) ≤ U.card/(2*(q:ℝ))+(2*(b:ℝ)-1)*extraVolume n q at treeV
    have sl := block_slack n b q F.card hn bl ql big
    have slR : 4*(q:ℝ)*(n*preliminaryCut n+2*b*extraVolume n q) ≤ F.card := by exact_mod_cast sl
    have extra : (n:ℝ)*preliminaryCut n+2*b*extraVolume n q ≤ F.card/(4*(q:ℝ)) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith only [slR])
    have uf : (U.card:ℝ)/(2*(q:ℝ)) ≤ F.card/(2*(q:ℝ)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (sdiff_subset : U ⊆ F)) (by positivity)
    have zc : (z.pending.card:ℝ) ≤ (p.pending.card:ℝ)+Y.val.card := by
      exact_mod_cast (card_union_le ..).trans (Nat.add_le_add_right (card_le_card inter_subset_left) _)
    have target : (z.pending.card:ℝ) ≤ F.card/(q:ℝ) := by
      change F.card*(7/8:ℝ)^(16*b) ≤ F.card*(1/(4*(q:ℝ))) at fracPrep
      have eq : (F.card:ℝ)/(q:ℝ) = F.card*(1/(4*(q:ℝ)))+F.card/(2*(q:ℝ))+F.card/(4*(q:ℝ)) := by ring
      linarith only [fracPrep,prep,treeV,extra,uf,zc,eq,Nat.cast_nonneg (α := ℝ) (extraVolume n q)]
    have zz := (le_div_iff₀ (by exact_mod_cast qpos : 0 < (q:ℝ))).mp target
    rw [mul_comm] at zz
    exact_mod_cast zz
  · have eq : F \ z.pending = U \ Y.val := by ext e; simp only [z,U,mem_sdiff,mem_union,mem_inter]; tauto
    simpa only [mistakes,eq,z,wrong] using hy.2

end OptimalSorting.HighProbability
