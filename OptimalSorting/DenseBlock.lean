import OptimalSorting.DenseNode
import OptimalSorting.RecursiveErrors

namespace OptimalSorting.DenseBlock
open Finset Model FiniteProgram Dense Partial Phases PairParameters RecursiveProgram DenseNode Preparation Real
variable {n : ℕ} {G : Graph n}

def node (pred : Edge G → Bool) (cut M : ℕ) : Node G (Edge G) :=
  fun i => nodeFilter pred cut (Q i) M

def refine (pred : Edge G → Bool) (cut M r : ℕ) (F : Finset (Edge G)) :=
  (visit (node pred cut M) r F).map Subtype.val

def commit (F : Finset (Edge G)) (cut M r : ℕ) (p : Prediction G) : FiniteProgram G (Prediction G) :=
  (refine p.direction cut M r (F \ p.pending)).map (fun Y => ⟨(p.pending ∩ F) ∪ Y,p.direction⟩)

def block (F : Finset (Edge G)) (cut M r : ℕ) : FiniteProgram G (Prediction G) :=
  (prepare F cut (B r)).bind (commit F cut M r)

theorem refine_subset (pred : Edge G → Bool) (cut M r : ℕ) (F : Finset (Edge G)) :
    Ensures (· ⊆ F) (refine pred cut M r F) := by
  apply (ensures_bind ..).mpr
  exact ensures_of_all _ (fun v => v.property)

theorem block_subset (F : Finset (Edge G)) (cut M r : ℕ) :
    Ensures (fun p => p.pending ⊆ F) (block F cut M r) := by
  apply (ensures_bind ..).mpr
  apply ensures_of_all
  intro p; apply (ensures_bind ..).mpr
  exact ensures_mono _ (refine_subset p.direction cut M r (F \ p.pending))
    (fun Y hy => union_subset inter_subset_right (hy.trans sdiff_subset))

def errorConstant : ℕ := (9*180004+2)
def leafConstant : ℕ := 64*errorConstant^2

theorem scale_mono {i r : ℕ} (hi : i ≤ r) : Q i ≤ Q r :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hi)

theorem refine_bounds (h : Hidden G) (pred : Edge G → Bool) (F : Finset (Edge G)) (cut M r : ℕ)
    (hn : 2 ≤ n) (hr : 0 < r) (hM : Q r ≤ M) (hcut : 512*M ≤ cut) (hl : seedDraws n M ≤ cut)
    (hlog : log (2+(n:ℝ)) ≤ (Q r:ℝ)^2) :
    let p := refine pred cut M r F
    let W := (wrong h pred F).card
    let b := B r
    let q := Q r
    let l := seedDraws n M
    cost h p ≤ (b-1:ℝ)*(20*n+(8+2*sparseMaskConstant:ℝ)*(W/(M:ℝ))) ∧
    mean h p (fun Y => (Y.card:ℝ)) ≤ F.card/(2*q:ℝ)+(2*b-1:ℝ)*(1024*n*q+n*cut+(1+l:ℝ)*W+1) ∧
    mean h p (fun Y => ((wrong h pred (F \ Y)).card:ℝ)) ≤ leafConstant*(n:ℝ)*b := by
  let W := (wrong h pred F).card
  let step := node pred cut M
  let S := 1024*(n:ℝ)*Q r+n*cut+(1+seedDraws n M:ℝ)*W+1
  have hpos (i : ℕ) : 0 < Q i := Nat.two_pow_pos _
  have hlocal (i : ℕ) (hi : i < r) (U : Finset (Edge G)) :=
    node_bounds h pred U cut (Q (i+1)) M hn (hpos _) ((scale_mono (Nat.succ_le_of_lt hi)).trans hM) hcut hl
  have herr (U : Finset (Edge G)) (hu : U ⊆ F) : ((wrong h pred U).card:ℝ) ≤ W :=
    Nat.cast_le.mpr (card_le_card (wrong_mono _ _ hu))
  constructor
  · rw [refine,cost_map]
    apply query_bound h step F _ r _ r F (Subset.refl _) le_rfl
    intro i hi U hu
    apply (hlocal i hi U).1.trans
    gcongr
    exact wrong_mono _ _ hu
  constructor
  · rw [refine,mean_map]
    apply cardinal_bound h step F S (by dsimp [S]; positivity) r _ r F (Subset.refl _) le_rfl
    intro i hi U hu
    apply (hlocal i hi U).2.1.trans
    dsimp only [S]; gcongr
    · exact scale_mono (Nat.succ_le_of_lt hi)
    · exact_mod_cast herr U hu
  · let bad := fun e : Edge G => decide (h.answer e ≠ pred e)
    have he (U : Finset (Edge G)) : countErrors bad U = ((wrong h pred U).card:ℝ) := by simp [countErrors,bad,wrong]
    have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hnode (i : ℕ) (hi : i < r) (U : Finset (Edge G)) :
        mean h (step (i+1) U) (fun J => countErrors bad (U \ J)) ≤
          180004*n*Q (i+1)*log (2+countErrors bad U/(n*Q (i+1):ℝ)) := by
      simp_rw [he]
      apply (hlocal i hi U).2.2.trans
      let z := log (2+(wrong h pred U).card/(n*Q (i+1):ℝ))
      have hx : 0 ≤ (wrong h pred U).card/(n*Q (i+1):ℝ) := by positivity
      have hm : log 2 ≤ z := log_le_log (by norm_num) (by linarith only [hx])
      have hz : (1/2:ℝ) ≤ z := by linarith [Real.log_two_gt_d9]
      have hN : (1:ℝ) ≤ n*Q (i+1) := by exact_mod_cast Nat.mul_pos (show 0 < n by omega) (hpos (i+1))
      have hh := mul_le_mul hN hz (by norm_num) (by positivity : 0 ≤ (n:ℝ)*Q (i+1))
      change 1+180000*n*Q (i+1)*z ≤ 180004*n*Q (i+1)*z
      linarith only [hh]
    have hf : (wrong h pred F).card ≤ n^2 := (card_le_card (filter_subset ..)).trans (edge_count F)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    have hh := root_mistakes h step bad 180004 errorConstant hnR (by norm_num)
      (by norm_num [errorConstant]) (by norm_num [errorConstant]) (k+1) hnode k (.done F)
      (by change countErrors bad F ≤ (n:ℝ)^2; rw [he]; exact_mod_cast hf) hlog le_rfl
    rw [refine,mean_map]
    change mean h (visit step (k+1) F) (fun Y => countErrors bad (F \ Y.val)) ≤ _ at hh
    simp_rw [he] at hh
    exact hh.trans_eq (by unfold leafConstant; push_cast; ring)

end OptimalSorting.DenseBlock
