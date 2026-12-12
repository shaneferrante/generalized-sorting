import OptimalSorting.Preparation
import OptimalSorting.SparseLocal

namespace OptimalSorting.DenseNode
open Finset Model Incidences Incidences.Array FiniteProgram Partial PairParameters Phases Real
variable {n : ℕ} {G : Graph n}

def wrong (h : Hidden G) (pred : Edge G → Bool) (F : Finset (Edge G)) := F.filter (fun e => h.answer e ≠ pred e)

theorem wrong_mono (h : Hidden G) (pred : Edge G → Bool) {F U : Finset (Edge G)} (hu : U ⊆ F) :
    wrong h pred U ⊆ wrong h pred F := filter_subset_filter _ hu

theorem physical_count (h : Hidden G) (F : Finset (Edge G)) (pred : Edge G → Bool) (D q : ℕ) :
    let a := predictArray F pred D
    (a.allBad h a.allSlots (Subset.refl _) false q).card = (wrong h pred F).card := by
  let a := predictArray F pred D
  let W := a.allBad h a.allSlots (Subset.refl _) false q
  have hF : a.physicalSet a.allSlots = F := finish_failure F pred D
  have hh := a.physical_mistakes h a.allSlots (Subset.refl _) false q
  rw [hF] at hh
  exact (a.physicalSet_card W (a.eligible_subset h _ _ _ _ _ _)).symm.trans (congrArg card hh)

def hold (a : Incidences.Array G) (v : Option (Finset ℕ)) :=
  (finish a (restrictOutput (⟨a.allSlots,Subset.refl _⟩ : Restricted a.allSlots) v)).pending

theorem hold_card (a : Incidences.Array G) (v : Option (Finset ℕ)) :
    ((hold a v).card:ℝ) = (deferred a.allSlots v).card := by
  unfold hold
  rw [finished_volume]
  have hh := heldSize_restrict a.allSlots (⟨a.allSlots,Subset.refl _⟩ : Restricted a.allSlots) v
  change _ = (((a.allSlots \ a.allSlots).card:ℝ) + _) at hh
  simpa only [Finset.sdiff_self,Finset.bot_eq_empty,card_empty,Nat.cast_zero,zero_add,heldSize] using hh

theorem hold_errors (h : Hidden G) (F : Finset (Edge G)) (pred : Edge G → Bool) (D q : ℕ)
    (v : Option (Finset ℕ)) :
    let a := predictArray F pred D
    ((wrong h pred (F \ hold a v)).card:ℝ) = Incidences.Array.loss (a.allBad h a.allSlots (Subset.refl _) false q) v := by
  let a := predictArray F pred D
  let W := a.allBad h a.allSlots (Subset.refl _) false q
  let U : Restricted a.allSlots := ⟨a.allSlots,Subset.refl _⟩
  have hh := finished_errors F pred D h q (restrictOutput U v)
  have he : a.allSlots ∩ W = W := inter_eq_right.mpr (a.eligible_subset h _ _ _ _ _ _)
  exact hh.trans ((errors_restrict W U v).trans (congrArg (fun s => Incidences.Array.loss s v) he))

def activeFilter (F : Finset (Edge G)) (pred : Edge G → Bool) (D q M : ℕ) (hd : 0 < D) (hn : 0 < n) :=
  let a := predictArray F pred D
  let t := D/(128*q)
  let s := seedQuota D M
  let P := padding n D
  let hp : P.Nonempty := ⟨0,mem_range.mpr (by positivity)⟩
  (a.seededCall a.allSlots P (Subset.refl _) hp t s ((2*n) ⌈/⌉ (t+1))
    (maskDraws n D s) (2*n) (seedDraws n M) hd).map (hold a)

def nodeFilter (pred : Edge G → Bool) (cut q M : ℕ) (F : Finset (Edge G)) : FiniteProgram G (Finset (Edge G)) :=
  let D := F.card ⌈/⌉ n
  if ok : cut ≤ D ∧ 0 < D ∧ 0 < n then activeFilter F pred D q M ok.2.1 ok.2.2 else .done F

theorem node_subset (pred : Edge G → Bool) (cut q M : ℕ) (F : Finset (Edge G)) :
    Ensures (· ⊆ F) (nodeFilter pred cut q M F) := by
  unfold nodeFilter; dsimp only; split
  · apply (ensures_bind ..).mpr
    apply ensures_of_all
    exact fun v => finish_subset F _ _ _
  · exact Subset.refl _

theorem node_bounds (h : Hidden G) (pred : Edge G → Bool) (F : Finset (Edge G)) (cut q M : ℕ)
    (hn : 2 ≤ n) (hq : 0 < q) (hqM : q ≤ M) (hcut : 512*M ≤ cut) (hl : seedDraws n M ≤ cut) :
    let f := nodeFilter pred cut q M F
    let W := (wrong h pred F).card
    cost h f ≤ 20*n+(8+2*sparseMaskConstant:ℝ)*(W/(M:ℝ)) ∧
    mean h f (fun J => (J.card:ℝ)) ≤ F.card/(4*q:ℝ) +
      (1024*n*q + n*cut + (1+seedDraws n M:ℝ)*W + 1) ∧
    mean h f (fun J => ((wrong h pred (F \ J)).card:ℝ)) ≤
      1+180000*(n:ℝ)*q*log (2+W/((n:ℝ)*q)) := by
  let D := F.card ⌈/⌉ n
  let a := predictArray F pred D
  let t := D/(128*q)
  let s := seedQuota D M
  let W := (wrong h pred F).card
  let l := seedDraws n M
  have hn' : 0 < n := by omega
  have hM := hq.trans_le hqM
  have hD := density_bounds F hn'
  unfold nodeFilter; dsimp only
  split
  next active =>
    change cut ≤ D ∧ 0 < D ∧ 0 < n at active
    have hsize : n*D ≤ 2*F.card := by
      have h2 := Nat.mul_le_mul_left n (show 2 ≤ D by omega)
      have hh : n*D ≤ F.card+n := hD.2.2
      omega
    have hcap := a.seeded_local h q M hq hqM (hcut.trans active.1) hD.2.1 hn
      ((edgeList_length F).le.trans hD.1) (by change n*D ≤ 2*(edgeList F).length; rwa [edgeList_length]) (hl.trans active.1)
    have hw := physical_count h F pred D (2*t)
    change (a.allBad h a.allSlots (Subset.refl _) false (2*t)).card = W at hw
    dsimp only at hcap
    constructor
    · rw [activeFilter,cost_map]; exact hcap.query_mean.trans_eq (by rw [show (a.allBad h a.allSlots (Subset.refl _) false (2*(a.width/(128*q)))).card = (wrong h pred F).card from hw])
    constructor
    · rw [activeFilter,mean_map]; simp_rw [hold_card]
      apply hcap.held_mean.trans
      change (1+l:ℝ)* (a.allBad h a.allSlots (Subset.refl _) false (2*t)).card + 1024*n*q +
        (edgeList F).length/(4*q:ℝ)+1 ≤ _
      rw [edgeList_length,hw]
      change _ ≤ (F.card:ℝ)/(4*q)+ (1024*n*q+n*cut+(1+l:ℝ)*W+1)
      linarith [show (0:ℝ) ≤ n*cut by positivity]
    · rw [activeFilter,mean_map]
      have he (v : Option (Finset ℕ)) : ((wrong h pred (F \ hold a v)).card:ℝ) =
          Incidences.Array.loss (a.allBad h a.allSlots (Subset.refl _) false (2*t)) v := hold_errors h F pred D (2*t) v
      change mean h _ (fun v => ((wrong h pred (F \ hold a v)).card:ℝ)) ≤ _
      simp_rw [he]
      exact hcap.mistake_mean.trans_eq (by rw [show (a.allBad h a.allSlots (Subset.refl _) false (2*(a.width/(128*q)))).card = (wrong h pred F).card from hw])
  next stop =>
    have hin : D < cut := by
      change ¬(cut ≤ D ∧ 0 < D ∧ 0 < n) at stop; by_contra! hh; exact stop ⟨hh,by omega,hn'⟩
    have hsmall : (F.card:ℝ) ≤ n*cut := by exact_mod_cast hD.1.trans (Nat.mul_le_mul_left n hin.le)
    constructor
    · change (0:ℝ) ≤ _; positivity
    constructor
    · change (F.card:ℝ) ≤ _; linarith [show 0 ≤ (F.card:ℝ)/(4*q) by positivity,show (0:ℝ) ≤ 1024*n*q by positivity,
        show (0:ℝ) ≤ (1+seedDraws n M:ℝ)*(wrong h pred F).card by positivity]
    · simp only [mean,eval,Finset.sdiff_self,wrong,filter_empty,card_empty,Nat.cast_zero]
      have hlog : 0 ≤ log (2+(wrong h pred F).card/((n:ℝ)*q)) :=
        log_nonneg (by linarith [show 0 ≤ (wrong h pred F).card/((n:ℝ)*q) by positivity])
      change (0:ℝ) ≤ 1+180000*(n:ℝ)*q*log (2+(wrong h pred F).card/((n:ℝ)*q))
      positivity

end OptimalSorting.DenseNode
