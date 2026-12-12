import OptimalSorting.HighProbabilityValidated
import OptimalSorting.HighProbabilitySchedule

/-! Public thresholds for a capped dense node. The additive part of the
deferral allowance is charged once per node of the block. -/
namespace OptimalSorting.HighProbability
open Model FiniteProgram Finset Dense DenseNode Partial PairParameters Phases Real
variable {n : ℕ} {G : Graph n}

def inheritedFactor := 32*128*720001
def inheritedCap (n : ℕ) := inheritedFactor*n*(L n)^2
def nodeScale (n : ℕ) := 16*(L n)^2
def nodeCutoff (n : ℕ) := 512*nodeScale n + seedDraws n (nodeScale n)
def nodeBudget (n : ℕ) := 16*(20+(8+2*sparseMaskConstant)*inheritedFactor)*n
def extraVolume (n q : ℕ) :=
  16*(1024*n*(16*q) + n*nodeCutoff n + (1+seedDraws n (nodeScale n))*inheritedCap n+1)
def allowedVolume (f n q : ℕ) := f/(4*q) + extraVolume n q
def errorScale := 2^36
def allowedErrors (n ρ q : ℕ) := errorScale^2*n*ρ*q^6

private theorem node_error_budget {n W ρ q : ℕ} (hn : 1 ≤ n) (hρ : 1 ≤ ρ) (hq : 1 ≤ q)
    (hw : W ≤ allowedErrors n ρ q) :
    128*(1+180000*(n:ℝ)*(16*q)*log (2+W/((n:ℝ)*(16*q)))) ≤
      (errorScale:ℝ)^2*n*ρ*(q:ℝ)^3 := by
  let D := (errorScale:ℝ)*sqrt ρ
  have scale : D^2 = (errorScale:ℝ)^2*ρ := by dsimp only [D]; rw [mul_pow,Real.sq_sqrt (by positivity)]
  have sr : 1 ≤ sqrt (ρ:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hρ)
  have eD : (errorScale:ℝ) ≤ D := le_mul_of_one_le_right (by positivity) sr
  have qR : (1:ℝ) ≤ q := by exact_mod_cast hq
  have nR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have npos : 0 < (n:ℝ) := by linarith
  have qpos : 0 < (q:ℝ) := by linarith
  have hD2 : 2 ≤ D := (by norm_num [errorScale] : (2:ℝ) ≤ errorScale).trans eD
  have hC : 9*(256*180000*16:ℝ) ≤ D := (by norm_num [errorScale] : 9*(256*180000*16:ℝ) ≤ errorScale).trans eD
  have growth := Refinement.log_step (c := (256*180000*16:ℝ)) (by norm_num) hD2 hC qR
  have wR : (W:ℝ) ≤ (errorScale:ℝ)^2*n*ρ*(q:ℝ)^6 := by exact_mod_cast hw
  have lim : (W:ℝ)/((n:ℝ)*(16*q)) ≤ D^2*(q:ℝ)^5 := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [scale]
    nlinarith only [wR,show 0 ≤ (errorScale:ℝ)^2*n*ρ*(q:ℝ)^6 by positivity]
  have lg := log_le_log (by positivity : 0 < 2+(W:ℝ)/((n:ℝ)*(16*q))) (add_le_add_left lim 2)
  have major := (mul_le_mul_of_nonneg_left lg (by norm_num : 0 ≤ (256*180000*16:ℝ))).trans growth
  rw [scale] at major
  have big : (256:ℝ) ≤ (errorScale:ℝ)^2*n*ρ*(q:ℝ)^3 := by
    calc
      _ ≤ (errorScale:ℝ)^2 := by norm_num [errorScale]
      _ ≤ (errorScale:ℝ)^2*n := le_mul_of_one_le_right (by positivity) nR
      _ ≤ (errorScale:ℝ)^2*n*ρ := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hρ)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ qR)
  nlinarith only [mul_le_mul_of_nonneg_left major (by positivity : 0 ≤ (n:ℝ)*q),big]

def recursiveAttempt (F : Finset (Edge G)) (pred : Edge G → Bool) (r ρ : ℕ) :=
  let q := Q (r+1)
  nodeAttempt F pred (nodeCutoff n) (16*q) (nodeScale n) (nodeBudget n)
    (allowedVolume F.card n q) (allowedErrors n ρ (Q r))

theorem recursive_cap (F : Finset (Edge G)) (pred : Edge G → Bool) (r ρ : ℕ)
    (ht : 0 < allowedErrors n ρ (Q r))
    (afford : F.card*L n ≤ n*allowedErrors n ρ (Q r)) :
    maxQueries (recursiveAttempt F pred r ρ) ≤ nodeBudget n+2240*n := by
  apply (bind_max _ _ (2240*n) ?_).trans (Nat.add_le_add_right (limit_queries _ (nodeBudget n)) _)
  intro o
  cases o with
  | none => exact Nat.zero_le _
  | some J =>
    dsimp only
    split
    · apply (map_max _ _).trans
      apply (validate_max ..).trans
      split
      · apply validation_draw_bound ht
        rw [Incidences.edgeList_length]
        exact (Nat.mul_le_mul_right _ (card_le_card sdiff_subset)).trans afford
      · exact Nat.zero_le _
    · exact Nat.zero_le _

theorem recursive_sound (h : Hidden G) (F : Finset (Edge G)) (pred : Edge G → Bool) (r ρ : ℕ)
    (ht : 0 < allowedErrors n ρ (Q r)) :
    mean h (recursiveAttempt F pred r ρ) (fun o => o.elim 0 fun J =>
      if allowedErrors n ρ (Q r) < (wrong h pred (F \ J)).card then 1 else 0) ≤ rare n :=
  node_false_accept _ _ _ _ _ _ _ _ _ ht

theorem recursive_progress (h : Hidden G) (F : Finset (Edge G)) (pred : Edge G → Bool) (r ρ : ℕ)
    (hn : 2 ≤ n) (hρ : 1 ≤ ρ) (hq : Q (r+1) ≤ L n)
    (inherited : (wrong h pred F).card ≤ inheritedCap n)
    (entry : (wrong h pred F).card ≤ allowedErrors n ρ (Q (r+1))) :
    mean h (recursiveAttempt F pred r ρ) (fun o => if o.isNone then 1 else 0) ≤ 1/2 := by
  let q := Q (r+1)
  let x := Q r
  let W := (wrong h pred F).card
  let t := allowedErrors n ρ x
  let size := allowedVolume F.card n q
  let addend := 1024*n*(16*q)+n*nodeCutoff n+(1+seedDraws n (nodeScale n))*inheritedCap n+1
  let M := nodeScale n
  have Lpos := two_le_L hn
  have qpos : 0 < q := Nat.two_pow_pos _
  have xpos : 0 < x := Nat.two_pow_pos _
  have tpos : 0 < t := by dsimp only [t,allowedErrors,errorScale]; positivity
  have Mpos : 0 < M := by dsimp [M,nodeScale]; positivity
  have c := node_rejection h F pred (nodeCutoff n) (16*q) M (nodeBudget n) size t tpos hn
    (by positivity) (Nat.mul_le_mul_left 16 (hq.trans (Nat.le_pow (by decide : 0 < 2))))
    (Nat.le_add_right ..) (Nat.le_add_left ..)
  apply c.trans
  have cheap : (20*n+(8+2*sparseMaskConstant:ℝ)*(W/(M:ℝ)))/(nodeBudget n+1) ≤ 1/16 := by
    have wr : (W:ℝ)/M ≤ inheritedFactor*n := by
      apply (div_le_iff₀ (by exact_mod_cast Mpos)).mpr
      have wcap : (W:ℝ) ≤ inheritedFactor*n*(L n:ℝ)^2 := by exact_mod_cast inherited
      dsimp [M,nodeScale]; push_cast
      nlinarith only [wcap,show 0 ≤ (inheritedFactor:ℝ)*n*(L n:ℝ)^2 by positivity]
    apply (div_le_iff₀ (by positivity)).mpr
    dsimp only [nodeBudget]; push_cast
    nlinarith only [mul_le_mul_of_nonneg_left wr (by positivity : 0 ≤ 8+2*(sparseMaskConstant:ℝ))]
  have volume : (F.card/(4*((16*q:ℕ):ℝ)) + (1024*n*((16*q:ℕ):ℝ)+n*nodeCutoff n+
      (1+seedDraws n M:ℝ)*W+1))/(size+1:ℝ) ≤ 1/16 := by
    have floor : (F.card:ℝ) / (4*(q:ℝ)) ≤ (F.card/(4*q):ℕ)+1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      exact_mod_cast (Nat.lt_div_mul_add (a := F.card) (b := 4*q) (by positivity)).le.trans_eq (by ring)
    have extra : 1024*n*((16*q:ℕ):ℝ)+n*nodeCutoff n+(1+seedDraws n M:ℝ)*W+1 ≤ addend := by
      dsimp only [addend]; push_cast
      have hw : (W:ℝ) ≤ inheritedCap n := by exact_mod_cast inherited
      gcongr
    have wr : (size:ℝ) = (F.card/(4*q):ℕ)+16*(addend:ℝ) := by
      dsimp only [size,allowedVolume,extraVolume,addend]; push_cast; ring
    apply (div_le_iff₀ (by positivity)).mpr
    rw [wr]
    push_cast
    push_cast at extra
    linarith only [floor,extra,show (F.card:ℝ)/(4*(16*q)) = (F.card/(4*(q:ℝ)))/16 by ring]
  have error := node_error_budget (hn := (by omega : 1 ≤ n)) hρ qpos entry
  have scale : (q:ℝ)^3 = (x:ℝ)^6 := by dsimp only [q,x]; rw [Q_succ,Nat.cast_mul]; ring
  rw [scale] at error
  have tR : (t:ℝ) = (errorScale:ℝ)^2*n*ρ*(x:ℝ)^6 := by dsimp only [t,allowedErrors]; push_cast; rfl
  have err : 2*(1+180000*(n:ℝ)*((16*q:ℕ):ℝ)*log (2+W/((n:ℝ)*((16*q:ℕ):ℝ))))/t ≤ 1/64 := by
    apply (div_le_iff₀ (by exact_mod_cast tpos)).mpr
    rw [tR]; push_cast
    change 128*(1+180000*(n:ℝ)*(16*q)*log (2+W/((n:ℝ)*(16*q)))) ≤ _ at error
    linarith only [error]
  have rareSmall : rare n ≤ 1/64 := one_div_le_one_div_of_le (by norm_num) <|
    (by norm_num : (64:ℝ) ≤ 2^28).trans (pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ n+2 by linarith [Nat.cast_nonneg (α := ℝ) n]) 28)
  change _+_+_+rare n ≤ _
  linarith only [cheap,volume,err,rareSmall]

end OptimalSorting.HighProbability
