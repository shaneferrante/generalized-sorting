import OptimalSorting.Phases

/-! Schedule dense blocks by the number j of binary size reductions already
certified. A nonempty block of depth r earns B(r) more reductions. -/
namespace OptimalSorting.HighProbability
open Dense Phases

def resolution (l j : ℕ) := max 4 (min l (2^j))
def blockDepth (l j : ℕ) := height (resolution l j)
def leafAllowance (l j : ℕ) := l ⌈/⌉ (2^j)

theorem block_schedule {l j : ℕ} (hl : 4 ≤ l) :
    let r := blockDepth l j
    2 ≤ B r ∧ B r ≤ j+2 ∧ B r ≤ l ∧ 4 ≤ Q r ∧ Q r ≤ l ∧
      l ≤ leafAllowance l j * (Q r)^2 := by
  let t := resolution l j
  let r := height t
  have t4 : 4 ≤ t := le_max_left ..
  have tl : t ≤ l := max_le hl (min_le_left ..)
  have tj : t ≤ 2^(j+2) := max_le
    ((by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))) ((min_le_right ..).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have hr : 0 < r := Nat.log_pos (by decide : 1 < 2) ((Nat.le_log_iff_pow_le (by decide : 1 < 2) (show t ≠ 0 by omega)).mpr t4)
  have hb : 2 ≤ B r := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ r from hr)
  have q4 : 4 ≤ Q r := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have sc := root_scale (show 2 ≤ t by omega)
  have bj : B r ≤ j+2 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (sc.1.trans tj)
  have bl : B r ≤ l := (Nat.lt_two_pow_self.le).trans (sc.1.trans tl)
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ l ≤ leafAllowance l j * (Q r)^2
  refine ⟨hb,bj,bl,q4,sc.1.trans tl,?_⟩
  have pos : 0 < 2^j := by positivity
  have div := (ceilDiv_le_iff_le_mul pos).mp (le_refl (leafAllowance l j))
  have lo : 1 ≤ leafAllowance l j := by
    by_contra! hz
    have hz' : leafAllowance l j = 0 := by omega
    rw [hz',Nat.mul_zero] at div
    omega
  by_cases small : l ≤ 2^j
  · have le : l ≤ t := by simp [t,resolution,min_eq_left small]
    exact (le.trans sc.2.le).trans (Nat.le_mul_of_pos_left _ lo)
  · have le : 2^j ≤ t := by simp [t,resolution,min_eq_right (by omega : 2^j ≤ l)]
    exact div.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (le.trans sc.2.le))

theorem affordable_leaf {f n l j : ℕ} (volume : 2^j*f ≤ n^2) :
    l*f ≤ n^2 * leafAllowance l j := by
  have h := (ceilDiv_le_iff_le_mul (by positivity : 0 < 2^j)).mp (le_refl (leafAllowance l j))
  calc
    _ ≤ (2^j * leafAllowance l j)*f := Nat.mul_le_mul_right f h
    _ = (2^j*f)*leafAllowance l j := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ volume

private noncomputable def credit (j : ℕ) : ℝ := (2*j+6) / (2:ℝ)^j

private theorem credit_step (j : ℕ) : (j+2:ℝ)/(2:ℝ)^j + credit (j+1) = credit j := by
  unfold credit
  push_cast
  rw [pow_succ]
  field_simp
  ring

private theorem credit_mono {j k : ℕ} (le : j ≤ k) : credit k ≤ credit j := by
  induction le with
  | refl => rfl
  | @step k h ih =>
    apply le_trans _ ih
    have hp : 0 ≤ (k+2:ℝ)/(2:ℝ)^k := div_nonneg (by positivity) (by positivity)
    linarith [credit_step k]

def allowanceSum (l j : ℕ) : List ℕ → ℕ
  | [] => 0
  | b::bs => b * leafAllowance l j + allowanceSum l (j+b) bs

def legalBlocks (j : ℕ) : List ℕ → Prop
  | [] => True
  | b::bs => 1 ≤ b ∧ b ≤ j+2 ∧ legalBlocks (j+b) bs

private theorem allowance_bound (l j : ℕ) (sizes : List ℕ) (legal : legalBlocks j sizes) :
    (allowanceSum l j sizes : ℝ) ≤ (sizes.sum:ℝ) + l * (credit j - credit (j+sizes.sum)) := by
  induction sizes generalizing j with
  | nil => simp [allowanceSum]
  | cons b bs ih =>
    obtain ⟨bpos,ble,rest⟩ := legal
    have tail := ih (j+b) rest
    have hceil : leafAllowance l j ≤ l / (2^j)+1 := by
      unfold leafAllowance
      rw [Nat.ceilDiv_eq_add_pred_div]
      have pos : 0 < 2^j := by positivity
      exact (Nat.div_le_div_right (show l+2^j-1 ≤ l+1*2^j by omega)).trans (by simp [pos])
    have hdiv : ((l / (2^j) : ℕ) : ℝ) ≤ l/(2:ℝ)^j := by
      apply (le_div_iff₀ (by positivity)).mpr
      exact_mod_cast Nat.div_mul_le_self l (2^j)
    have hbase : (leafAllowance l j:ℝ) ≤ l/(2:ℝ)^j+1 := (by exact_mod_cast hceil : (leafAllowance l j:ℝ) ≤ (l / (2^j) : ℕ)+1).trans (by linarith)
    have hw := mul_le_mul_of_nonneg_left hbase (by positivity : 0≤(b:ℝ))
    have hbR : (b:ℝ)≤j+2 := by exact_mod_cast ble
    have drop := credit_mono (show j+1≤j+b by omega)
    have step := credit_step j
    have hcredit : (b:ℝ)/(2:ℝ)^j ≤ credit j-credit (j+b) := by
      have z := div_le_div_of_nonneg_right hbR (by positivity : 0≤(2:ℝ)^j)
      linarith
    have head : (b:ℝ)*leafAllowance l j ≤ b+l*(credit j-credit (j+b)) := by
      have z := mul_le_mul_of_nonneg_left hcredit (by positivity : 0≤(l:ℝ))
      calc
        _ ≤ b*(l/(2:ℝ)^j+1) := hw
        _ = b+l*(b/(2:ℝ)^j) := by ring
        _ ≤ _ := add_le_add_left z _
    simp only [allowanceSum,List.sum_cons,Nat.cast_add,Nat.cast_mul]
    rw [Nat.add_assoc] at tail
    linarith only [head,tail]

/-- The total mistake allowance of all leaves is at most six extra L units
plus one unit per leaf, for any admissible series of realized block sizes. -/
theorem block_allowance_sum (l : ℕ) (sizes : List ℕ) (legal : legalBlocks 0 sizes) :
    allowanceSum l 0 sizes ≤ sizes.sum + 6*l := by
  have hh := allowance_bound l 0 sizes legal
  have hn : 0 ≤ credit (0+sizes.sum) := by unfold credit; positivity
  have hz : credit 0 = 6 := by norm_num [credit]
  rw [hz] at hh
  have z := mul_nonneg (show (0:ℝ) ≤ l by positivity) hn
  exact_mod_cast (show (allowanceSum l 0 sizes:ℝ) ≤ (sizes.sum:ℝ)+6*(l:ℝ) by linarith)

end OptimalSorting.HighProbability
