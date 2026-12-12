import OptimalSorting.BlockBounds

/-! An integer implementation of the density cutoff and the sixth-root scale
in Lemma 2. Rounding the forty-second root first lets all volume slack be
charged with inequalities between natural numbers. -/
namespace OptimalSorting.DenseBlock
open Phases Dense PairParameters Partial Real

def unitScale (d : ℕ) := 2^(Nat.log 2 d / 42 + 1)
def cutFactor : ℕ := 2^32
def provisionalFactor : ℕ := 7*stageErrorConstant
def slackFactor : ℕ := 2*cutFactor + 14*(1025 + cutFactor + (1+cutFactor)*provisionalFactor)
def minScale : ℕ := 16 + 8*2^42*slackFactor
def denseThreshold : ℕ := minScale^42

theorem unit_bounds {d : ℕ} (hd : 0 < d) :
    d ≤ unitScale d ^ 42 ∧ unitScale d ^ 42 ≤ 2^42*d := by
  unfold unitScale; rw [← pow_mul]
  constructor
  · exact (Nat.lt_pow_succ_log_self (by decide : 1<2) d).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  · calc
      _ ≤ 2^(42+Nat.log 2 d) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hd.ne')

theorem dense_parameters {n d : ℕ} (hn : 2 ≤ n) (hdn : d ≤ n)
    (hd : denseThreshold*(L n)^6 ≤ d) :
    let x := unitScale d
    let b := B (height (L n))
    let q := Q (height (L n))
    minScale ≤ x ∧ L n ≤ x^7 ∧ 0 < height (L n) ∧ 4 ≤ q ∧ q ≤ x^7 ∧ b ≤ 7*x ∧
    log (2+(n:ℝ)) ≤ (q:ℝ)^2 := by
  let x := unitScale d
  let r := height (L n)
  have hL := two_le_L hn
  have hK : 16 ≤ minScale := Nat.le_add_right .. 
  have hT : 1 ≤ denseThreshold := one_le_pow₀ (by change 1 ≤ minScale; omega)
  have hLL : 1 ≤ (L n)^6 := one_le_pow₀ (by omega)
  have hD : denseThreshold ≤ d := (Nat.le_mul_of_pos_right _ hLL).trans hd
  have hD' : 0 < d := hT.trans hD
  obtain ⟨hx,_⟩ := unit_bounds hD'
  change d ≤ x^42 at hx
  have hmin : minScale ≤ x := (Nat.pow_le_pow_iff_left (by decide : 42 ≠ 0)).mp (hD.trans hx)
  have hLd : (L n)^6 ≤ d := (Nat.le_mul_of_pos_left _ hT).trans hd
  have hLM : L n ≤ x^7 := (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp (by
    rw [← pow_mul]; exact hLd.trans hx)
  have hn16 : 16 ≤ n := hK.trans ((Nat.le_pow (by decide : 0 < 42)).trans (hD.trans hdn))
  have hpow := Nat.le_pow_clog (by decide : 1<2) (n+2)
  change n+2 ≤ 2^(L n) at hpow
  have hfour : 4 ≤ L n := by
    by_contra! hn'; have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show L n ≤ 3 by omega)
    omega
  have hr : 0 < r := Nat.log_pos (by decide) ((Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hfour)
  have hq4 := scale_mono (show 1 ≤ r from hr)
  obtain ⟨hq,hq'⟩ := root_scale hL
  have hQM : Q r ≤ x^7 := hq.trans hLM
  have hb : B r ≤ 7*(Nat.log 2 d /42+1) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    simpa only [Q,x,unitScale,← pow_mul,Nat.mul_comm 7] using hQM
  have hxlog : Nat.log 2 d /42+1 ≤ x := by
    change _ ≤ 2^_; exact Nat.le_of_lt (Nat.lt_two_pow_self)
  refine ⟨hmin,hLM,hr,hq4,hQM,hb.trans (Nat.mul_le_mul_left _ hxlog),?_⟩
  have hh : (2+(n:ℝ)) ≤ (2:ℝ)^(L n) := by exact_mod_cast (by omega : 2+n ≤ 2^(L n))
  have hv := log_le_log (by positivity) hh
  rw [Real.log_pow] at hv
  have hh' : (L n:ℝ) ≤ (Q r:ℝ)^2 := by exact_mod_cast hq'.le
  exact hv.trans ((mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])).trans hh')

theorem cutoff_bounds {n x : ℕ} (hx : 1 ≤ x) (hL : L n ≤ x^7) :
    let M := x^7
    let cut := cutFactor*x^21
    512*M ≤ cut ∧ seedDraws n M ≤ cut ∧ 2^32*L n ≤ cut ∧ (L n)^2 ≤ cut := by
  have h7 : x^7 ≤ x^21 := Nat.pow_le_pow_right (by omega) (by decide)
  have h14 : x^14 ≤ x^21 := Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨Nat.mul_le_mul (by decide : 512 ≤ cutFactor) h7,?_,Nat.mul_le_mul_left _ (hL.trans h7),?_⟩
  · unfold seedDraws
    calc
      _ ≤ (32*512^2*28)*(x^7)^2*x^7 := Nat.mul_le_mul_left _ hL
      _ = (32*512^2*28)*x^21 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  · exact (Nat.pow_le_pow_left hL 2).trans (by rw [← pow_mul]; exact h14.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < cutFactor)))

theorem volume_slack {n d x b q l : ℕ} (hn : 1 ≤ n) (hx : minScale ≤ x)
    (hq : q ≤ x^7) (hb : b ≤ 7*x) (hl : l ≤ cutFactor*x^21) (hd : x^42 ≤ 2^42*d) :
    let cut := cutFactor*x^21
    let w := provisionalFactor*n*x^7
    let v := 2*n*cut + 2*b*(1024*n*q+n*cut+(1+l)*w+1)
    8*q*v ≤ n*d := by
  let v := 2*n*(cutFactor*x^21) + 2*b*(1024*n*q+n*(cutFactor*x^21)+(1+l)*(provisionalFactor*n*x^7)+1)
  have hx' : 1 ≤ x := (by decide : 1 ≤ minScale).trans hx
  have hpow (i j : ℕ) (h : i ≤ j) : x^i ≤ x^j := Nat.pow_le_pow_right hx' h
  have hl' : 1+l ≤ (1+cutFactor)*x^21 := by
    rw [add_mul,one_mul]; exact Nat.add_le_add (one_le_pow₀ hx') hl
  have hc : 1024*n*q+n*(cutFactor*x^21)+(1+l)*(provisionalFactor*n*x^7)+1 ≤
      (1025+cutFactor+(1+cutFactor)*provisionalFactor)*n*x^28 := calc
    _ ≤ 1024*n*x^28+n*(cutFactor*x^28)+((1+cutFactor)*x^21)*(provisionalFactor*n*x^7)+n*x^28 := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left _ (hq.trans (hpow 7 28 (by decide))))
        (Nat.mul_le_mul_left n (Nat.mul_le_mul_left _ (hpow 21 28 (by decide)))))
        (Nat.mul_le_mul_right _ hl')) (Nat.mul_pos hn (pow_pos hx' _))
    _ = _ := by ring
  have hv : v ≤ slackFactor*n*x^29 := calc
    _ ≤ 2*n*(cutFactor*x^29) + 2*(7*x)*((1025+cutFactor+(1+cutFactor)*provisionalFactor)*n*x^28) := by
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hpow 21 29 (by decide)))) (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb) hc)
    _ = _ := by unfold slackFactor; ring
  have hsmall : 8*2^42*slackFactor ≤ x^6 := (Nat.le_add_left _ 16).trans
    (hx.trans (Nat.le_pow (by decide : 0 < 6)))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2^42)
  change 2^42*(8*q*v) ≤ 2^42*(n*d)
  calc
    _ ≤ 2^42*(8*x^7*(slackFactor*n*x^29)) := by gcongr
    _ = n*x^36*(8*2^42*slackFactor) := by ring
    _ ≤ n*x^36*x^6 := Nat.mul_le_mul_left _ hsmall
    _ = n*x^42 := by ring
    _ ≤ _ := (Nat.mul_le_mul_left n hd).trans_eq (by ring)

end OptimalSorting.DenseBlock
