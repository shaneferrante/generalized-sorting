import OptimalSorting.PartialAccounting
import OptimalSorting.OrdinaryLocal

namespace OptimalSorting.Partial
open Finset Model Incidences Incidences.Array FiniteProgram PairParameters Phases Real
variable {n : ℕ} {G : Graph n} (a : Incidences.Array G)

structure Active : Prop where
  size : 2 ≤ n
  width : a.width ≤ n
  slots : a.edges.length ≤ n*a.width
  large : 2^32*L n ≤ a.width

theorem Active.width_pos {a : Incidences.Array G} (ha : Active a) : 0 < a.width := by
  have hl := two_le_L ha.size; have hd := ha.large; omega

theorem Active.flag_range {a : Incidences.Array G} (ha : Active a) :
    2*ordinaryDivisor ≤ a.width ∧ 896*L n ≤ a.width/ordinaryDivisor := by
  have h := ha.large; have hl := two_le_L ha.size
  unfold ordinaryDivisor; omega

theorem rate_small (j : ℕ) : rateExponent j ≤ 49 := by cases j with
  | zero => decide
  | succ j => cases j <;> simp [rateExponent]

def stageRate (D j : ℕ) := denominator D (rateExponent j)

theorem stageRate_pos (D j : ℕ) : 0 < stageRate D j := Nat.two_pow_pos _

theorem stageRate_le {D : ℕ} (hd : 0 < D) (j : ℕ) : stageRate D j ≤ D := by
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) _).trans (Nat.pow_log_le_self 2 hd.ne')
  have hs := Nat.mul_le_mul_right (Nat.log 2 D) (rate_small j)
  change rateExponent j*Nat.log 2 D / 98 ≤ Nat.log 2 D
  omega

def initialBad (h : Hidden G) := a.allBad h a.allSlots (Subset.refl _) false (2*(a.width/ordinaryDivisor))

theorem stage_bounds (h : Hidden G) (ha : Active a) (j : ℕ) (U : Restricted a.allSlots) :
    let D := a.width
    let t := D/ordinaryDivisor
    let W := U.val ∩ initialBad a h
    let u := stageRate D j
    let s := ordinaryStages a ha.width_pos (by have := ha.size; omega) j U
    CallBounds h s U.val W
      (fixedQueries*n + 8*(W.card/(u:ℝ)^2) + maskQueries*L n*(W.card/((u:ℝ)*D)))
      (512*ordinaryDivisor*(W.card:ℝ) + U.val.card*(1/(2:ℝ)^64) + 8*n*ordinaryDivisor + 8*n*t + 1)
      (1+1400*ordinaryDivisor*(n:ℝ)*u*log (2+W.card/((u:ℝ)*n))) (4*n*rare n) := by
  let u := stageRate a.width j
  have hh := ordinary_local a h U.val U.property u (stageRate_pos ..) ((stageRate_le ha.width_pos j).trans ha.width)
    ha.width ha.slots ha.flag_range.1 ha.flag_range.2 ha.size
  dsimp only at hh
  rw [a.allBad_restrict h a.allSlots U.val (Subset.refl _) U.property false false (2*(a.width/ordinaryDivisor))] at hh
  exact hh

def stageErrorConstant := 1 + 294*1400*ordinaryDivisor

theorem stages_errors (h : Hidden G) (ha : Active a) (j : ℕ) :
    let D := a.width
    let step := ordinaryStages a ha.width_pos (by have := ha.size; omega)
    mean h (runStages a.allSlots step (j+1)) (errors (initialBad a h)) ≤
      stageErrorConstant*n*(D:ℝ)^(((rateExponent j:ℝ)+1)/98) := by
  let D := a.width
  let W := initialBad a h
  let step := ordinaryStages a ha.width_pos (by have := ha.size; omega)
  let u := stageRate D j
  let e := (rateExponent j:ℝ)/98
  have hu : 1 ≤ (u:ℝ) := by exact_mod_cast stageRate_pos D j
  have hd : 1 ≤ (D:ℝ) := by exact_mod_cast ha.width_pos
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from (by decide : 1 ≤ 2).trans ha.size)
  have hpow := (denominator_bounds ha.width_pos ((rate_small j).trans (by decide : 49 ≤ 98))).1
  change (u:ℝ) ≤ (D:ℝ)^e at hpow
  have hlog : log (2+D:ℝ) ≤ 294*(D:ℝ)^(1/98:ℝ) := by
    convert log_two_add_le hd (by norm_num : 0 < (1/98:ℝ)) (by norm_num) using 1; norm_num
  let v := (D:ℝ)^(((rateExponent j:ℝ)+1)/98)
  have he : (D:ℝ)^e*(D:ℝ)^(1/98:ℝ) = v := by
    rw [← Real.rpow_add (by linarith : 0 < (D:ℝ))]
    congr 1; dsimp [e]; ring
  have hnv : 1 ≤ (n:ℝ)*v := one_le_mul_of_one_le_of_one_le hn (Real.one_le_rpow hd (by positivity))
  let b := stageErrorConstant*(n:ℝ)*v
  have hb : 0 ≤ b := by unfold b; positivity
  have hlocal (x : Option (Restricted a.allSlots)) : mean h (advance step j x) (errors W) ≤ b := by
    cases x with
    | none => exact hb
    | some U =>
      let W' := U.val ∩ W
      have hW : W'.card ≤ n*D := (card_le_card (inter_subset_left.trans U.property)).trans
        ((card_range _).le.trans ha.slots)
      have hratio : (W'.card:ℝ)/((u:ℝ)*n) ≤ D := by
        apply (div_le_iff₀ (by positivity)).mpr
        have hW' : (W'.card:ℝ) ≤ n*D := by exact_mod_cast hW
        nlinarith only [hW',mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (n:ℝ)*D)]
      have hlog' : log (2+W'.card/((u:ℝ)*n)) ≤ 294*(D:ℝ)^(1/98:ℝ) :=
        (log_le_log (by positivity) (by linarith only [hratio])).trans hlog
      have hz : 0 ≤ log (2+W'.card/((u:ℝ)*n)) := log_nonneg
        (by linarith [show 0 ≤ W'.card/((u:ℝ)*n) by positivity])
      have hm := mul_le_mul hpow hlog' hz (by positivity : 0 ≤ (D:ℝ)^e)
      rw [show (D:ℝ)^e*(294*(D:ℝ)^(1/98:ℝ)) = 294*v by rw [← he]; ring] at hm
      have hh := (stage_bounds a h ha j U).mistake_mean
      rw [advance,mean_map]
      simp_rw [errors_restrict]
      change mean h (step j U) (Incidences.Array.loss W') ≤ 1+1400*ordinaryDivisor*(n:ℝ)*u*log (2+W'.card/((u:ℝ)*n)) at hh
      apply hh.trans
      dsimp only [b,stageErrorConstant]; push_cast
      nlinarith only [hnv,mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1400*(ordinaryDivisor:ℝ)*n)]
  change mean h (runStages a.allSlots step (j+1)) (errors W) ≤ b
  rw [runStages,mean_bind]
  exact (eval_mono h 0 _ (fun _ => b) hlocal _).trans_eq (mean_const ..)

theorem stages_held_bound (h : Hidden G) (ha : Active a) (j : ℕ) :
    let D := a.width
    let W := initialBad a h
    let step := ordinaryStages a ha.width_pos (by have := ha.size; omega)
    mean h (runStages a.allSlots step j) (heldSize a.allSlots) ≤
      j*(512*ordinaryDivisor*(W.card:ℝ) + a.edges.length*(1/(2:ℝ)^64) +
          8*n*ordinaryDivisor + 8*n*(D/ordinaryDivisor:ℕ) + 1) := by
  apply stages_held
  · positivity
  · intro l _ U
    apply (stage_bounds a h ha l U).held_mean.trans
    have hw := card_le_card (inter_subset_right : U.val ∩ initialBad a h ⊆ initialBad a h)
    have hs : U.val.card ≤ a.edges.length := (card_le_card U.property).trans_eq (card_range _)
    gcongr

end OptimalSorting.Partial
