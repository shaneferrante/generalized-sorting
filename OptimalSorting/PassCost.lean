import OptimalSorting.PairedMean
import OptimalSorting.CrossWeight

namespace OptimalSorting.Incidences.Array
open Finset Model SampleCount SearchProgram Layout Independent
variable {n : ℕ} {G : Graph n} (a : Array G)

noncomputable def expectedDraws (P : Finset ℕ) (N M : ℕ) : ℝ := N*(M/(P.card:ℝ))

noncomputable def sampleCost (P : Finset ℕ) (N k M T : ℕ) : ℝ :=
  expectedDraws P N M + (N:ℝ)^2/(P.card:ℝ)^2*T + N + k*expectedDraws P N M

noncomputable def traversalCost (sparse : Bool) (P : Finset ℕ) (N k n D s K M J : ℕ) : ℝ :=
  if sparse then 2*(2*(n:ℝ) + s*expectedDraws P N M) +
    (2*(K*D):ℕ)*(J*Real.exp (-(k:ℝ)*(s/(D:ℝ))/80)) else (2*(K*D):ℕ)

theorem sampleCost_nonneg (P : Finset ℕ) (N k M T : ℕ) : 0 ≤ sampleCost P N k M T := by
  unfold sampleCost expectedDraws; positivity

theorem traversalCost_nonneg (sp : Bool) (P : Finset ℕ) (N k n D s K M J : ℕ) :
    0 ≤ traversalCost sp P N k n D s K M J := by
  unfold traversalCost expectedDraws; split <;> positivity

/-- The indicator of an inaccurate mask pays the fixed-quota traversal bound.
The witness sample is fresh conditional on every mask tape. -/
theorem pass_queries_mean (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R P : Finset ℕ)
    (hr : R ⊆ a.allSlots) (hp : R ⊆ P) (hP : P.Nonempty) (rev : Bool) (q s K : ℕ) {k N : ℕ}
    (hN : 0 < N) (hw : 0 < a.width) (hn : a.edges.length ≤ n*a.width)
    (C : Finset ℕ) (hC : a.columns R rev ⊆ C) (d : Tape k (Fin a.width)) (sparse : Bool)
    (M T J : ℕ) (hm : (a.allBad h R hr rev q).card ≤ M)
    (ht : a.crossWeight R (a.allBad h R hr rev q) rev ≤ T) (hj : (a.columns R rev).card ≤ J) :
    average (fun v : PassDraw C P a.width k N =>
      ((a.passReport h bits i R P hr rev q s K d v).queries:ℝ)) ≤
        sampleCost P N k M T + traversalCost sparse P N k n a.width s K M J := by
  letI : Nonempty P := hP.to_subtype
  letI : Nonempty (Fin a.width) := Fin.pos_iff_nonempty.mp hw
  let W := a.allBad h R hr rev q
  let δ := Real.exp (-(k:ℝ)*(s/(a.width:ℝ))/80)
  let A := (2*(K*a.width):ℕ)
  let S := 2*(2*(n:ℝ) + s*expectedDraws P N M)
  let neg := fun m : C → Tape k (Fin a.width) => a.passNeg h R hr rev q s d m
  let F := fun m => ∃ y ∈ a.columns R rev, invalidMask (badDegree W (a.code (!rev)) y) s (neg m y)
  let flt := fun m => if F m then (1:ℝ) else 0
  let X := fun (m : C → Tape k (Fin a.width)) (w : Tape N P) => ((a.passReport h bits i R P hr rev q s K d (m,w)).queries:ℝ)
  have hbad : average flt ≤ J*δ := (a.masks_failure h bits i R hr rev q s k hw C hC d).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (Real.exp_pos _).le)
  have hlocal (m : C → Tape k (Fin a.width)) : average (X m) ≤
      sampleCost P N k M T + (if sparse then S + A*flt m else A) := by
    let mt := extend C m d
    let E := (a.layout R hr rev q).eligible h R P (neg m)
    have he : E = W.filter (fun j => neg m (a.code (!rev) j)) := a.eligible_filter h R P hr hp rev q (neg m)
    have heW : E ⊆ W := he ▸ filter_subset ..
    have heM := (card_le_card heW).trans hm
    have hT := (a.crossWeight_mono (Subset.refl R) heW rev).trans ht
    have hcross := a.crossBound_le rev P N M T hN heM hT
    let c := expectedDraws P N M + (N:ℝ)^2/(P.card:ℝ)^2*T
    change a.crossBound R P E rev N ≤ c at hcross
    have hμ : (N:ℝ)*(W.card/(P.card:ℝ)) ≤ expectedDraws P N M := by unfold expectedDraws; gcongr
    have hμE : (N:ℝ)*(E.card/(P.card:ℝ)) ≤ expectedDraws P N M := by unfold expectedDraws; gcongr
    have hmasks := mul_le_mul_of_nonneg_left hμ (by positivity : 0 ≤ (k:ℝ))
    have hfixed : average (X m) ≤ sampleCost P N k M T + A := by
      have hh := a.fixed_quota_queries h bits i R P hr hp hP rev q s K N k hw mt
      change average (X m) ≤ a.crossBound R P E rev N + A + N + (k:ℝ)*(N*(W.card/(P.card:ℝ))) at hh
      change _ ≤ c + N + k*expectedDraws P N M + A
      linarith only [hh,hcross,hmasks]
    cases sparse with
    | false => exact hfixed
    | true =>
      change _ ≤ sampleCost P N k M T + (S+A*flt m)
      by_cases hf : F m
      · simp only [flt,if_pos hf,mul_one]
        have hS : 0 ≤ S := by dsimp [S,expectedDraws]; positivity
        linarith
      · have hok (y : ℕ) (hy : neg m y = true) : badDegree W (a.code (!rev)) y ≤ s := by
          by_cases hyC : y ∈ a.columns R rev
          · exact le_of_not_gt (fun hl => hf ⟨y,hyC,Or.inr ⟨hy,hl⟩⟩)
          · have hzero : W.filter (a.code (!rev) · = y) = ∅ := filter_eq_empty_iff.mpr (fun j hj he =>
              hyC (he ▸ mem_image_of_mem _ (a.eligible_subset h R _ hr rev q _ hj)))
            simp [badDegree,hzero]
        have hh := a.sparse_queries h bits i R P hr hp hP rev q s K N k s hw hn mt hok
        change average (X m) ≤ a.crossBound R P E rev N +
          2*(2*(n:ℝ)+s*(N*(E.card/(P.card:ℝ)))) + N + k*(N*(W.card/(P.card:ℝ))) at hh
        simp only [flt,if_neg hf,mul_zero,add_zero]
        change _ ≤ c + N + k*expectedDraws P N M + 2*(2*(n:ℝ) + s*expectedDraws P N M)
        linarith only [hh,hcross,hmasks,mul_le_mul_of_nonneg_left hμE (by positivity : 0 ≤ (s:ℝ))]
  rw [Coarse.average_pair]
  have hh := average_mono _ _ hlocal
  cases sparse with
  | false =>
    simp only [Bool.false_eq_true,if_false,average_const] at hh
    exact hh
  | true =>
    simp only [if_true,average_add,average_const,average_mul] at hh
    exact hh.trans (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hbad (by positivity)) _) _)

end OptimalSorting.Incidences.Array
