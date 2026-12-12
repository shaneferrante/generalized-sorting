import OptimalSorting.PairDrawWork

namespace OptimalSorting.DrawWork
open Model Finset FiniteProgram Incidences Partial Phases PairParameters Coarse Dense DenseBlock
variable {n : ℕ} {G : Graph n}

def predictorLimit (n : ℕ) := (128*coarseDenominator^2*n)*n^2 + 3*pairLimit n
def blockLimit (n : ℕ) := (n+2)*(predictorLimit n+pairLimit n)
def stagesLimit (n : ℕ) := (2*(n+2))*blockLimit n + ((n+4)^3)*predictorLimit n

theorem three_work (R : Finset ℕ) (step : Stage G R) (b : ℕ) (hb : ∀ i U, work (step i U) ≤ b) (j : ℕ) :
    work (runStages R step j) ≤ j*b := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have hh (a : Option (Restricted R)) : work (advance step j a) ≤ b := by
      cases a with
      | none => exact Nat.zero_le _
      | some a => exact (map_bound ..).trans (hb j a)
    exact (bind_bound _ _ _ hh).trans ((Nat.add_le_add_right ih b).trans_eq (Nat.succ_mul ..).symm)

theorem predictor_work (F : Finset (Edge G)) : work (predictor F coarseDenominator) ≤ predictorLimit n := by
  unfold predictor; split
  next hF =>
    split
    next hn =>
      dsimp only; split
      next hd =>
        let d := F.card ⌈/⌉ n
        have ha (xs) : (predictArray F (orderPredict xs) d).edges.length ≤ n^2 := by
          change (edgeList F).length ≤ _; rw [edgeList_length]; exact edge_count F
        have hh (xs) : work (fromCoarse F d hd hn xs) ≤ 3*pairLimit n :=
          (map_bound ..).trans (three_work _ _ _ (ordinary_work _ hn hd (ha xs) (density_bounds F hn).2.1) 3)
        have he : work (edgeDraw F hF) ≤ n^2 := (map_bound ..).trans ((slot_bound ..).le.trans (by
          rw [edgeList_length]; exact edge_count F))
        have hc := (onDraw_bound _ (coarse G F)).trans ((vector_bound ..).trans (Nat.mul_le_mul_left (sampleSize coarseDenominator n) he))
        exact (bind_bound _ _ _ hh).trans (Nat.add_le_add_right hc _)
      next => exact Nat.zero_le _
    next => exact Nat.zero_le _
  next => exact Nat.zero_le _

theorem prepare_work (F : Finset (Edge G)) (cut k : ℕ) : work (Preparation.prepare F cut k) ≤ k*predictorLimit n := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hh (z : Prediction G) : work (Preparation.step cut z) ≤ predictorLimit n := by
      unfold Preparation.step; split
      · exact (map_bound ..).trans (predictor_work _)
      · exact Nat.zero_le _
    exact (bind_bound _ _ _ hh).trans ((Nat.add_le_add_right ih _).trans_eq (Nat.succ_mul ..).symm)

theorem visit_work (node : RecursiveProgram.Node G (Edge G)) (b : ℕ) (hn : ∀ i F, work (node i F) ≤ b)
    (r : ℕ) (F : Finset (Edge G)) : work (RecursiveProgram.visit node r F) ≤ (B r-1)*b := by
  induction r generalizing F with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    let a := (B r-1)*b
    have hh (J : Finset (Edge G)) :
        work ((RecursiveProgram.visit node r (F \ J)).bind fun A =>
          (RecursiveProgram.visit node r A.val).map (fun Y => (⟨(F ∩ J) ∪ Y.val,
            union_subset inter_subset_left (Y.property.trans (A.property.trans sdiff_subset))⟩ : RecursiveProgram.Result F))) ≤ a+a :=
      (bind_bound _ _ a (fun A => (map_bound ..).trans (ih A.val))).trans (Nat.add_le_add_right (ih _) _)
    have hb : B (r+1)-1 = 1+(B r-1)+(B r-1) := by
      have hp : 0 < B r := Nat.two_pow_pos _
      simp only [B,pow_succ] at *; omega
    apply (bind_bound _ _ _ hh).trans
    rw [hb,Nat.add_mul,Nat.add_mul,one_mul]; dsimp only [a]
    exact (Nat.add_le_add_right (hn (r+1) F) _).trans_eq (Nat.add_assoc ..).symm

theorem node_work (pred : Edge G → Bool) (cut M : ℕ) (hM : M ≤ (2*(n+1))^7) (i : ℕ) (F : Finset (Edge G)) :
    work (node pred cut M i F) ≤ pairLimit n := by
  unfold node DenseNode.nodeFilter; dsimp only; split
  next h => exact seed_work _ _ _ _ _ h.2.1 h.2.2 (density_bounds F h.2.2).2.1 hM
  next => exact Nat.zero_le _

theorem height_bound (n : ℕ) (hn : 2 ≤ n) : B (height (L n)) ≤ n+2 :=
  (Nat.lt_two_pow_self.le : B _ ≤ 2^(B _)).trans ((root_scale (two_le_L hn)).1.trans (L_upper n))

theorem dense_work (F : Finset (Edge G)) (hn : 2 ≤ n) : work (densePredictor F) ≤ blockLimit n := by
  let d := F.card ⌈/⌉ n
  let x := unitScale d
  let M := x^7
  let cut := cutFactor*x^21
  let r := height (L n)
  have hd : d ≤ n := (density_bounds F (by omega)).2.1
  have hx : x ≤ 2*(n+1) := by
    unfold x unitScale; rw [pow_succ,Nat.mul_comm]
    apply Nat.mul_le_mul_left
    apply (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)).trans
    by_cases hz : d=0
    · simp [hz]
    · exact (Nat.pow_log_le_self 2 hz).trans (by omega)
  have hM := Nat.pow_le_pow_left hx 7
  have hc (p : Prediction G) : work (commit F cut M r p) ≤ (B r-1)*pairLimit n := by
    apply (map_bound ..).trans ((map_bound ..).trans _)
    exact visit_work _ _ (node_work p.direction cut M hM) _ _
  apply (bind_bound _ _ _ hc).trans ((Nat.add_le_add_right (prepare_work ..) _).trans _)
  have hb := height_bound n hn
  unfold blockLimit; rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hb) (Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans hb))

theorem rounds_work (predict : Schedule.Predictor G) (b : ℕ) (hb : ∀ F, work (predict F) ≤ b)
    (cut : ℕ) (F : Finset (Edge G)) (k : ℕ) : work (Schedule.rounds predict cut F k) ≤ k*b := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hh (p : Prediction G) : work (Schedule.advance predict cut p) ≤ b := by
      unfold Schedule.advance; split
      · exact (map_bound ..).trans (hb _)
      · exact Nat.zero_le _
    exact (bind_bound _ _ _ hh).trans ((Nat.add_le_add_right ih _).trans_eq (Nat.succ_mul ..).symm)

set_option maxRecDepth 10000 in
theorem complete_work (F : Finset (Edge G)) (hn : 2 ≤ n) : work (Schedule.complete F) ≤ stagesLimit n := by
  have hk : denseCount (L n) ≤ 2*(n+2) := (ceil_self ..).trans (Nat.mul_le_mul_left _ (L_upper n))
  have hf : finishCount (L n) ≤ (n+4)^3 := by
    unfold finishCount
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    exact (Nat.pow_le_pow_left (by have := L_upper n; omega : 2+L n ≤ n+4) 3).trans (Nat.lt_two_pow_self.le)
  have hdense : work (Schedule.densePhase F) ≤ 2*(n+2)*blockLimit n :=
    (rounds_work _ _ (fun U => dense_work U hn) ..).trans (Nat.mul_le_mul_right _ hk)
  have hfinish (z : Prediction G) : work ((Schedule.finishPhase z.pending).map (Preparation.merge z)) ≤ (n+4)^3*predictorLimit n :=
    (map_bound ..).trans ((rounds_work _ _ predictor_work ..).trans (Nat.mul_le_mul_right _ hf))
  have hs : work (Schedule.stages F) ≤ stagesLimit n := (bind_bound _ _ _ hfinish).trans (Nat.add_le_add_right hdense _)
  have hfill (pred : Edge G → Bool) (es : List (Edge G)) : work (Schedule.fill pred es) = 0 := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      apply Nat.eq_zero_of_le_zero; apply max_le <;> exact (map_bound ..).trans ih.le
  unfold Schedule.complete
  exact (bind_bound (Schedule.stages F) _ 0 (fun p => (hfill p.direction (edgeList p.pending)).le)).trans
    ((Nat.add_zero _).le.trans hs)

end OptimalSorting.DrawWork
