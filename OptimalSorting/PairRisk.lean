import OptimalSorting.PairCharge

namespace OptimalSorting.Incidences.Array
open Finset SampleCount Model Independent SearchProgram Layout

variable {n : ℕ} {G : Graph n} (a : Array G)

abbrev PassDraw (C P : Finset ℕ) (D k N : ℕ) := (C → Tape k (Fin D)) × Tape N P

def loss (W : Finset ℕ) : Option (Finset ℕ) → ℝ
  | none => 0
  | some U => (W ∩ U).card

noncomputable def lossBound (P : Finset ℕ) (N K M : ℕ) :=
  28*(P.card/(N:ℝ))*K*(1+Real.log (4+(N:ℝ)*(M/(P.card:ℝ))/K))

theorem lossBound_nonneg (P : Finset ℕ) (N K M : ℕ) : 0 ≤ lossBound P N K M := by
  have h0 : 0 ≤ (N:ℝ)*(M/(P.card:ℝ))/K := by positivity
  unfold lossBound
  have := Real.log_nonneg (show 1 ≤ 4+(N:ℝ)*(M/(P.card:ℝ))/K by linarith)
  positivity

theorem lossBound_mono (P : Finset ℕ) (N K : ℕ) {j M : ℕ} (hj : j ≤ M) :
    lossBound P N K j ≤ lossBound P N K M := by
  unfold lossBound
  gcongr

def passReport (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R P : Finset ℕ) (hr : R ⊆ a.allSlots)
    (rev : Bool) (q s K : ℕ) {k N : ℕ} {C : Finset ℕ} (d : Tape k (Fin a.width))
    (v : PassDraw C P a.width k N) :=
  run h bits (a.masked R P hr rev q s K (extend C v.1 d) v.2) i

def passNeg (h : Hidden G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (q s : ℕ) {k : ℕ} {C : Finset ℕ} (d : Tape k (Fin a.width)) (m : C → Tape k (Fin a.width)) :=
  negativeMask h (a.columnSlot R hr rev q) s (extend C m d)

theorem pass_loss_mean (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R P : Finset ℕ) (hr : R ⊆ a.allSlots)
    (hp : R ⊆ P) (hP : P.Nonempty) (rev : Bool) (q s K : ℕ) {k N : ℕ} (hK : 0 < K) (hN : 0 < N)
    (C : Finset ℕ) (d : Tape k (Fin a.width)) (M : ℕ) (hm : (a.allBad h R hr rev q).card ≤ M) :
    let W := a.allBad h R hr rev q
    average (fun v : PassDraw C P a.width k N =>
      let E := W.filter fun j => a.passNeg h R hr rev q s d v.1 (a.code (!rev) j)
      loss E ((a.passReport h bits i R P hr rev q s K d v).value.map (a.remainder R rev q))) ≤ lossBound P N K M := by
  letI : Nonempty (Tape k (Fin a.width)) := ⟨d⟩
  dsimp only
  rw [Coarse.average_pair]
  apply (average_mono _ (fun _ => lossBound P N K M) ?_).trans_eq (average_const _)
  intro m
  let mt := extend C m d
  let W := a.allBad h R hr rev q
  let E := (a.layout R hr rev q).eligible h R P (negativeMask h (a.columnSlot R hr rev q) s mt)
  have he : E = W.filter (fun j => a.passNeg h R hr rev q s d m (a.code (!rev) j)) :=
    a.eligible_filter h R P hr hp rev q _
  have hh := a.expected_negative_remainder h bits i R P hr hP rev q s K N hK hN mt
  have hcard : E.card ≤ M := (card_le_card (he ▸ filter_subset ..)).trans hm
  apply le_trans _ (hh.trans (lossBound_mono P N K hcard))
  apply average_mono
  intro w
  change loss _ ((run h bits (a.masked R P hr rev q s K mt w) i).value.map _) ≤ _
  rw [← he]
  cases (run h bits (a.masked R P hr rev q s K mt w) i).value <;> rfl

private theorem loss_le {W : Finset ℕ} (v : Option (Finset ℕ)) : loss W v ≤ W.card := by
  cases v with
  | none => simp [loss]
  | some U => change ((W ∩ U).card:ℝ) ≤ _; exact_mod_cast card_le_card (inter_subset_left : W ∩ U ⊆ W)

private theorem loss_nonneg (W : Finset ℕ) (v : Option (Finset ℕ)) : 0 ≤ loss W v := by
  cases v <;> simp [loss]

/-- Bound the second search at the first report's fixed input. Fresh masks and
witnesses are integrated jointly; neither the old negatives nor U need be independent. -/
theorem second_loss_mean (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R U P : Finset ℕ) (hr : R ⊆ a.allSlots)
    (hu : U ⊆ R) (hp : R ⊆ P) (hP : P.Nonempty) (q s K : ℕ) {k N : ℕ} (hK : 0 < K) (hN : 0 < N)
    (hw : 0 < a.width) (C : Finset ℕ) (hC : a.columns U true ⊆ C) (d : Tape k (Fin a.width))
    (M : ℕ) (hm : (a.allBad h R hr false q).card ≤ M) (neg₁ : ℕ → Bool) :
    let W := a.allBad h R hr false q
    let Z := (W.filter (fun j => neg₁ (a.code true j))) ∩ U
    let δ := (C.card:ℝ)*Real.exp (-(k:ℝ)*(s/(a.width:ℝ))/80)
    let ext := (if a.overlapFault R W s then (1:ℝ) else 0) +
      (if positiveFault W (a.code true) s neg₁ then 1 else 0)
    average (fun v : PassDraw C P a.width k N =>
      let r := a.passReport h bits i U P (hu.trans hr) true q s K d v
      loss W (r.value.map (a.remainder U true q))) ≤
      lossBound P N K M + (4/3:ℝ)*Z.card + M*(ext+δ) := by
  letI : Nonempty (Fin a.width) := Fin.pos_iff_nonempty.mp hw
  letI : Nonempty P := hP.to_subtype
  let W := a.allBad h R hr false q
  let W' := a.allBad h U (hu.trans hr) true q
  let Z := (W.filter (fun j => neg₁ (a.code true j))) ∩ U
  let ext := (if a.overlapFault R W s then (1:ℝ) else 0) + (if positiveFault W (a.code true) s neg₁ then 1 else 0)
  let out := fun v : PassDraw C P a.width k N => (a.passReport h bits i U P (hu.trans hr) true q s K d v).value.map (a.remainder U true q)
  let neg := fun (m : C → Tape k (Fin a.width)) => a.passNeg h U (hu.trans hr) true q s d m
  let flt := fun (m : C → Tape k (Fin a.width)) => if positiveFault W' (a.code false) s (neg m) then (1:ℝ) else 0
  let nn := fun v : PassDraw C P a.width k N => loss (W'.filter (fun j => neg v.1 (a.code false j))) (out v)
  have hW' : W' = U ∩ W := a.allBad_restrict h R U hr hu false true q
  have hm' : W'.card ≤ M := (card_le_card (hW' ▸ inter_subset_right)).trans hm
  have hbad := a.positive_failure h bits i U (hu.trans hr) true q s k hw C hC d
  have hf : average (fun v : PassDraw C P a.width k N => flt v.1) ≤
      C.card * Real.exp (-(k:ℝ)*(s/(a.width:ℝ))/80) := by
    rw [Coarse.average_pair]
    change average (fun m => average (fun _ : Tape N P => flt m)) ≤ _
    simp_rw [average_const]
    exact hbad.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hC) (Real.exp_pos _).le)
  have hn : average nn ≤ lossBound P N K M :=
    a.pass_loss_mean h bits i U P (hu.trans hr) (hu.trans hp) hP true q s K hK hN C d M hm'
  have hpoint (v : PassDraw C P a.width k N) :
      loss W (out v) ≤ nn v + (4/3:ℝ)*Z.card + M*(ext+flt v.1) := by
    have ht : loss W (out v) ≤ M := (loss_le _).trans (by exact_mod_cast hm)
    have hnn := loss_nonneg (W'.filter (fun j => neg v.1 (a.code false j))) (out v)
    change 0 ≤ nn v at hnn
    have herr : 0 ≤ flt v.1 := by dsimp only [flt]; split <;> norm_num
    by_cases badO : a.overlapFault R W s
    · dsimp only [ext]; rw [if_pos badO]; split <;> nlinarith [mul_nonneg (by positivity : 0 ≤ (M:ℝ)) herr]
    by_cases bad₁ : positiveFault W (a.code true) s neg₁
    · dsimp only [ext]; rw [if_neg badO,if_pos bad₁]; nlinarith [mul_nonneg (by positivity : 0 ≤ (M:ℝ)) herr]
    by_cases bad₂ : positiveFault W' (a.code false) s (neg v.1)
    · simp only [ext,flt,if_neg badO,if_neg bad₁,if_pos bad₂,zero_add,mul_one]; linarith [show 0 ≤ (Z.card:ℝ) by positivity]
    simp only [ext,flt,if_neg badO,if_neg bad₁,if_neg bad₂,mul_zero,add_zero]
    cases he : (a.passReport h bits i U P (hu.trans hr) true q s K d v).value with
    | none => simp [nn,out,he,loss]
    | some r =>
      let V := a.remainder U true q r
      have hi : W ∩ V = W' ∩ V := by rw [hW']; ext j; have hh := show j ∈ V → j ∈ U from fun hj => a.remainder_subset U true q r hj; simp only [mem_inter]; tauto
      have ch := a.pair_charge h hr hu q s neg₁ (neg v.1) V badO bad₁ bad₂
      change 3*(W' ∩ V).card ≤ 3*((W'.filter (fun j => neg v.1 (a.code false j))) ∩ V).card + 4*Z.card at ch
      simp only [out,nn,he,Option.map_some,loss,← show V = a.remainder U true q r from rfl,hi]
      have ch' : (3:ℝ)*(W' ∩ V).card ≤ 3*((W'.filter (fun j => neg v.1 (a.code false j))) ∩ V).card + 4*Z.card := by exact_mod_cast ch
      linarith
  have hh := average_mono _ _ hpoint
  rw [average_add,average_add,average_const,average_mul,average_add,average_const] at hh
  exact hh.trans (add_le_add (add_le_add_right hn _) (mul_le_mul_of_nonneg_left (add_le_add_left hf _) (by positivity)))

end OptimalSorting.Incidences.Array
