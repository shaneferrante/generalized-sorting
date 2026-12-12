import OptimalSorting.DrawWork

namespace OptimalSorting.DrawWork
open Model Finset FiniteProgram Incidences Incidences.Array PairParameters Phases Partial
variable {n : ℕ} {G : Graph n} {α : Type}

def seedLimit (n : ℕ) := (32*512^2*28)*(2*(n+1))^14*(n+2)
def sampleLimit (n : ℕ) := 1+n+n^2+2*n+2*n^2+2240*n*(n+2)+flagDraws+seedLimit n
def passLimit (H : ℕ) := H*(H*H)+H*H
def pairLimit (n : ℕ) :=
  let H := sampleLimit n
  H*(H+H*H)+(passLimit H+passLimit H)

theorem columns_work (C : Finset ℕ) (p : FiniteProgram G α) : work (columnsDraw C p) ≤ C.card*work p :=
  (map_bound ..).trans (vector_bound ..)

theorem pass_work (C P : Finset ℕ) (hp : P.Nonempty) (D k N H : ℕ) (hd : 0 < D)
    (hC : C.card ≤ H) (hP : P.card ≤ H) (hD : D ≤ H) (hk : k ≤ H) (hN : N ≤ H) :
    work (G := G) (passTapes C P hp D k N hd) ≤ passLimit H := by
  have hs : work (G := G) (fromSet P hp) ≤ H := (map_bound ..).trans ((slot_bound ..).le.trans hP)
  have hv := vector_bound (G := G) (slot D hd) k; rw [slot_bound] at hv
  apply (product_bound ..).trans
  apply Nat.add_le_add
  · exact (columns_work ..).trans (Nat.mul_le_mul hC (hv.trans (Nat.mul_le_mul hk hD)))
  · exact (vector_bound ..).trans (Nat.mul_le_mul hN hs)

theorem uniformPair_work (a : Incidences.Array G) {Ω : Type} (R P : Finset ℕ)
    (hr : R ⊆ a.allSlots) (hp : P.Nonempty) (q s K k N : ℕ) (hw : 0 < a.width)
    (sampler : FiniteProgram G Ω) (screen : Ω → Program G (Finset ℕ))
    (ha : a.edges.length ≤ n^2) (hD : a.width ≤ sampleLimit n) (hP : P.card ≤ sampleLimit n)
    (hk : k ≤ sampleLimit n) (hN : N ≤ sampleLimit n)
    (hs : work sampler ≤ sampleLimit n*(sampleLimit n+sampleLimit n*sampleLimit n)) :
    work (a.uniformPair R P hr hp q s K k N hw sampler screen) ≤ pairLimit n := by
  have hc (v : Bool) : (a.columns R v).card ≤ sampleLimit n := by
    have hh := (card_image_le (s := R) (f := a.code (!v))).trans (card_le_card hr)
    simp only [allSlots,card_range] at hh
    exact hh.trans (ha.trans (by unfold sampleLimit; omega))
  apply (onDraw_bound ..).trans ((product_bound ..).trans (Nat.add_le_add hs ?_))
  exact (product_bound ..).trans (Nat.add_le_add (pass_work _ _ hp _ _ _ _ hw (hc false) hP hD hk hN)
    (pass_work _ _ hp _ _ _ _ hw (hc true) hP hD hk hN))

theorem screen_work (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (hw : 0 < a.width)
    (ha : a.edges.length ≤ n^2) (hD : a.width ≤ sampleLimit n) (l : ℕ) (hl : l ≤ sampleLimit n) :
    let p := (slot (G := G) a.width hw)
    let C := a.columns R false
    let H := sampleLimit n
    work (columnsDraw C (p.vector l)) ≤ H*(H+H*H) ∧
    work (columnsDraw C (product p (p.vector l))) ≤ H*(H+H*H) := by
  let H := sampleLimit n
  let p := slot (G := G) a.width hw
  have hc : (a.columns R false).card ≤ H := by
    have hh := (card_image_le (s := R) (f := a.code (!false))).trans (card_le_card hr)
    simp only [allSlots,card_range] at hh
    exact hh.trans (ha.trans (by dsimp [H,sampleLimit]; omega))
  have hp : work p ≤ H := (slot_bound ..).le.trans hD
  have hv : work (p.vector l) ≤ H*H := (vector_bound p l).trans (Nat.mul_le_mul hl hp)
  exact ⟨(columns_work ..).trans (Nat.mul_le_mul hc (hv.trans (Nat.le_add_left ..))),
    (columns_work ..).trans (Nat.mul_le_mul hc ((product_bound ..).trans (Nat.add_le_add hp hv)))⟩

theorem ceil_self (x y : ℕ) : x ⌈/⌉ y ≤ x := by
  by_cases h : 0 < y
  · exact (ceilDiv_le_iff_le_mul h).mpr (Nat.le_mul_of_pos_left _ h)
  · simp [show y=0 by omega]

theorem L_upper (n : ℕ) : L n ≤ n+2 := (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_two_pow_self.le)

theorem input_limits {n D : ℕ} (hd : D ≤ n) (s u : ℕ) :
    D ≤ sampleLimit n ∧ (padding n D).card ≤ sampleLimit n ∧ maskDraws n D s ≤ sampleLimit n ∧
    trials n u ≤ sampleLimit n ∧ 2*n ≤ sampleLimit n ∧ flagDraws ≤ sampleLimit n := by
  have hp : (padding n D).card ≤ 2*n^2 := by
    simp only [padding,card_range]; rw [sq,← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hd
  have hm : maskDraws n D s ≤ 2240*n*(n+2) :=
    (ceil_self ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) (L_upper n))
  have ht : trials n u ≤ 2*n := ceil_self ..
  unfold sampleLimit; omega

theorem ordinary_work (a : Incidences.Array G) (hn : 0<n) (hw : 0<a.width)
    (ha : a.edges.length ≤ n^2) (hd : a.width ≤ n) (j : ℕ) (U : Restricted a.allSlots) :
    work (ordinaryStages a hw hn j U) ≤ pairLimit n := by
  let t := a.width/ordinaryDivisor
  have hh := input_limits hd t (denominator a.width (rateExponent j))
  apply uniformPair_work _ _ _ _ _ _ _ _ _ _ _ _ _ ha hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1
  exact (screen_work a U.val U.property hw ha hh.1 flagDraws hh.2.2.2.2.2).1

theorem seed_work (F : Finset (Edge G)) (pred : Edge G → Bool) (D q M : ℕ)
    (hd : 0<D) (hn : 0<n) (hD : D ≤ n) (hM : M ≤ (2*(n+1))^7) :
    work (DenseNode.activeFilter F pred D q M hd hn) ≤ pairLimit n := by
  let a := predictArray F pred D
  have ha : a.edges.length ≤ n^2 := by change (edgeList F).length ≤ _; rw [edgeList_length]; exact edge_count F
  have hh := input_limits hD (seedQuota D M) 1
  have hl : seedDraws n M ≤ sampleLimit n := by
    have hpow := Nat.pow_le_pow_left hM 2
    rw [← pow_mul] at hpow
    have hv : seedDraws n M ≤ seedLimit n := Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow) (L_upper n)
    exact hv.trans (Nat.le_add_left ..)
  apply (map_bound ..).trans
  apply uniformPair_work a _ _ _ _ _ _ _ _ _ _ _ _ ha hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.2.1
  exact (screen_work a _ (Subset.refl _) hd ha hh.1 _ hl).2

end OptimalSorting.DrawWork
