import OptimalSorting.Scales

namespace OptimalSorting.Dense

structure Parts where
  pending : Finset ℕ
  extra : Finset ℕ
  deferred : Finset ℕ

def Partition (F : Finset ℕ) (P : Parts) : Prop :=
  P.pending ∪ P.extra ∪ P.deferred = F ∧ Disjoint P.pending P.extra ∧
    Disjoint P.pending P.deferred ∧ Disjoint P.extra P.deferred

structure Split where
  quota : Finset ℕ
  extra : Finset ℕ
  bulk : Finset ℕ

/-- Path numbers 2v and 2v+1 receive different fresh segments of a block tape. -/
def visit (step : ℕ → ℕ → Finset ℕ → Option Split) (sparse : Finset ℕ → Bool)
    (r v : ℕ) (F : Finset ℕ) : Option Parts :=
  match r with
  | 0 => some ⟨∅, ∅, F⟩
  | d+1 =>
    if sparse F then some ⟨∅, F, ∅⟩ else do
      let s ← step (d+1) v F
      let first ← visit step sparse d (2*v) s.bulk
      let second ← visit step sparse d (2*v+1) first.pending
      return ⟨s.quota ∪ second.pending, s.extra ∪ first.extra ∪ second.extra,
              first.deferred ∪ second.deferred⟩

theorem join_partition {F : Finset ℕ} {s : Split} {a b : Parts}
    (hf : Partition F ⟨s.quota,s.extra,s.bulk⟩)
    (ha : Partition s.bulk a) (hb : Partition a.pending b) :
    Partition F ⟨s.quota ∪ b.pending, s.extra ∪ a.extra ∪ b.extra, a.deferred ∪ b.deferred⟩ := by
  simp only [Partition, Finset.ext_iff, Finset.disjoint_left, Finset.mem_union] at *
  obtain ⟨hf,hf1,hf2,hf3⟩ := hf
  obtain ⟨ha,ha1,ha2,ha3⟩ := ha
  obtain ⟨hb,hb1,hb2,hb3⟩ := hb
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩ <;>
    specialize hf x <;> specialize ha x <;> specialize hb x <;>
    specialize hf1 (a := x) <;> specialize hf2 (a := x) <;> specialize hf3 (a := x) <;>
    specialize ha1 (a := x) <;> specialize ha2 (a := x) <;> specialize ha3 (a := x) <;>
    specialize hb1 (a := x) <;> specialize hb2 (a := x) <;> specialize hb3 (a := x) <;> grind (splits := 30)

/-- Every completed call returns disjoint edge sets and contracts its local return.
Both recursive invocations receive exactly the sets used by the draft. -/
theorem visit_spec (step : ℕ → ℕ → Finset ℕ → Option Split) (sparse : Finset ℕ → Bool)
    (hs : ∀ r v F s, step r v F = some s →
      Partition F ⟨s.quota,s.extra,s.bulk⟩ ∧ 4 * Q r * s.quota.card ≤ F.card)
    (r v : ℕ) (F : Finset ℕ) (P : Parts) (h : visit step sparse r v F = some P) :
    Partition F P ∧ 2 * Q r * P.pending.card ≤ F.card := by
  induction r generalizing v F P with
  | zero =>
    simp [visit] at h; subst P; simp [Partition]
  | succ r ih =>
    simp only [visit] at h
    split at h
    next => cases h; simp [Partition]
    next =>
      cases hs0 : step (r+1) v F with
      | none => simp [hs0] at h
      | some s =>
        cases ha0 : visit step sparse r (2*v) s.bulk with
        | none => simp [hs0, ha0] at h
        | some a =>
          cases hb0 : visit step sparse r (2*v+1) a.pending with
          | none => simp [hs0, ha0, hb0] at h
          | some b =>
            simp [hs0, ha0, hb0] at h
            subst P
            obtain ⟨hf, hquota⟩ := hs _ _ _ _ hs0
            obtain ⟨ha, hac⟩ := ih _ _ _ ha0
            obtain ⟨hb, hbc⟩ := ih _ _ _ hb0
            refine ⟨by simpa [Finset.union_assoc] using join_partition hf ha hb, ?_⟩
            have hbulk : s.bulk ⊆ F := by rw [← hf.1]; exact Finset.subset_union_right
            have hchild := (Nat.mul_le_mul_left (2*Q r) hbc).trans (hac.trans (Finset.card_le_card hbulk))
            have hu := Nat.mul_le_mul_left (4*Q (r+1)) (Finset.card_union_le s.quota b.pending)
            rw [Q_succ] at *
            dsimp only
            nlinarith

/-- After B preliminary calls and an accepted volume test the whole block contracts by Q. -/
theorem block_volume {f h x t q : ℕ} (hq : 4 ≤ q)
    (hh : q^2*h ≤ f) (hx : 4*q*x ≤ f) (ht : 2*q*t ≤ f) :
    q*(h+x+t) ≤ f := by
  have hh' : 4*q*h ≤ f := (Nat.mul_le_mul_right h
    (by nlinarith [Nat.mul_le_mul_right q hq] : 4*q ≤ q^2)).trans hh
  nlinarith

end OptimalSorting.Dense
