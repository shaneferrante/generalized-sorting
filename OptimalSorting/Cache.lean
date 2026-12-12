import OptimalSorting.Model

/-! Apply one public answer cache to an entire comparison program, including its fallback. -/
namespace OptimalSorting.Model
open Finset
variable {n : ℕ} {G : Graph n} {α : Type}

abbrev Cache (G : Graph n) := List (Edge G × Bool)

def cached : Program G α → Cache G → Program G α
  | .done x, _ => .done x
  | .coin next, c => .coin fun b => cached (next b) c
  | .ask e next, c =>
    match c.lookup e with
    | some b => cached (next b) c
    | none => .ask e fun b => cached (next b) ((e,b)::c)

def sound (h : Hidden G) (c : Cache G) := ∀ e b, c.lookup e = some b → b = h.answer e

theorem sound_cons (h : Hidden G) (c : Cache G) (hc : sound h c) (e : Edge G) :
    sound h ((e,h.answer e)::c) := by
  intro f b he
  by_cases heq : f = e
  · subst f; simpa using he.symm
  · exact hc _ _ (by simpa only [List.lookup_cons,beq_eq_false_iff_ne.mpr heq] using he)

def remaining (c : Cache G) := G.edges.attach.toFinset.filter fun e => (c.lookup e).isNone

theorem remaining_cons (c : Cache G) (e : Edge G) (b : Bool) (he : c.lookup e = none) :
    (remaining ((e,b)::c)).card+1 = (remaining c).card := by
  have hin : e ∈ remaining c := by simp [remaining,he]
  have heq : remaining ((e,b)::c) = (remaining c).erase e := by
    ext f
    by_cases hf : f = e
    · subst f; simp [remaining]
    · simp only [remaining,mem_filter,mem_erase,List.lookup_cons,beq_eq_false_iff_ne.mpr hf]
      simp [hf]
  rw [heq,card_erase_of_mem hin]
  have := card_pos.mpr ⟨_,hin⟩
  omega

theorem cached_run (h : Hidden G) (tape : ℕ → Bool) (program : Program G α) (i : ℕ)
    (c : Cache G) (hc : sound h c) :
    let r := run h tape program i
    let s := run h tape (cached program c) i
    s.value = r.value ∧ s.bits = r.bits ∧ s.queries ≤ r.queries ∧ s.queries ≤ (remaining c).card := by
  induction program generalizing i c with
  | done x => simp [run,cached]
  | coin next ih => exact ⟨(ih _ _ c hc).1,congrArg (·+1) (ih _ _ c hc).2.1,(ih _ _ c hc).2.2⟩
  | ask e next ih =>
    cases he : c.lookup e with
    | some b =>
      have hb := hc e b he
      subst b
      obtain ⟨hv,hb,hq,hr⟩ := ih (h.answer e) i c hc
      simpa [run,cached,he] using And.intro hv (And.intro hb (And.intro (Nat.le_succ_of_le hq) hr))
    | none =>
      obtain ⟨hv,hb,hq,hr⟩ := ih (h.answer e) i _ (sound_cons h c hc e)
      have hm := remaining_cons c e (h.answer e) he
      simp only [cached,he,run]
      exact ⟨hv,hb,Nat.succ_le_succ hq,by omega⟩

theorem cached_empty (h : Hidden G) (tape : ℕ → Bool) (program : Program G α) (i : ℕ) :
    let r := run h tape program i
    let s := run h tape (cached program []) i
    s.value = r.value ∧ s.bits = r.bits ∧ s.queries ≤ min r.queries G.edges.length := by
  obtain ⟨hv,hb,hq,hr⟩ := cached_run h tape program i [] (by simp [sound])
  exact ⟨hv,hb,le_min hq (hr.trans (by simpa [remaining] using List.toFinset_card_le G.edges.attach))⟩

end OptimalSorting.Model
