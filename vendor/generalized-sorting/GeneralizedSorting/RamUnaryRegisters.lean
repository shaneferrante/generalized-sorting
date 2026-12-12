import GeneralizedSorting.RamBlocks
import GeneralizedSorting.RamHeap
import GeneralizedSorting.RamCompiledRun
import GeneralizedSorting.MachinePacking

namespace GeneralizedSorting.RAM
open Machine (Heap Represents Data)

/-- Three actual instructions per unary cell, then one final test. -/
def unaryRegisterLoop {R : ℕ} (cursor destination : Fin R) (start continuation : ℕ) : Program R :=
  [.branchZero cursor continuation (start + 1),
   .action (.load .right cursor cursor) (start + 2),
   .action (.increment destination destination) start]

theorem unaryRegisterLoop_steps {R : ℕ} (H : Heap) (p : Program R)
    (cursor destination : Fin R) (hd : cursor ≠ destination) (start continuation : ℕ)
    (hc : Contains p start (unaryRegisterLoop cursor destination start continuation))
    (n acc : ℕ) (s : State R)
    (hm : ∀ bank address, s.memory bank address = bankValue bank (H.fetch address))
    (hr : Represents H (s.regs cursor) (Data.unary n)) (ha : s.regs destination = acc) :
    ∃ out, Steps p (3 * n + 1) ⟨start, s⟩ ⟨continuation, out⟩ ∧
      out.regs cursor = 0 ∧ out.regs destination = acc + n ∧ out.memory = s.memory ∧
      ∀ i, i ≠ cursor → i ≠ destination → out.regs i = s.regs i := by
  have hp0 : p[start]? = some (.branchZero cursor continuation (start + 1)) := hc.head
  have hp1 : p[start + 1]? = some (.action (.load .right cursor cursor) (start + 2)) := hc.tail.head
  have hp2 : p[start + 2]? = some (.action (.increment destination destination) start) := by
    simpa only [Nat.add_assoc] using hc.tail.tail.head
  induction n generalizing acc s with
  | zero =>
    have hz : s.regs cursor = 0 := hr.zero_iff.mpr rfl
    refine ⟨s, ?_, hz, by simpa using ha, rfl, ?_⟩
    · exact Steps.succ (by simp [step, hp0, hz]) (Steps.zero _)
    · intro i hi hj; rfl
  | succ n ih =>
    have hz : s.regs cursor ≠ 0 := by
      intro h
      have hfalse := hr.zero_iff.mp h
      simp [Data.unary] at hfalse
    let loaded := (Op.load .right cursor cursor).apply s
    let mid := (Op.increment destination destination).apply loaded
    have hmem : mid.memory = s.memory := rfl
    have hr' : Represents H (mid.regs cursor) (Data.unary n) := by
      have hright := hr.right
      simpa [mid, loaded, Op.apply, hd, hm, bankValue, Data.unary, Data.right] using hright
    have ha' : mid.regs destination = acc + 1 := by
      simp [mid, loaded, Op.apply, hd.symm, ha]
    obtain ⟨out, he, hcur, hdst, hmemory, hframe⟩ := ih (acc + 1) mid
      (by simpa only [hmem] using hm) hr' ha'
    refine ⟨out, ?_, hcur, by omega, hmemory.trans hmem, ?_⟩
    · have hh := Steps.succ (s := ⟨start, s⟩) (t := ⟨start + 1, s⟩) (by simp [step, hp0, hz])
        (Steps.succ (t := ⟨start + 2, loaded⟩) (by simp [step, hp1, loaded])
          (Steps.succ (t := ⟨start, mid⟩) (by simp [step, hp2, mid]) he))
      convert hh using 1
    · intro i hic hid
      exact (hframe i hic hid).trans (by simp [mid, loaded, Op.apply, hic, hid])

def unaryRegisterCode {R : ℕ} (source cursor destination : Fin R) (start continuation : ℕ) : Program R :=
  [.action (.copy cursor source) (start + 1), .action (.zero destination) (start + 2)] ++
    unaryRegisterLoop cursor destination (start + 2) continuation

theorem unaryRegisterCode_steps {R : ℕ} (H : Heap) (p : Program R)
    (source cursor destination : Fin R) (hd : cursor ≠ destination) (start continuation : ℕ)
    (hc : Contains p start (unaryRegisterCode source cursor destination start continuation))
    (n : ℕ) (s : State R)
    (hm : ∀ bank address, s.memory bank address = bankValue bank (H.fetch address))
    (hr : Represents H (s.regs source) (Data.unary n)) :
    ∃ out, Steps p (3 * n + 3) ⟨start, s⟩ ⟨continuation, out⟩ ∧
      out.regs cursor = 0 ∧ out.regs destination = n ∧ out.memory = s.memory ∧
      ∀ i, i ≠ cursor → i ≠ destination → out.regs i = s.regs i := by
  have hp0 : p[start]? = some (.action (.copy cursor source) (start + 1)) := hc.head
  have hp1 : p[start + 1]? = some (.action (.zero destination) (start + 2)) := hc.tail.head
  have ht : Contains p (start + 2) (unaryRegisterLoop cursor destination (start + 2) continuation) := by
    simpa only [Nat.add_assoc] using hc.tail.tail
  let copied := (Op.copy cursor source).apply s
  let mid := (Op.zero destination).apply copied
  have hmem : mid.memory = s.memory := rfl
  obtain ⟨out, he, hcur, hdst, hmemory, hframe⟩ := unaryRegisterLoop_steps H p cursor destination hd
    (start + 2) continuation ht n 0 mid (by simpa only [hmem] using hm)
    (by simpa [mid, copied, Op.apply, hd] using hr) (by simp [mid, Op.apply])
  refine ⟨out, ?_, hcur, by simpa using hdst, hmemory.trans hmem, ?_⟩
  · have hh := Steps.succ (s := ⟨start, s⟩) (t := ⟨start + 1, copied⟩) (by simp [step, hp0, copied])
      (Steps.succ (t := ⟨start + 2, mid⟩) (by simp [step, hp1, mid]) he)
    convert hh using 1
  · intro i hic hid
    exact (hframe i hic hid).trans (by simp [mid, copied, Op.apply, hic, hid])

theorem unaryRegisterCode_length {R : ℕ} (source cursor destination : Fin R) (start continuation : ℕ) :
    (unaryRegisterCode source cursor destination start continuation).length = 5 := rfl

theorem unaryRegisterCode_words {R w B L : ℕ} (H : Heap) (p : Program R)
    (source cursor destination : Fin R) (hd : cursor ≠ destination) (start continuation : ℕ)
    (hc : Contains p start (unaryRegisterCode source cursor destination start continuation))
    (n : ℕ) (s : State R)
    (hm : ∀ bank address, s.memory bank address = bankValue bank (H.fetch address))
    (hr : Represents H (s.regs source) (Data.unary n))
    (hp : p.LabelBound L) (hL : L < 2 ^ w) (hb : s.Bounded B) (hB : B + (3 * n + 3) < 2 ^ w)
    (sw : WordConfig R w) (hw : WordConfigRep ⟨start, s⟩ sw) :
    ∃ tw, WordSteps (p.map (Instruction.toWords w)) (3 * n + 3) sw tw ∧
      tw.pc.val = continuation ∧ (tw.state.regs cursor).val = 0 ∧ (tw.state.regs destination).val = n ∧
      ∀ i, i ≠ cursor → i ≠ destination → (tw.state.regs i).val = s.regs i := by
  obtain ⟨out, he, hcur, hdst, _, hframe⟩ := unaryRegisterCode_steps H p source cursor destination hd
    start continuation hc n s hm hr
  obtain ⟨tw, ht, hrep⟩ := he.words hp hL hb hB sw hw
  refine ⟨tw, ht, hrep.1, (hrep.2.1 cursor).trans hcur, (hrep.2.1 destination).trans hdst, ?_⟩
  intro i hic hid
  exact (hrep.2.1 i).trans (hframe i hic hid)



end GeneralizedSorting.RAM

