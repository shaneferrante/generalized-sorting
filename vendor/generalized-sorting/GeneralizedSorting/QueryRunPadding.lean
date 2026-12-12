import GeneralizedSorting.QueryRamMachine

namespace GeneralizedSorting.QueryRAM

theorem run_stopped {N R : ℕ} (G : Input N) [DecidableRel G.Adj] (p : Program R)
    (oracle : Query G → Bool) (tape : ℕ → Fin 2) (s : Config R)
    (hs : step G p oracle tape s = none) (fuel : ℕ) : run G p oracle tape fuel s = s := by
  cases fuel <;> simp [run, hs]

theorem run_add {N R : ℕ} (G : Input N) [DecidableRel G.Adj] (p : Program R)
    (oracle : Query G → Bool) (tape : ℕ → Fin 2) (a b : ℕ) (s : Config R) :
    run G p oracle tape (a + b) s = run G p oracle tape b (run G p oracle tape a s) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih =>
    cases hs : step G p oracle tape s with
    | none => simp [run, hs, run_stopped G p oracle tape s hs, Nat.succ_add]
    | some t => simpa [run, hs, Nat.succ_add] using ih t

theorem Steps.run_at_le {N R n : ℕ} {G : Input N} [DecidableRel G.Adj] {p : Program R}
    {oracle : Query G → Bool} {tape : ℕ → Fin 2} {s t : Config R}
    (h : Steps G p oracle tape n s t) (fuel : ℕ) (hn : n ≤ fuel)
    (ht : step G p oracle tape t = none) : QueryRAM.run G p oracle tape fuel s = t := by
  have he : fuel = n + (fuel - n) := by omega
  rw [he, run_add, h.run, run_stopped G p oracle tape t ht]

theorem wordRun_stopped {N R w : ℕ} (G : Input N) [DecidableRel G.Adj] (p : WordProgram R w)
    (oracle : Query G → Bool) (tape : ℕ → Fin 2) (s : WordConfig R w)
    (hs : wordStep G p oracle tape s = none) (fuel : ℕ) : wordRun G p oracle tape fuel s = s := by
  cases fuel <;> simp [wordRun, hs]

theorem wordRun_add {N R w : ℕ} (G : Input N) [DecidableRel G.Adj] (p : WordProgram R w)
    (oracle : Query G → Bool) (tape : ℕ → Fin 2) (a b : ℕ) (s : WordConfig R w) :
    wordRun G p oracle tape (a + b) s = wordRun G p oracle tape b (wordRun G p oracle tape a s) := by
  induction a generalizing s with
  | zero => simp [wordRun]
  | succ a ih =>
    cases hs : wordStep G p oracle tape s with
    | none => simp [wordRun, hs, wordRun_stopped G p oracle tape s hs, Nat.succ_add]
    | some t => simpa [wordRun, hs, Nat.succ_add] using ih t

theorem WordSteps.run_at_le {N R w n : ℕ} {G : Input N} [DecidableRel G.Adj] {p : WordProgram R w}
    {oracle : Query G → Bool} {tape : ℕ → Fin 2} {s t : WordConfig R w}
    (h : WordSteps G p oracle tape n s t) (fuel : ℕ) (hn : n ≤ fuel)
    (ht : wordStep G p oracle tape t = none) : wordRun G p oracle tape fuel s = t := by
  have he : fuel = n + (fuel - n) := by omega
  rw [he, wordRun_add, h.run, wordRun_stopped G p oracle tape t ht]

end GeneralizedSorting.QueryRAM
