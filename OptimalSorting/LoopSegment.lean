import GeneralizedSorting.QueryBlocks

namespace OptimalSorting
open GeneralizedSorting GeneralizedSorting.Machine QueryRAM

/-- A finite prefix of a while loop. Its last state may still have a nonempty
control register, allowing two recursively scheduled children to run in order. -/
inductive LoopSegment {N R : ℕ} (G : Input N) (oracle : Query G → Bool) (tape : ℕ → Fin 2)
    (cx cy cz guard : Fin R) (body : Block R) : Store R → ℕ → ℕ → Store R → ℕ → ℕ → ℕ → Prop
  | nil (s i q) : LoopSegment G oracle tape cx cy cz guard body s i q s i q 0
  | cons {s i q t j p u k v c d x y} (active : s guard=.pair x y)
      (first : BlockExec G oracle tape cx cy cz body s i q t j p c)
      (tail : LoopSegment G oracle tape cx cy cz guard body t j p u k v d) :
      LoopSegment G oracle tape cx cy cz guard body s i q u k v (1+c+d)

namespace LoopSegment
variable {N R : ℕ} {G : Input N} {oracle : Query G → Bool} {tape : ℕ → Fin 2}
  {cx cy cz guard : Fin R} {body : Block R} {s t u : Store R} {i j k q p v c d : ℕ}

theorem single {x y : Data} (active : s guard=.pair x y) (first : BlockExec G oracle tape cx cy cz body s i q t j p c) :
    LoopSegment G oracle tape cx cy cz guard body s i q t j p (1+c) := by
  exact .cons active first (.nil ..)

theorem append (first : LoopSegment G oracle tape cx cy cz guard body s i q t j p c)
    (tail : LoopSegment G oracle tape cx cy cz guard body t j p u k v d) :
    LoopSegment G oracle tape cx cy cz guard body s i q u k v (c+d) := by
  induction first with
  | nil => simpa using tail
  | cons a h _ ih => simpa only [Nat.add_assoc] using LoopSegment.cons a h (ih tail)

theorem close (seg : LoopSegment G oracle tape cx cy cz guard body s i q t j p c) (halt : t guard=.nil) :
    BlockExec G oracle tape cx cy cz (.loop guard body) s i q t j p (c+1) := by
  induction seg with
  | nil => exact .loop_nil halt
  | cons a h _ ih => simpa only [Nat.add_assoc] using BlockExec.loop_pair a h (ih halt)

end LoopSegment
end OptimalSorting
