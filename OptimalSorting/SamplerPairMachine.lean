import OptimalSorting.WitnessMachine
import OptimalSorting.SamplerProduct

namespace OptimalSorting.SamplerPairMachine
open GeneralizedSorting GeneralizedSorting.Machine RandomRAM VectorDraw SamplerProduct
variable {α β : Type}

/-- The comparator-free sampler calls share fixed input registers, the next
rejection cap (1), a success bit (2), a result pointer (0), and a stack (48). -/
def Context (args s : Store 49) := ∀ j : Fin 49, 38 ≤ j.val → j.val < 48 → s j = args j
def Implements (tape : ℕ → Fin 2) (args : Store 49) (code : Block 49) (step : Step α)
    (encode : α → Data) (cost : ℕ → ℕ) := ∀ cap i s, Context args s → s 1 = Data.unary cap →
    let v := step cap i
    ∃ out c, BlockExec tape code s i out v.next c ∧ c ≤ cost cap ∧ Context args out ∧ out 48 = s 48 ∧
      out 1 = Data.unary v.cap ∧ out 2 = Data.bit v.value.isSome ∧
      ∀ w, v.value = some w → out 0 = encode w

def joinFinish : List (Op 49) := [.left 3 48,.right 48 48,.pair 0 3 0]
def join (a b : Block 49) : Block 49 := .seq a (.branch 2 (.pure .skip)
  (.seq (.pure (.op (.pair 48 0 48))) (.seq b (.pure (opsCode joinFinish)))))
def joinCost (a b : ℕ → ℕ) (N : ℕ) (cap : ℕ) := a cap+b (cap+N)+14

theorem join_mono {a b : ℕ → ℕ} (ha : Monotone a) (hb : Monotone b) (N : ℕ) : Monotone (joinCost a b N) := by
  intro i j h; unfold joinCost; gcongr <;> first | apply ha h | apply hb; omega

theorem frame_ops {r : ℕ} (ops : List (Op r)) (j : Fin r) (hj : ∀ op∈ops, op.destination ≠ j) :
    j ∉ (opsCode ops).writes := by
  induction ops with
  | nil => simp [opsCode,Code.writes]
  | cons o os ih =>
    have hh := hj o (by simp)
    simp [opsCode,Code.writes,Ne.symm hh,ih (fun op hop => hj _ (.tail _ hop))]

theorem join_impl {tape : ℕ → Fin 2} {args : Store 49} {a b : Block 49} {p : Step α} {q : Step β}
    {f : α → Data} {g : β → Data} {A B : ℕ → ℕ} {N : ℕ} (ha : Implements tape args a p f A)
    (hb : Implements tape args b q g B) (hp : CapBound p N) (hB : Monotone B) :
    Implements tape args (join a b) (both p q) (fun z => Data.pair (f z.1) (g z.2)) (joinCost A B N) := by
  intro cap i s hctx h1
  let x := p cap i
  let y := q x.cap x.next
  obtain ⟨d,c,hd,hc,hdctx,hd48,hd1,hd2,hd0⟩ := ha cap i s hctx h1
  change d 2 = Data.bit x.value.isSome at hd2
  cases hx : x.value with
  | none =>
    have hnil : d 2 = .nil := by simpa [hx,Data.bit] using hd2
    simp only [both,← show x = p cap i from rfl,hx,Option.isSome_none]
    exact ⟨d,_,BlockExec.seq hd (BlockExec.branch_nil hnil (.pure (Exec.skip d) _)),by unfold joinCost; omega,
      hdctx,hd48,hd1,hnil,by simp⟩
  | some u =>
    have hok : d 2 = Data.bit true := by simpa [hx] using hd2
    let e := (Op.pair (48 : Fin 49) 0 48).apply d
    have he : Exec (.op (.pair 48 0 48)) d e 1 := Exec.op _ _
    have hctx' : Context args e := by
      intro j h38 h48
      exact (he.frame j (by simp [Code.writes,Op.destination]; exact Fin.ne_of_lt (show j<48 from h48))).trans (hdctx j h38 h48)
    obtain ⟨z,l,hz,hl,hzctx,hz48,hz1,hz2,hz0⟩ := hb x.cap x.next e hctx' ((he.frame 1 (by decide)).trans hd1)
    have hstack : z 48 = .pair (f u) (s 48) := hz48.trans (by simp [e,Op.apply,hd48,hd0 u hx])
    let out := opsRun joinFinish z
    have ho : Exec (opsCode joinFinish) z out 7 := opsCode_exec ..
    have hbnd := hB (hp cap i)
    have hregs (j : Fin 49) (h38 : 38 ≤ j.val) (h48 : j.val < 48) : out j = z j := by
      apply ho.frame
      apply frame_ops
      intro op hop; simp [joinFinish] at hop
      rcases hop with rfl | rfl | rfl <;> intro h <;> have := congrArg Fin.val h <;> simp [Op.destination] at this <;> omega
    simp only [both,← show x = p cap i from rfl,hx,← show y = q x.cap x.next from rfl]
    refine ⟨out,_,BlockExec.seq hd (BlockExec.branch_pair hok (BlockExec.seq (.pure he _)
      (BlockExec.seq hz (.pure ho _)))),by unfold joinCost; dsimp [x] at hl; omega,
      fun j hlo hhi => (hregs j hlo hhi).trans (hzctx j hlo hhi),by simp [out,joinFinish,opsRun,Op.apply,hstack,Data.right],
      (ho.frame 1 (by decide)).trans hz1,by simpa using (ho.frame 2 (by decide)).trans hz2,?_⟩
    intro v hv; obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp hv
    simp [out,joinFinish,opsRun,Op.apply,hstack,Data.left,hz0 w hw]

end OptimalSorting.SamplerPairMachine
