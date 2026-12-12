import GeneralizedSorting.QueryBlockRename
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Insert a physical query cutoff in a machine block, including its nested
loops. The two extra registers hold the remaining allowance and a live flag.
A failed request clears the flag before issuing an oracle instruction. -/
namespace OptimalSorting.HighProbability.GuardMachine
open GeneralizedSorting Machine QueryRAM
variable {R N : ℕ}
def old : Fin R → Fin (R+2) := Fin.castLE (by omega)
def remaining : Fin (R+2) := ⟨R,by omega⟩
def live : Fin (R+2) := ⟨R+1,by omega⟩

private theorem injective : Function.Injective (old (R:=R)) := fun _ _ e => Fin.ext (congrArg (fun j : Fin (R+2) => j.val) e)
private theorem apart (r : Fin R) : old r ≠ remaining ∧ old r ≠ live := by
  constructor <;> intro eq <;> have e := congrArg Fin.val eq <;> simp [old,remaining,live] at e <;> omega
private theorem different : (live : Fin (R+2)) ≠ remaining := fun eq => by have := congrArg Fin.val eq; simp [live,remaining] at this

private def clear (r : Fin (R+2)) : Block (R+2) := .base (.pure (.op (.clear r)))
private def skip : Block (R+2) := .base (.pure .skip)

def guard : Block R → Block (R+2)
  | .base b => .base (b.rename old)
  | .ask u v r => .branch remaining (clear live)
      (.seq (.base (.pure (.op (.right remaining remaining)))) (.ask (old u) (old v) (old r)))
  | .seq a b => .seq (guard a) (.branch live skip (guard b))
  | .branch r a b => .branch (old r) (guard a) (guard b)
  | .loop r a => .loop (old r) (.seq (guard a) (.branch live (clear (old r)) skip))

/-- After exhaustion the bit cursor is a prefix of the unguarded run. On success
the bit cursor and every original register agree exactly. -/
def Returns (bound : ℕ) (s : Store R) (oa ob q : ℕ) (out : Store (R+2)) (j : ℕ) :=
  if q ≤ bound then out ∘ old = s ∧ out remaining = Data.unary (bound-q) ∧ out live = Data.bit true ∧ j=ob
  else out remaining = .nil ∧ out live = .nil ∧ oa≤j ∧ j≤ob

private theorem earlier {B oa ob oc q j : ℕ} {t : Store R} {u : Store (R+2)}
    (h : oa ≤ ob) (ok : Returns B t ob oc q u j) : Returns B t oa oc q u j := by
  unfold Returns at *
  split at ok
  next yes => rw [if_pos yes]; exact ok
  next no => rw [if_neg no]; exact ⟨ok.1,ok.2.1,h.trans ok.2.2.1,ok.2.2.2⟩

variable {G : Input N} {oracle : Query G → Bool} {tape : ℕ → Fin 2} {c x y : Fin R}
variable {p : Block R} {s t : Store R} {oa ob qa qb cost : ℕ}

private theorem keep_original {f : RandomRAM.Block R} {u v : Store (R+2)} {i j k : ℕ}
    (he : RandomRAM.BlockExec tape (f.rename old) u i v j k) :
    v remaining = u remaining ∧ v live = u live := by
  constructor <;> apply he.frame <;> rw [RandomRAM.Block.rename_writes] <;>
    rintro hm <;> obtain ⟨r,_,eq⟩ := Finset.mem_image.mp hm
  · exact (apart r).1 eq
  · exact (apart r).2 eq

theorem guard_exec (he : BlockExec G oracle tape c x y p s oa qa t ob qb cost)
    (B : ℕ) (start : qa ≤ B) (u : Store (R+2)) (orig : u ∘ old = s)
    (gas : u remaining = Data.unary (B-qa)) (alive : u live = Data.bit true) :
    ∃ out j d, BlockExec G oracle tape (old c) (old x) (old y) (guard p) u oa qa out j (min qb B) d ∧
      d ≤ 8*cost ∧ Returns B t oa ob qb out j := by
  induction he generalizing u with
  | base e =>
    obtain ⟨v,hv,rep⟩ := e.rename old injective u orig
    have keep := keep_original hv
    rw [min_eq_left start]
    exact ⟨v,_,_,.base hv,by omega,by simp [Returns,start,rep,keep.1.trans gas,keep.2.trans alive]⟩
  | ask q a b r st i calls hu hv hz hvs hrs =>
    by_cases left : calls < B
    · obtain ⟨n,hleft⟩ := Nat.exists_eq_succ_of_ne_zero (show B-calls ≠ 0 by omega)
      have pos : u remaining = .pair .nil (Data.unary n) := by rw [gas,hleft]; rfl
      let v := (Op.right (remaining : Fin (R+2)) remaining).apply u
      have dec : Exec (.op (.right remaining remaining)) u v 1 := .op _ _
      have rep : v ∘ old = st := by
        funext k; exact (dec.frame _ (by simpa [Code.writes,Op.destination] using (apart k).1)).trans (congrFun orig k)
      have src := BlockExec.ask (oracle:=oracle) (tape:=tape) (c:=c) (x:=x) (y:=y) q a b r st i calls hu hv hz hvs hrs
      obtain ⟨z,ask,zs⟩ := src.rename old injective v rep
      have g : z remaining = Data.unary (B-(calls+1)) := by
        have keep := ask.frame remaining (by simpa [Block.rename,Block.writes] using (apart r).1.symm)
        rw [keep]; change (v remaining) = _
        simp [v,Op.apply,pos,Data.right,show B-(calls+1)=n by omega]
      have zlive : z live = Data.bit true := (ask.frame _ (by simpa [Block.rename,Block.writes] using (apart r).2.symm)).trans
        ((dec.frame _ (by simpa [Code.writes,Op.destination] using different (R:=R))).trans alive)
      have hle : calls+1 ≤ B := left
      rw [min_eq_left hle]
      exact ⟨z,i,_,.branch_pair pos (.seq (.base (.pure dec i)) ask),by omega,by simp [Returns,hle,zs,g,zlive]⟩
    · have equal : calls=B := by omega
      have empty : u remaining = .nil := by simp [gas,equal,Data.unary]
      let z := (Op.clear (live : Fin (R+2))).apply u
      have abort : Exec (.op (.clear live)) u z 1 := .op _ _
      have above : ¬calls+1 ≤ B := by omega
      rw [min_eq_right (by omega : B ≤ calls+1),← equal]
      exact ⟨z,i,_,.branch_nil empty (.base (.pure abort i)),by omega,by
        simp [Returns,z,Op.apply,different.symm,empty]⟩
  | @seq a b s mid t oa ob oc qa qb qc ca cb ha hb iha ihb =>
    obtain ⟨v,j,da,ea,ta,va⟩ := iha start u orig gas alive
    have ord := hb.resource_bounds
    by_cases first : qb ≤ B
    · rw [Returns,if_pos first] at va
      obtain ⟨rep,gas',flag,rfl⟩ := va
      rw [min_eq_left first] at ea
      obtain ⟨out,j,d,eb,tb,vr⟩ := ihb first v rep gas' flag
      refine ⟨out,j,_,.seq ea (.branch_pair flag eb),by omega,?_⟩
      exact earlier ha.resource_bounds.1 vr
    · have exceeds : ¬qc≤B := by omega
      rw [Returns,if_neg first] at va
      rw [min_eq_right (by omega : B≤qb)] at ea
      rw [min_eq_right (by omega : B≤qc)]
      exact ⟨v,j,_,.seq ea (.branch_nil va.2.1 (.base (.pure (.skip v) j))),by omega,by
        simp only [Returns,exceeds,if_false]; exact ⟨va.1,va.2.1,va.2.2.1,va.2.2.2.trans ord.1⟩⟩
  | @branch_nil r a b s t oa ob qa qb cost hz e ih =>
    obtain ⟨v,j,d,ev,cap,ret⟩ := ih start u orig gas alive
    exact ⟨v,j,_,.branch_nil ((congrFun orig r).trans hz) ev,by omega,ret⟩
  | @branch_pair r a b s t l z oa ob qa qb cost hz e ih =>
    obtain ⟨v,j,d,ev,cap,ret⟩ := ih start u orig gas alive
    exact ⟨v,j,_,.branch_pair ((congrFun orig r).trans hz) ev,by omega,ret⟩
  | @loop_nil r body s i q hz =>
    rw [min_eq_left start]
    exact ⟨u,i,1,.loop_nil ((congrFun orig r).trans hz),by decide,by simp [Returns,start,orig,gas,alive]⟩
  | @loop_pair r body s mid t l z oa ob oc qa qb qc cb ct hz hb ht ihb iht =>
    obtain ⟨v,j,db,eb,tb,vr⟩ := ihb start u orig gas alive
    have ord := ht.resource_bounds
    have initial := (congrFun orig r).trans hz
    by_cases first : qb ≤ B
    · rw [Returns,if_pos first] at vr
      obtain ⟨rep,gas',flag,rfl⟩ := vr
      rw [min_eq_left first] at eb
      obtain ⟨out,j,d,et,tt,ret⟩ := iht first v rep gas' flag
      refine ⟨out,j,1+(1+db+(1+1))+d,.loop_pair initial (.seq eb (.branch_pair flag (.base (.pure (.skip v) _)))) et,by omega,?_⟩
      exact earlier hb.resource_bounds.1 ret
    · have exceeds : ¬qc≤B := by omega
      rw [Returns,if_neg first] at vr
      rw [min_eq_right (by omega : B≤qb)] at eb
      rw [min_eq_right (by omega : B≤qc)]
      let f := (Op.clear (old r)).apply v
      have clr : Exec (.op (.clear (old r))) v f 1 := .op _ _
      refine ⟨f,j,_,.loop_pair initial (.seq eb (.branch_nil vr.2.1 (.base (.pure clr j)))) (.loop_nil (by simp [f,Op.apply])),by omega,?_⟩
      simp only [Returns,exceeds,if_false]
      exact ⟨(clr.frame _ (by simpa [Code.writes,Op.destination] using (apart r).1.symm)).trans vr.1,
        (clr.frame _ (by simpa [Code.writes,Op.destination] using (apart r).2.symm)).trans vr.2.1,vr.2.2.1,vr.2.2.2.trans ord.1⟩

/-- The compiled bounded-word block really halts with the clipped physical count. -/
theorem guard_words [DecidableRel G.Adj] (he : BlockExec G oracle tape c x y p s oa qa t ob qb cost)
    (B fuel : ℕ) (start : qa≤B) (enough : cost≤fuel) (u : Store (R+2)) (orig : u ∘ old = s)
    (gas : u remaining = Data.unary (B-qa)) (alive : u live = Data.bit true)
    (distinct : c≠x ∧ c≠y ∧ x≠y) (heap : HeapState (R+2)) (rep : StoreRep heap u) (bounded : heap.heap.Bounded) :
    let z := (guard p).wordResult G (old c) (old x) (old y) heap (8*fuel) oracle tape oa qa
    z.value.pc.val = (guard p).codeSize ∧ z.queries = min qb B ∧
      ∃ w f, RAM.WordRep (RAM.encodeHeap w) z.value.state ∧ StoreRep w f ∧ Returns B t oa ob qb f z.nextBit := by
  obtain ⟨f,j,d,hf,hd,result⟩ := guard_exec he B start u orig gas alive
  obtain ⟨pc,hi,hq,w,hw,hr⟩ := hf.compile_words ⟨injective.ne distinct.1,injective.ne distinct.2.1,injective.ne distinct.2.2⟩
    heap rep bounded (8*fuel) (hd.trans (Nat.mul_le_mul_left _ enough))
  exact ⟨pc,hq,w,f,hw,hr,hi ▸ result⟩

/-- Inserting query guards preserves polynomial weighted instruction time for a
fixed block with polynomial fuel and an incoming heap of polynomial length. -/
theorem guard_time (p : Block R) (F H : Polynomial ℕ) :
    ∃ P : Polynomial ℕ, ∀ n (heap : HeapState (R+2)), heap.heap.length ≤ H.eval n →
    let f := 8*F.eval n
    RAM.weightedInstructionBudget (RAM.wordWidth ((guard p).compilationBound heap f)) (8*f) ≤ P.eval n := by
  let f := 8*F
  refine ⟨8*f*(H+8*f+Polynomial.C ((guard p).codeSize+R+6)),?_⟩
  intro n heap hH
  have width : RAM.wordWidth ((guard p).compilationBound heap (8*F.eval n))+1 ≤
      heap.heap.length+8*(8*F.eval n)+((guard p).codeSize+R+6) := by
    have hl := Nat.log2_le_self ((guard p).compilationBound heap (8*F.eval n))
    unfold RAM.wordWidth; dsimp only [Block.compilationBound] at hl ⊢; omega
  simp only [f,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_C]
  exact Nat.mul_le_mul_left _ (width.trans (by gcongr))

end OptimalSorting.HighProbability.GuardMachine
