import OptimalSorting.PairedPassMachine
import OptimalSorting.PairWitnessRefinement

namespace OptimalSorting.ScreenedPairMachine
open Model Incidences Finset SampleCount PairParameters GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine SearchProgram.Layout PairSampling PairDrawMachine SamplerPairMachine FirstWitnessMachine
variable {n : ℕ} {G : Graph n}

def low {r : ℕ} (h : r≤64) : Fin r → Fin 64 := Fin.castLE h
theorem low_inj {r : ℕ} (h : r≤64) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 64 => j.val) e)
theorem frame {r : ℕ} (hr : r≤64) (b : Block r) (j : Fin 64) (hj : r≤j.val) : j∉(b.rename (low hr)).writes := by
  rw [Block.rename_writes]; rintro hmem
  obtain ⟨x,_,rfl⟩ := mem_image.mp hmem
  exact (Nat.not_le_of_gt x.isLt) hj

def setup : List (Op 64) := [.copy 63 1,.copy 54 39,.copy 55 38,.copy 56 47,.copy 57 41,.copy 58 46,
  .copy 59 49,.copy 60 50,.left 61 0,.right 62 0]
def finish : List (Op 64) := [.copy 0 47,.copy 1 63,.clear 2,.pair 2 2 2]
def both : Block 64 := .seq (.base (.pure (opsCode setup))) (.seq (PairedPassMachine.code.rename (low (by decide))) (.base (.pure (opsCode finish))))
def code (seed : Bool) : Block 64 := .seq ((screenBlock seed).rename (low (by decide))) (.branch 2 (.base (.pure .skip)) both)
def budget (seed : Bool) (n m D k l N t threshold cap : ℕ) :=
  screenBudget n m D k l N t cap seed+PairedPassMachine.budget n m D threshold k N (2*t)+34

theorem both_exec (a : Incidences.Array G) (A R : Finset ℕ) (ha : A⊆a.allSlots) (hR : R⊆A) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N quota t K cap : ℕ) (w : Draws a A k l N) (h : Hidden G)
    (s : Store 64) (args : Store 49) (hin : Args a A k l N args) (ctx : Context args (s ∘ low (by decide))) (ht : args 46 = Data.unary t)
    (harcs : args 47 = SplitMachine.arcs a) (hquota : s 49 = Data.unary quota) (hK : s 50 = Data.unary K)
    (h0 : s 0 = packet a A R hd hp w) (h1 : s 1 = Data.unary cap) (tape : ℕ → Fin 2) (i q : ℕ) :
    let z := PairedPassMachine.outcome a A R (hR.trans ha) hd quota t K w h
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 both s i q out i (q+z.queries) c ∧
      c≤PairedPassMachine.budget n a.edges.length a.width t k N quota+32 ∧ out 0 = SearchPassMachine.encode a z.value ∧
      out 1 = Data.unary cap ∧ out 2 = Data.bit true := by
  let d := opsRun setup s
  have he : Exec (opsCode setup) s d 21 := opsCode_exec ..
  have hh : PairedPassMachine.Inputs a A R hd hp quota t K w (d ∘ low (by decide)) := by
    constructor
    · exact (ctx 39 (by decide) (by decide)).trans hin.row
    · exact (ctx 38 (by decide) (by decide)).trans hin.col
    · exact (ctx 47 (by decide) (by decide)).trans harcs
    · exact (ctx 41 (by decide) (by decide)).trans hin.width
    · exact (ctx 46 (by decide) (by decide)).trans ht
    · exact hquota
    · exact hK
    · change (s 0).left = _
      rw [h0]; rfl
    · change (s 0).right = _
      rw [h0]; rfl
  obtain ⟨v,c,hv,hc,v47⟩ := PairedPassMachine.code_exec a A R ha hR hd hp quota t K w h _ hh tape i q
  obtain ⟨g,hg,r⟩ := hv.rename _ (low_inj _) d rfl
  have g63 := (hg.frame 63 (frame _ _ _ (by decide))).trans (show d 63 = Data.unary cap by simp [d,setup,opsRun,Op.apply,h1])
  let out := opsRun finish g
  have ho : Exec (opsCode finish) g out 9 := opsCode_exec ..
  exact ⟨out,_,BlockExec.seq (.base (.pure he i)) (BlockExec.seq hg (.base (.pure ho i))),by omega,
    by simpa [out,finish,opsRun,Op.apply] using (congrFun r 47).trans v47,by simp [out,finish,opsRun,Op.apply,g63],rfl⟩

def afterScreen (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width) (quota t K : ℕ)
    {k l N : ℕ} (scr : Draws a A k l N → Model.Run (Finset ℕ)) (sub : ∀ w, (scr w).value⊆A) (h : Hidden G) (w : Draws a A k l N) :=
  PairedPassMachine.outcome a A (scr w).value ((sub w).trans ha) hd quota t K w h

def total (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width) (quota t K : ℕ)
    {k l N : ℕ} (scr : Draws a A k l N → Model.Run (Finset ℕ)) (sub : ∀ w, (scr w).value⊆A) (h : Hidden G) (w : Draws a A k l N) :=
  (scr w).queries+(afterScreen a A ha hd quota t K scr sub h w).queries

theorem block_exec (seed : Bool) (a : Incidences.Array G) (A : Finset ℕ) (ha : A⊆a.allSlots) (hd : 0<a.width)
    (hp : (padding n a.width).Nonempty) (k l N t threshold K cap i q : ℕ)
    (hthreshold : seed = false → threshold=t) (h : Hidden G) (tape : ℕ → Fin 2) (s : Store 64) (args : Store 49)
    (hin : Args a A k (length seed l) N args) (hctx : Context args (s ∘ low (by decide))) (hcap : s 1 = Data.unary cap)
    (ht : args 46 = Data.unary threshold) (harcs : args 47 = SplitMachine.arcs a) (hquota : s 49 = Data.unary (2*t)) (hK : s 50 = Data.unary K) :
    let v := path a A hd hp k l N seed tape cap i
    let scr := screen a A ha hd t k l N h seed
    let sub := screen_sub a A ha hd t k l N h seed
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 (code seed)
      s i q out v.next (q+(v.value.map (total a A ha hd (2*t) threshold K scr sub h)).getD 0) c ∧
      c ≤ budget seed n a.edges.length a.width k l N t threshold cap ∧ out 1 = Data.unary v.cap ∧ out 2 = Data.bit v.value.isSome ∧
      ∀ w, v.value = some w → out 0 = SearchPassMachine.encode a (afterScreen a A ha hd (2*t) threshold K scr sub h w).value := by
  let v := path a A hd hp k l N seed tape cap i
  let scr := screen a A ha hd t k l N h seed
  obtain ⟨u,c,hu,hc,u1,u2,u0⟩ := screen_exec seed a A ha hd hp k l N t threshold cap i q hthreshold h tape
    (s ∘ low (by decide)) args hin hctx hcap ht harcs
  obtain ⟨f,hf,r⟩ := hu.rename _ (low_inj _) s rfl
  have h1 : f 1 = Data.unary v.cap := (congrFun r 1).trans u1
  have h2 : f 2 = Data.bit v.value.isSome := (congrFun r 2).trans u2
  have ctx : Context args (f ∘ low (by decide)) := fun j hj hj' =>
    (congrFun r j).trans ((hu.frame j (screen_writes seed j hj hj')).trans (hctx j hj hj'))
  dsimp only
  cases hv : v.value with
  | none =>
    simp only [← show v = path a A hd hp k l N seed tape cap i from rfl,hv,Option.map_none,Option.getD_none,Nat.add_zero] at hf ⊢
    have hnil : f 2 = .nil := by simpa [hv,Data.bit] using h2
    exact ⟨f,_,BlockExec.seq hf (BlockExec.branch_nil hnil (.base (.pure (Exec.skip f) _))),by unfold budget; omega,h1,hnil,by simp⟩
  | some w =>
    have hok : f 2 = Data.bit true := by simpa [hv] using h2
    obtain ⟨out,b,ho,hb,h0,h1',h2'⟩ := both_exec a A (scr w).value ha (screen_sub a A ha hd t k l N h seed w) hd hp k (length seed l) N (2*t) threshold K v.cap w h
      f args hin ctx ht harcs ((hf.frame 49 (frame _ _ _ (by decide))).trans hquota) ((hf.frame 50 (frame _ _ _ (by decide))).trans hK)
      ((congrFun r 0).trans (u0 w hv)) h1 tape v.next _
    simp only [← show v = path a A hd hp k l N seed tape cap i from rfl,hv,Option.map_some,Option.getD_some] at hf ⊢
    refine ⟨out,1+c+(1+b),?_,by unfold budget; omega,h1',h2',?_⟩
    · simpa only [total,afterScreen,Nat.add_assoc] using BlockExec.seq hf (BlockExec.branch_pair (a := .base (.pure .skip)) hok ho)
    · rintro _ ⟨⟩; exact h0

end OptimalSorting.ScreenedPairMachine
