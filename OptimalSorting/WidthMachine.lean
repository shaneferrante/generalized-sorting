import OptimalSorting.OrderArcMachine
import GeneralizedSorting.MachineDivision

namespace OptimalSorting.WidthMachine
open GeneralizedSorting.Machine

def lenRegs : Fin 3 → Fin 19 := Fin.castLE (by decide)
def divRegs : Fin 6 → Fin 19 := Fin.castLE (by decide)
theorem len_inj : Function.Injective lenRegs := by decide
theorem div_inj : Function.Injective divRegs := by decide

/-- Count the pending list directly, starting the counter at the vertex count.
Remove one successor from the sum before dividing. -/
def init : List (Op 19) := [.copy 0 8,.copy 1 7,.clear 2]
def inputs : List (Op 19) := [.right 0 1,.copy 1 7]

def code : Code 19 := .seq (opsCode init) (.seq (lengthLoop.rename lenRegs)
  (.seq (opsCode inputs) (.seq (divisionCode.rename divRegs) (.op (.copy 11 4)))))

def budget (n m : ℕ) := 4*m+13*(m+n)+30

theorem code_exec (xs : List Data) (n : ℕ) (s : Store 19) (h8 : s 8 = Data.list xs)
    (h7 : s 7 = Data.unary n) :
    ∃ t c, Exec code s t c ∧ c ≤ budget n xs.length ∧ t 11 = Data.unary (xs.length ⌈/⌉ n) := by
  let a := opsRun init s
  have ha : Exec (opsCode init) s a 7 := opsCode_exec ..
  obtain ⟨u,hu,_,hu1,_⟩ := lengthLoop_exec xs n (a ∘ lenRegs)
    (by simpa [lenRegs,a,init,opsRun,Op.apply] using h8)
    (by simpa [lenRegs,a,init,opsRun,Op.apply] using h7) (by rfl)
  obtain ⟨b,hb,hr⟩ := hu.rename _ len_inj a rfl
  have h1 : b 1 = Data.unary (n+xs.length) := (congrFun hr 1).trans hu1
  have hb7 := (hb.frame 7 (by decide)).trans ((ha.frame 7 (by decide)).trans h7)
  let d := opsRun inputs b
  have hd : Exec (opsCode inputs) b d 5 := opsCode_exec ..
  have hright (k : ℕ) : (Data.unary k).right = Data.unary (k-1) := by cases k <;> rfl
  obtain ⟨z,c,hz,hc,h4,_,_⟩ := divisionCode_exec (xs.length+n-1) n (d ∘ divRegs)
    (by simp [divRegs,d,inputs,opsRun,Op.apply,h1,hright,Nat.add_comm])
    (by simp [divRegs,d,inputs,opsRun,Op.apply,hb7])
  obtain ⟨f,hf,hrep⟩ := hz.rename _ div_inj d rfl
  have hf4 : f 4 = Data.unary (xs.length ⌈/⌉ n) := (congrFun hrep 4).trans h4
  exact ⟨_,_,Exec.seq ha (Exec.seq hb (Exec.seq hd (Exec.seq hf (Exec.op (.copy 11 4) f)))),
    by unfold budget; omega,by simpa [Op.apply] using hf4⟩

end OptimalSorting.WidthMachine
