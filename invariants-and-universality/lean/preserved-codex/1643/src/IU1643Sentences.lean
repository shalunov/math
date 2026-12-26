import IU1643ZFC

namespace InvariantsUniversality.FixedMoving.FOL
universe u
noncomputable section
open T F

/-- Bounded quantification over a carrier at variable k (before binding). -/
def over (k : ℕ) (p : F) := all (imp (mem (v 0) (v (k+1))) p)
def point (k : ℕ) (p : F) := ex (both (mem (v 0) (v (k+1))) p)
def selfMap (k f : ℕ) := over k (mem (app (v (f+1)) (v 0)) (v (k+1)))
def oneToOne (k f : ℕ) := over k (over (k+1)
  (imp (eq (app (v (f+2)) (v 1)) (app (v (f+2)) (v 0))) (eq (v 1) (v 0))))
def infiniteSet (k : ℕ) := ex (both (selfMap (k+1) 0) (both (oneToOne (k+1) 0)
  (point (k+1) (over (k+2) (neg (eq (app (v 2) (v 0)) (v 1)))))))

def mulT (a x y : T) := app (app a x) y
def table (k a : ℕ) := over k (over (k+1)
  (mem (mulT (v (a+2)) (v 1) (v 0)) (v (k+2))))

/-- Under the two innermost binders the indices are y, x, h, A, F, X. -/
def identityLaw (moving : Bool) :=
  let prod := mulT (v 3) (v 1) (v 0)
  over 3 (over 4 (eq (mulT (v 4) (app (v 2) (v 1)) (app (v 2) (v 0)))
    (if moving then app (v 2) prod else prod)))

/-- The free variable is X. There is one host F for all guest tables A.
For moving output, the map h must be injective and used on all three slots. -/
def universal (moving : Bool) := ex (both (table 1 0) (all (imp (table 2 0)
  (ex (both (selfMap 3 0) (both (if moving then oneToOne 3 0 else eq (v 0) (v 0))
    (identityLaw moving)))))))

/-- Closed sentences quantifying over all infinite sets.
False denotes a fixed output. True denotes a moving output. -/
def comparison (fromMoving : Bool) := all (imp (infiniteSet 0)
  (imp (universal fromMoving) (universal (!fromMoving))))

abbrev Z := ZFSet.{u}
def Endo (X h : Z.{u}) := ∀ x ∈ X, valAt h x ∈ X
def Inj (X h : Z.{u}) := ∀ x ∈ X, ∀ y ∈ X, valAt h x = valAt h y → x = y
def Inf (X : Z.{u}) := ∃ h, Endo X h ∧ Inj X h ∧ ∃ y ∈ X, ∀ x ∈ X, valAt h x ≠ y
def mul (a x y : Z.{u}) := valAt (valAt a x) y
def Closed (X a : Z.{u}) := ∀ x ∈ X, ∀ y ∈ X, mul a x y ∈ X
def Universal (X : Z.{u}) (b : Bool) := ∃ f, Closed X f ∧
  ∀ a, Closed X a → ∃ h, Endo X h ∧ (b = true → Inj X h) ∧
  ∀ x ∈ X, ∀ y ∈ X, mul f (valAt h x) (valAt h y) =
    (if b then valAt h (mul a x y) else mul a x y)

theorem sat_infinite (e : Env.{u}) :
    sat e (infiniteSet 0) ↔ Inf (e 0) := by
  simp only [infiniteSet,selfMap,oneToOne,point,over,sat_ex,sat_both,sat_neg,sat,ev,push]
  exact Iff.rfl

theorem sat_universal (e : Env.{u}) (b : Bool) :
    sat e (universal b) ↔ Universal (e 0) b := by
  cases b <;> simp [universal,table,selfMap,oneToOne,identityLaw,over,mulT,
    sat_ex,sat_both,sat,ev,push,Universal,Closed,Endo,Inj,mul]

theorem sat_comparison (e : Env.{u}) (b : Bool) :
    sat e (comparison b) ↔ ∀ X : Z.{u}, Inf X → Universal X b → Universal X (!b) := by
  simp only [comparison,sat,sat_infinite,sat_universal,push]

end
end InvariantsUniversality.FixedMoving.FOL
