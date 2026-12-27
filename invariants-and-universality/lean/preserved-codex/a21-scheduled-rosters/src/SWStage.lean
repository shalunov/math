import GRRoster

/-! One prescribed finite transition. The two cardinality equalities cast the
actual old and output row types. The only input on the digit code is injectivity. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Scheduled
open Graded

structure Stage (n : ℕ) (a : Angle) (s : Pos) where
  r : ℕ
  u : ℕ
  step : u = r ∨ u = r+1
  b : ℕ
  B : ℕ
  hb : 2 ≤ b
  hB : 2 ≤ B
  evenB : Even B
  ratio : Pos
  oldEq : s.val = b^(r+1)
  newEq : s.val*ratio.val = B^(u+1)
  J₀ : Pos
  p : ℕ
  hp : 2 ≤ p
  L : Pos
  digit : Fin B ↪ (Fin L.val → Fin b)

namespace Stage
variable {n : ℕ} {a : Angle} {s : Pos} (S : Stage n a s)

abbrev Row := Fin (s.val*S.ratio.val)

def old : Roster (Fin s.val) S.b (S.r+1) :=
  ⟨by have := S.hb; omega,(finCongr S.oldEq).trans finFunctionFinEquiv.symm⟩

def nextRows : Roster S.Row S.B (S.u+1) :=
  ⟨by have := S.hB; omega,(finCongr S.newEq).trans finFunctionFinEquiv.symm⟩

theorem even : Even (s.val*S.ratio.val) := by
  rw [S.newEq,pow_succ]
  exact S.evenB.mul_left _

theorem wide : S.r+1 ≤ S.u+1 := by have := S.step; omega

def J := Twist.blocks n a.q * S.J₀.val
def N := 2*S.p^2
def unitSize := S.L.val * (s.val*s.val)
def c : Pos := ⟨S.J₀.val*(2*S.p^2*S.L.val*s.val^2),by
  have := S.J₀.property
  have := S.hp
  have := S.L.property
  have := s.property
  positivity⟩
def k := Twist.blocks n a.q * S.c.val

theorem blocks_pos : 0 < Twist.blocks n a.q :=
  Nat.mul_pos (pow_pos (by decide) _) a.pos

theorem groups_pos : 0 < S.J := Nat.mul_pos blocks_pos S.J₀.property

theorem unit_pos : 0 < S.unitSize :=
  Nat.mul_pos S.L.property (Nat.mul_pos s.property s.property)

theorem mult : s.val^2 ∣ S.c.val :=
  dvd_mul_of_dvd_right (dvd_mul_left _ _) _

theorem columns : S.k = S.J * (S.N * S.unitSize) := by
  unfold k J N unitSize c
  dsimp only
  ring

theorem grid_dvd : 2*S.J*S.p^2 ∣ S.k := by
  refine ⟨S.unitSize,?_⟩
  rw [S.columns,N]
  ring

theorem multiplicity : S.k / s.val = S.J * S.N * S.L.val * s.val := by
  apply Nat.div_eq_of_eq_mul_right s.property
  rw [S.columns,unitSize]
  ring

end Stage
end ToralAbC.Nested.Scheduled
