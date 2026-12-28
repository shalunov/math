import OrdinaryGround1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative

open IU16410 (Sets)
open IU1634.Syntax
open IU1634.Syntax.LMSW (Product Square Sigma ClosedSet agrees)

set_option maxHeartbeats 12000000
set_option maxRecDepth 5500

def Powers (M : Sets.{0}) :=
  ∃ T, M.Next M.omegaTwo T ∧ M.Equinum (M.power M.omega) M.omegaTwo ∧
    M.CountablePower M.omegaTwo ∧ M.Equinum (M.power M.omegaOne) T ∧ M.Equinum (M.power M.omegaTwo) T

def Tables (M : Sets.{0}) :=
  ∃ Z D, Product M Z M.omegaTwo M.omegaTwo ∧ Square M M.omegaTwo Z D

def Tests (M : Sets.{0}) :=
  ∃ Z D, Product M Z (M.power M.omega) (M.power M.omega) ∧
    Square M (M.power M.omega) Z D ∧ Sigma M (M.power M.omega) Z D

def IsLimit (M : Sets.{0}) (t : M.obj) :=
  (∃ x, M.mem x t) ∧ ∀ x, M.mem x t → ∃ y, M.mem y t ∧ M.mem x y

def IsClub (M : Sets.{0}) (C : M.obj) :=
  M.sub C M.omegaTwo ∧
  (∀ x, M.mem x M.omegaTwo → ∃ y, M.mem y C ∧ M.mem x y) ∧
  ∀ t, M.mem t M.omegaTwo → IsLimit M t →
    (∀ x, M.mem x t → ∃ y, M.mem y t ∧ M.mem y C ∧ M.mem x y) → M.mem t C

def Ladders (M : Sets.{0}) :=
  ∃ D, M.Equinum D M.omegaTwo ∧
    (∀ L, M.mem L D → M.Map L M.omegaOne M.omegaTwo ∧
      ∀ i, M.mem i M.omegaOne → IsLimit M (M.app L i) ∧
        ∀ j, M.mem j i → M.mem (M.app L j) (M.app L i)) ∧
    ∀ C, IsClub M C → ∃ L, M.mem L D ∧ ∀ i, M.mem i M.omegaOne → M.mem (M.app L i) C

def Core (M : Sets.{0}) := Powers M ∧ Tables M ∧ Ladders M ∧ Tests M

def powersCode : Code (fun M _ => Powers M) := by
  unfold Powers Sets.CountablePower Sets.Next Sets.Card Sets.Ordinal Sets.isTrans Sets.sub
    Sets.Equinum Sets.InjOn Sets.Onto Sets.Map Sets.atPair Sets.ordered Sets.singleton
  quote1634

def tablesCode : Code (fun M _ => Tables M) := by
  unfold Tables Product Square Sets.Map Sets.atPair Sets.ordered Sets.singleton
  quote1634

def testsCode : Code (fun M _ => Tests M) := by
  unfold Tests Product Square LMSW.Sigma ClosedSet agrees Sets.Map Sets.atPair Sets.ordered Sets.singleton
  quote1634

def laddersCode : Code (fun M _ => Ladders M) := by
  unfold Ladders IsClub IsLimit Sets.sub Sets.Equinum Sets.InjOn Sets.Onto Sets.Map
    Sets.atPair Sets.ordered Sets.singleton
  quote1634

def coreCode : Code (fun M _ => Core M) :=
  powersCode.both (tablesCode.both (laddersCode.both testsCode))

end IU1636.Relative
