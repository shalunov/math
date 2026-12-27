import Packing824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

/-- Finite recipes for the specific hierarchy. The only operations are
ordered pairing, adjoining one element, and the p-relative extension
of a formula at a specified level. Leaves are ordinal constants. -/
def action (M : Sets.{u}) (p k x y t : M.obj) :=
  (k = number M 1 ∧ t = M.ordered x y) ∨
  (k = number M 2 ∧ ∀ u, M.mem u t ↔ M.mem u x ∨ u = y) ∨
  (k = number M 3 ∧ M.Ordinal x ∧ ∃ X c s, y = M.ordered c s ∧ level M p x X ∧
    expression M c ∧ env M X s ∧ defines M p X c s t)

def entry (M : Sets.{u}) (D n i t : M.obj) := M.mem (node M n i t) D
def previous (M : Sets.{u}) (D n i t : M.obj) := ∃ m, M.mem m n ∧ entry M D m i t
def recipe (M : Sets.{u}) (p D n i t : M.obj) :=
  (M.Ordinal t ∧ pack M M.empty t i) ∨
    ∃ k j a b x y, pack M k j i ∧ pack M a b j ∧
      previous M D n a x ∧ previous M D n b y ∧ action M p k x y t
def records (M : Sets.{u}) (p D : M.obj) :=
  ∀ n i t, entry M D n i t → nat M n ∧ M.Ordinal i ∧ recipe M p D n i t
def denotes (M : Sets.{u}) (p i t : M.obj) :=
  ∃ D n, records M p D ∧ entry M D n i t
def named (M : Sets.{u}) (p t : M.obj) := ∃ i, denotes M p i t

namespace F
def actionF (w z p k x y t : Nat) := either
  (both (numeral 1 k) (ord t x y))
  (either (both (numeral 2 k) (.all (equiv (.mem 0 (t+1))
    (either (.mem 0 (x+1)) (.eq 0 (y+1))))))
    (both (numeral 3 k) (both (Rank.F.ordinal x) (someQ (someQ (someQ
      (both (ord (y+3) 1 0) (both (levelF (w+3) (z+3) (p+3) (x+3) 2)
        (both (exprF (w+3) 1) (both (envF (w+3) 2 0)
          (definesF (w+3) (z+3) (p+3) 2 1 0 (t+3))))))))))))
def entryF (D n i t : Nat) := someQ (both (nodeF 0 (n+1) (i+1) (t+1)) (.mem 0 (D+1)))
def previousF (D n i t : Nat) := someQ (both (.mem 0 (n+1)) (entryF (D+1) 0 (i+1) (t+1)))
def recipeF (w z p D n i t : Nat) := either (both (Rank.F.ordinal t) (packF z t i))
  (someQ (someQ (someQ (someQ (someQ (someQ
    (both (packF 5 4 (i+6)) (both (packF 3 2 4)
      (both (previousF (D+6) (n+6) 3 1) (both (previousF (D+6) (n+6) 2 0)
        (actionF (w+6) (z+6) (p+6) 5 1 0 (t+6))))))))))))
def recordsF (w z p D : Nat) := Formula.all (.all (.all
  (.imp (entryF (D+3) 2 1 0) (both (.mem 2 (w+3)) (both (Rank.F.ordinal 1)
    (recipeF (w+3) (z+3) (p+3) (D+3) 2 1 0))))))
def denotesF (w z p i t : Nat) := someQ (someQ (both (recordsF (w+2) (z+2) (p+2) 1)
  (entryF 1 0 (i+2) (t+2))))
def namedF (w z p t : Nat) := someQ (denotesF (w+1) (z+1) (p+1) 0 (t+1))
end F
end Brief824.Relative
