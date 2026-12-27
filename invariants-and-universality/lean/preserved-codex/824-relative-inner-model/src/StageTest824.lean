import LevelTerms824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

/-- An atomic instruction has value false on a missing argument.
In particular it is a first-order constant in that context. -/
def literal (M : Sets.{u}) (p s k a b : M.obj) :=
  ∃ x y, M.atPair s a x ∧ M.atPair s b y ∧
    ((k = number M 0 ∧ M.mem x y) ∨ (k = number M 1 ∧ x = y) ∨
      (k = number M 2 ∧ M.mem x p))

def rule (M : Sets.{u}) (X p T s k a b : M.obj) :=
  literal M p s k a b ∨
  (k = number M 3 ∧ (M.atPair T a s → M.atPair T b s)) ∨
  (k = number M 4 ∧ ∀ x, M.mem x X → ∀ t, cons M X s x t → M.atPair T a t)

def test (M : Sets.{u}) (X p T c s : M.obj) :=
  ∃ k a b, c = node M k a b ∧ rule M X p T s k a b

def table (M : Sets.{u}) (X p C n T : M.obj) :=
  ∀ c, below M C n c → ∀ s, env M X s →
    (M.atPair T c s ↔ test M X p T c s)

namespace F
def litF (p s k a b : Nat) := someQ (someQ (both (cell (s+2) (a+2) 1)
  (both (cell (s+2) (b+2) 0)
    (either (both (numeral 0 (k+2)) (.mem 1 0))
      (either (both (numeral 1 (k+2)) (.eq 1 0)) (both (numeral 2 (k+2)) (.mem 1 (p+2))))))))
def ruleF (w z X p T s k a b : Nat) :=
  either (litF p s k a b)
    (either (both (numeral 3 k) (.imp (cell T a s) (cell T b s)))
      (both (numeral 4 k) (.all (.imp (.mem 0 (X+1)) (.all
        (.imp (consF (w+2) (z+2) (X+2) (s+2) 1 0) (cell (T+2) (a+2) 0)))))))
def testF (w z X p T c s : Nat) := someQ (someQ (someQ (both (nodeF (c+3) 2 1 0)
  (ruleF (w+3) (z+3) (X+3) (p+3) (T+3) (s+3) 2 1 0))))
def tableF (w z X p C n T : Nat) := Formula.all (.imp (belowF (C+1) (n+1) 0)
  (.all (.imp (envF (w+2) (X+2) 0)
    (equiv (cell (T+2) 1 0) (testF (w+2) (z+2) (X+2) (p+2) (T+2) 1 0)))))

include h
theorem rule_ok (v : Nat → M.obj) (w z X p T s k a b : Nat)
    (u : v w = M.omega) (d : v z = M.empty) :
    (ruleF w z X p T s k a b).holds M.mem v ↔
      rule M (v X) (v p) (v T) (v s) (v k) (v a) (v b) := by
  have e := fun x t => cons_ok h (push t (push x v)) (w+2) (z+2) (X+2) (s+2) 1 0 u d
  simp only [ruleF,litF,some_ok,both_ok,either_ok,cell_ok _ h,mem_ok,eq_ok,
    numeral_ok h _,imp_ok,all_ok,e,push,rule,literal]

theorem test_ok (v : Nat → M.obj) (w z X p T c s : Nat)
    (u : v w = M.omega) (d : v z = M.empty) :
    (testF w z X p T c s).holds M.mem v ↔ test M (v X) (v p) (v T) (v c) (v s) := by
  have e := fun k a b => rule_ok h (push b (push a (push k v))) (w+3) (z+3)
    (X+3) (p+3) (T+3) (s+3) 2 1 0 u d
  simp only [testF,some_ok,both_ok,node_ok h _,e,push,test]

theorem table_ok (v : Nat → M.obj) (w z X p C n T : Nat)
    (u : v w = M.omega) (d : v z = M.empty) :
    (tableF w z X p C n T).holds M.mem v ↔ table M (v X) (v p) (v C) (v n) (v T) := by
  have e := fun c s => test_ok h (push s (push c v)) (w+2) (z+2) (X+2) (p+2) (T+2) 1 0 u d
  have t := fun c s => env_ok h (push s (push c v)) (w+2) (X+2) 0 u
  simp only [tableF,all_ok,imp_ok,below_ok h _,t,equiv_ok,cell_ok _ h,e,push,table]
end F
include h in
theorem node_test (X p T s k a b : M.obj) :
    test M X p T (node M k a b) s ↔ rule M X p T s k a b := by
  constructor
  · rintro ⟨l,u,v,e,a'⟩
    obtain ⟨rfl,rfl,rfl⟩ := node_inj h e
    exact a'
  · exact fun e => ⟨_,_,_,rfl,e⟩
end Brief824.Relative
