import SynchronizedGeneric1634
import NativeLocked1634

/-! The first two-step product and the comparison without the graph
iteration on a common scale. Truth here is in the raw membership quotients. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1634.Native
open IU16410 (ZFCModel Formula CountableModel)
open IU11121.Forcing
variable {V : ZFCModel.{0}}

structure Orders (v : Scale V) where
  largeGrid : V.obj
  grid : V.obj
  large : V.Product v.c V.omega largeGrid
  small : V.Product V.omegaTwo V.omega grid

def prep (v : Scale V) := add V v.t V.omegaOne
def block (v : Scale V) := locked V v.c V.omegaTwo V.omegaOne

namespace Orders
variable {v : Scale V} (D : Orders v)
def many := add V D.largeGrid V.omega
def few := add V D.grid V.omega
def first := pairOrder V (prep v) D.many
def plain := pairOrder V D.few (block v)

structure GroundCodes : Prop where
  m₂ : Coded V (prep v)
  last : Coded V D.many
  m₃ : Coded V D.first
  reals : Coded V D.few
  locks : Coded V (block v)
  plain : Coded V D.plain

theorem ground_codes : D.GroundCodes := by
  have p : Coded V (prep v) := add_coded _ _ _
  have q : Coded V D.many := add_coded _ _ _
  have r : Coded V D.few := add_coded _ _ _
  have s : Coded V (block v) := lock_coded _ _ _ _
  exact ⟨p,q,pair_coded p q,r,s,pair_coded r s⟩

structure Choices where
  stage : Synced (prep v) D.many
  minimal : Synced D.few (block v)
  top₃ : V.ordered V.empty V.empty ∈ stage.J
  top₀ : V.ordered V.empty (base V) ∈ minimal.J

theorem filters (n : CountableModel V) : Nonempty D.Choices := by
  have e := V.laws.infinity.1.1
  have a := V.laws.omegaOne_spec.1.1.1 _ V.laws.omegaOne_spec.2.1 _ e
  have b := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ a
  obtain ⟨u,h⟩ := synchronized_filters (P:=prep v) (Q:=D.many) n
    ⟨_,zero_valid a _⟩ ⟨_,zero_valid e _⟩
  obtain ⟨w,k⟩ := synchronized_filters (P:=D.few) (Q:=block v) n
    ⟨_,zero_valid e _⟩ ⟨_,lock_base _ _ _ _ a b⟩
  exact ⟨⟨u,w,h,k⟩⟩

end Orders

def Readback {P : Poset V} {G : Set V.obj} (g : Generic P G) :=
  (∀ s : Nat → V.obj, ∀ φ : Formula,
    φ.holds g.mem (g.name ∘ s) ↔ ∃ q ∈ G, Forces P s φ q) ∧
  (∀ x, ∃ t, g.name t = x) ∧
  ∀ x t, g.mem x (g.name t) ↔ ∃ y, ∃ p ∈ G, V.atPair t y p ∧ g.name y = x

theorem readback {P : Poset V} {G : Set V.obj} (g : Generic P G) : Readback g :=
  ⟨g.truth,fun x => Quotient.exists_rep (s:=g.rel) x,g.members⟩

theorem first_quotients (h : Syntax.Con Syntax.zfc) :
    ∃ M : ZFCModel.{0}, CountableModel M ∧ M.GCH ∧
      ∃ v : Scale M, ∃ D : Orders v, D.GroundCodes ∧ ∃ a : D.Choices,
        Readback a.stage.left ∧ Readback a.stage.right ∧ Readback a.stage.full ∧
        Readback a.minimal.left ∧ Readback a.minimal.right ∧ Readback a.minimal.full := by
  obtain ⟨M,n,g,⟨v⟩⟩ := scale_of_consistency h
  obtain ⟨X,x⟩ := M.cartesian v.c M.omega
  obtain ⟨Y,y⟩ := M.cartesian M.omegaTwo M.omega
  let D : Orders v := ⟨X,Y,x,y⟩
  obtain ⟨a⟩ := D.filters n
  exact ⟨M,n,g,v,D,D.ground_codes,a,readback _,readback _,readback _,readback _,readback _,readback _⟩

end IU1634.Native
