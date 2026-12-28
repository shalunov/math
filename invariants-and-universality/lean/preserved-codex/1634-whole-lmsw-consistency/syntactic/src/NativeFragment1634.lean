import NativePower1634
import CohenChoiceFragment16410

/-! Assemble the proved operations without fixing any cardinal constants.
The fragment and power-set laws hold for any choices of the four entries. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Native
open IU16410 (Sets ZFCModel)
open IU16410.CohenRealization IU11121.Forcing
variable {V : ZFCModel.{0}} {P : Poset V} {G : Set V.obj}

def pair (c : Coded V P) (g : Generic P G) (x y : g.Domain) :=
  (pair_spec c g x y).choose

def link (c : Coded V P) (g : Generic P G) (f x y : g.Domain) :=
  g.mem (pair c g (pair c g x x) (pair c g x y)) f

open Classical in
def application (c : Coded V P) (g : Generic P G) (f x : g.Domain) :=
  if h : ∃! y, link c g f x y then h.exists.choose else g.name V.empty

def operations (c : Coded V P) (g : Generic P G) (w a b k : g.Domain) : Sets.{0} where
  obj := g.Domain
  mem := g.mem
  empty := g.name V.empty
  pair := pair c g
  sUnion x := (union_spec c g x).choose
  power x := (power_spec c g x).choose
  app := application c g
  omega := w
  omegaOne := a
  omegaTwo := b
  K := k

theorem fragment (c : Coded V P) (g : Generic P G) (w a b k : g.Domain) :
    Weak.Fragment (operations c g w a b k) := by
  refine ⟨⟨extensional c g,fun x y => (pair_spec c g x y).choose_spec,?_⟩,
    empty_spec g,fun x => (union_spec c g x).choose_spec,foundation c g,
    separation c g,replacement c g⟩
  intro f x y e u
  have h : ∃! z, link c g f x z := ⟨y,e,u⟩
  change application c g f x = y
  unfold application
  rw [dite_eq_left h]
  exact u _ h.exists.choose_spec

def ActualFragment (c : Coded V P) (g : Generic P G) : Prop :=
  Readback g ∧ ∀ w a b k, let E := operations c g w a b k
    Weak.Fragment E ∧ ∀ x t, E.mem t (E.power x) ↔ E.sub t x

theorem actual_fragment (c : Coded V P) (g : Generic P G) : ActualFragment c g :=
  ⟨readback g,fun w a b k => ⟨fragment c g w a b k,fun x => (power_spec c g x).choose_spec⟩⟩

theorem ground_fragments (h : Syntax.Con Syntax.zfc) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧ M.GCH ∧
      ∃ v : Scale M, ∃ D : Orders v, ∃ a : D.Choices,
        ActualFragment D.ground_codes.m₂ a.stage.left ∧
        ActualFragment D.ground_codes.last a.stage.right ∧
        ActualFragment D.ground_codes.m₃ a.stage.full ∧
        ActualFragment D.ground_codes.reals a.minimal.left ∧
        ActualFragment D.ground_codes.locks a.minimal.right ∧
        ActualFragment D.ground_codes.plain a.minimal.full := by
  obtain ⟨M,n,h,v,D,_,a,_⟩ := first_quotients h
  exact ⟨M,n,h,v,D,a,actual_fragment _ _,actual_fragment _ _,actual_fragment _ _,
    actual_fragment _ _,actual_fragment _ _,actual_fragment _ _⟩

end IU1634.Native
