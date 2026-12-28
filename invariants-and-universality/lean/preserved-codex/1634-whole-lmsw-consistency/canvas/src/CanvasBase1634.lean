import CanvasUniversal1634

/-! The same locked quotient gives a closed table preparation for both
remaining endings. The binary table is a set in that ordinary quotient. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Canvas
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
namespace System
variable {g : System V}
variable {P : Poset V} {G : Set V.obj} {o : V.obj}
open IU16410 (CountableModel)

def Base (V : ZFCModel.{0}) (T : V.obj) :=
  CountableModel V ∧ Arithmetic V T ∧ Binary V

def Realization (g : System V) (u : Generic g.full G) (o : V.obj) :=
  World (g.coded V.omegaTwo) u o ∧ Preserves (g.coded V.omegaTwo) u o ∧
    ∃ z, Base (model (g.coded V.omegaTwo) u o z) (inc u o g.T)

theorem realize (n : CountableModel V) (g : System V) :
    ∃ G, ∃ u : Generic g.full G, g.Realization u (blank V) := by
  obtain ⟨G,⟨u⟩,h⟩ := generic n g.high.1
  have z := g.axioms u h
  exact ⟨G,u,world _ _ h,g.preserve u h,z,countable n _ _ _ z,arithmetic u h,universal u h⟩

variable {v : Scale V} {D : Orders v}

abbrev stage (a : D.Choices) := model _ _ _ (block_scale a).1

def Common (a : D.Choices) : Prop :=
  let M := stage a
  let T := inc a.minimal.right (base V) v.c
  CountableModel M ∧ Prepared M T ∧
  ∃ g : System M, g.T = T ∧ ∃ G, ∃ u : Generic g.full G, g.Realization u (blank M)

theorem common (n : CountableModel V) (a : D.Choices) : Common a := by
  have k := countable n _ _ _ (block_scale a).1
  have j := prepare a
  obtain ⟨g,e⟩ := system j
  exact ⟨k,j,g,e,realize k g⟩

theorem named_base (h : Syntax.Con Syntax.ordinary) :
    ∃ M : ZFCModel.{0}, CountableModel M ∧ M.GCH ∧
      ∃ v : Scale M, ∃ D : Orders v, ∃ a : D.Choices, NamedM3 a ∧ NamedNegative a ∧ Common a := by
  obtain ⟨M,n,b,v,D,a,j,k⟩ := ordinary_negative h
  exact ⟨M,n,b,v,D,a,j,k,common n a⟩

theorem ordinary_base (h : Syntax.Con Syntax.ordinary) :
    ∃ M : ZFCModel.{0}, ∃ T, Base M T := by
  obtain ⟨_,_,_,_,_,a,_,_,_,_,_,_,_,_,_,_,z,k⟩ := named_base h
  exact ⟨model _ _ _ z,_,k⟩
end System
end Canvas
end
end IU1634.Native
