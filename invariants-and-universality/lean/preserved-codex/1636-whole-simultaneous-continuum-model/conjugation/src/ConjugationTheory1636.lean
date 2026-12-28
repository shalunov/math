import ConjugationGroup1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Conjugation
open Multiplication Language
open IU16410 (Sets GroupCode Point)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj} {v : V.obj}

variable (G : GroupCode V)
def operation (l x y : V.obj) := if l = V.empty then mul V (code G) x y else V.ev G.inv x

theorem ternary : Equations.Ternary V (operation G) := by
  intro _ _ _ _ _ p a b
  exact branch (DP.eq p.up (DF.const _ _)) (mulDF V _ a b) ((DF.const _ _).ev a)

theorem productAt (h : V.mem x G.carrier) (k : V.mem y G.carrier) :
    operation G V.empty x y = G.prod x y := by
  rw [operation,ite_eq_left rfl]
  exact atPoint G ⟨x,h⟩ ⟨y,k⟩

theorem inverseAt (h : V.mem x G.carrier) (y : V.obj) :
    operation G V.one x y = V.app G.inv x := by
  rw [operation,ite_eq_right (two_tags V).2.2.symm,ev_map G.unary h]

theorem closed : Equations.Closed V V.two G.carrier (operation G) := by
  intro l _ x y a b
  unfold operation
  split
  · rw [atPoint G ⟨x,a⟩ ⟨y,b⟩]
    exact (⟨x,a⟩ * ⟨y,b⟩ : Point G).mem
  exact ev_mem G.unary a

def Models (E : V.obj) := Equations.Satisfies V V.two E G.carrier G.id (operation G)

theorem split_tag (l : V.mem k V.two) : k = V.empty ∨ k = V.one := by
  rcases (V.mem_succ _ _).mp l with a|a
  · rcases (V.mem_succ _ _).mp a with t|t
    · exact (V.laws.empty_spec _ t).elim
    exact .inl t
  exact .inr a

theorem book : Book V.toSets G.carrier G.mul G.id G.inv E ↔ Models G E := by
  constructor
  · rintro ⟨_,H,_,h,b⟩
    refine (equations ?_).mp b
    intro l hl x y a c
    rcases split_tag hl with rfl|rfl
    · exact (h x y a c).1.trans (productAt G a c).symm
    exact (h x y a c).2.trans (inverseAt G a y).symm
  intro m
  obtain ⟨H,h⟩ := Expansion.make_chart (ternary G) (closed G)
  refine ⟨native G,H,h.chart,?_,(equations (fun _ l _ _ a b => h.atSlot l a b)).mpr m⟩
  intro x y a b
  exact ⟨(h.atSlot (two_tags V).1 a b).trans (productAt G a b),
    (h.atSlot (two_tags V).2.1 a b).trans (inverseAt G a y)⟩

theorem embedded (H : GroupCode V) :
    Language.Hom V.toSets G.carrier G.mul H.carrier H.mul ↔
    ∃ f, Embeds V G.carrier (operation G V.empty) (code H) f := by
  have r : Represents V G.carrier G.mul (operation G V.empty) :=
    ⟨G.binary,fun _ _ a b => (productAt G a b).symm⟩
  have e := r.hom (semi H)
  rw [code,obj,π₀_pair,π₁_pair] at e
  exact e

end Conjugation
end Interval
end IU1636.Relative
