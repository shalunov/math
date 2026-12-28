import QuadraticPair1636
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
namespace Quadratic
open Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}
variable {δ : V.obj → V.obj → V.obj} {β' : V.obj → V.obj}

def tagged (V : ZFCModel.{0}) (X Y : V.obj) :=
  join V (cross V (V.singleton V.empty) X) (cross V (V.singleton V.one) Y)

theorem tags (V : ZFCModel.{0}) (X Y t : V.obj) : V.mem t (tagged V X Y) ↔
    (∃ x, V.mem x X ∧ t = V.ordered V.empty x) ∨ (∃ y, V.mem y Y ∧ t = V.ordered V.one y) := by
  rw [tagged,join_iff,cross_spec,cross_spec]
  constructor
  · rintro (⟨i,x,g,m,e⟩|⟨j,y,g,m,e⟩)
    · obtain rfl := (V.singleton_iff_mem _ _).mp g
      exact .inl ⟨_,m,e⟩
    obtain rfl := (V.singleton_iff_mem _ _).mp g
    exact .inr ⟨_,m,e⟩
  rintro (⟨x,m,e⟩|⟨y,m,e⟩)
  · exact .inl ⟨_,_,(V.singleton_iff_mem _ _).mpr rfl,m,e⟩
  exact .inr ⟨_,_,(V.singleton_iff_mem _ _).mpr rfl,m,e⟩

structure Index (V : ZFCModel.{0}) (X Y : V.obj) where
  I : V.obj
  ord : V.Ordinal I
  enc : V.obj
  dec : V.obj
  code : V.Map enc (tagged V X Y) I
  inj : V.InjOn enc (tagged V X Y)
  onto : V.Onto enc (tagged V X Y) I
  read : ∀ ⦃x⦄, V.mem x (tagged V X Y) → V.ev dec (V.ev enc x) = x

theorem index (V : ZFCModel.{0}) (X Y : V.obj) : Nonempty (Index V X Y) := by
  obtain ⟨I,o,f,m,j,t⟩ := V.laws.choice (tagged V X Y)
  obtain ⟨g,l,_,_,e⟩ := IU16410.ZFCModel.inverse m j t
  refine ⟨⟨I,o,f,g,m,j,t,?_⟩⟩
  intro x h
  rw [ev_map m h,ev_map l (m.2 _ h).1,e _ h]

namespace Index
variable (u : Index V X Y)
def lin (x : V.obj) := V.ev u.enc (V.ordered V.empty x)
def out (x : V.obj) := V.ev u.enc (V.ordered V.one x)
theorem lmem (h : V.mem x X) : V.mem (V.ordered V.empty x) (tagged V X Y) :=
  (tags V _ _ _).mpr (.inl ⟨_,h,rfl⟩)
theorem rmem (h : V.mem y Y) : V.mem (V.ordered V.one y) (tagged V X Y) :=
  (tags V _ _ _).mpr (.inr ⟨_,h,rfl⟩)
theorem first (h : V.mem x X) : V.mem (u.lin x) u.I := ev_mem u.code (lmem h)
theorem last (h : V.mem y Y) : V.mem (u.out y) u.I := ev_mem u.code (rmem h)
theorem linDF : InternalFn V u.lin := fun d => (DF.const _ _).ev ((DF.const _ _).ordered d)
theorem outDF : InternalFn V u.out := fun d => (DF.const _ _).ev ((DF.const _ _).ordered d)
theorem left (h : V.mem x X) : V.ev u.dec (u.lin x) = V.ordered V.empty x := u.read (lmem h)
theorem right (h : V.mem y Y) : V.ev u.dec (u.out y) = V.ordered V.one y := u.read (rmem h)
theorem lin_inj (h : V.mem x X) (k : V.mem y X) (e : u.lin x = u.lin y) : x = y :=
  (ordered_inj (M:=V) ((u.left h).symm.trans ((congrArg (V.ev u.dec) e).trans (u.left k)))).2
theorem out_inj (h : V.mem x Y) (k : V.mem y Y) (e : u.out x = u.out y) : x = y :=
  (ordered_inj (M:=V) ((u.right h).symm.trans ((congrArg (V.ev u.dec) e).trans (u.right k)))).2
theorem diff (h : V.mem x X) (k : V.mem y Y) (e : u.lin x = u.out y) : False :=
  Equations.tags_ne V
    (ordered_inj (M:=V) ((u.left h).symm.trans ((congrArg (V.ev u.dec) e).trans (u.right k)))).1
theorem cases (h : V.mem i u.I) :
    (∃ x, V.mem x X ∧ i = u.lin x) ∨ (∃ y, V.mem y Y ∧ i = u.out y) := by
  obtain ⟨z,k,rfl⟩ := u.onto _ h
  rw [←ev_map u.code k]
  rcases (tags _ _ _ _).mp k with ⟨x,a,rfl⟩|⟨y,a,rfl⟩
  · exact .inl ⟨x,a,rfl⟩
  exact .inr ⟨y,a,rfl⟩
theorem small (a : V.AtMost X V.omegaTwo) (b : V.AtMost Y V.omegaTwo) :
    V.AtMost u.I V.omegaTwo := by
  have z (x) := finite_low (V.finite_single x) (inf_two V)
  exact IU16410.ZFCModel.trans (sym_bound ⟨u.enc,u.code,u.inj,u.onto⟩)
    (join_bound (inf_two V) (cross_low (z _) a) (cross_low (z _) b))
end Index

end Quadratic
end Interval
end IU1636.Relative
