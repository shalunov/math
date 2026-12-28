import AlternationActions1636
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
namespace Alternation
open Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

structure Nine (T : Type) where
  a : T
  a' : T
  c : T
  c' : T
  w : T
  w' : T
  m : T
  m' : T
  d : T

def Nine.map {X Y : Type} (f : X → Y) (t : Nine X) : Nine Y :=
  ⟨f t.a,f t.a',f t.c,f t.c',f t.w,f t.w',f t.m,f t.m',f t.d⟩

abbrev nine (V : ZFCModel.{0}) (X : V.obj) := cross V (eight V X) X

theorem nineDF (V : ZFCModel.{0}) : InternalFn V (nine V) :=
  fun a => crossBin V (sqDF V (sqDF V (sqDF V a))) a

theorem nine_low (h : V.AtMost X V.omegaTwo) : V.AtMost (nine V X) V.omegaTwo :=
  cross_low (eight_low h) h

def encode (V : ZFCModel.{0}) (t : Nine V.obj) :=
  V.ordered (packet V t.a t.a' t.c t.c' t.w t.w' t.m t.m') t.d

def unpack (V : ZFCModel.{0}) (x : V.obj) : Nine V.obj :=
  ⟨P₀ V (π₀ V x),Z₀ V (π₀ V x),Z₁ V (π₀ V x),W₀ V (π₀ V x),
    U₀ V (π₀ V x),c₀ V (π₀ V x),c₁ V (π₀ V x),c₂ V (π₀ V x),π₁ V x⟩

theorem unpack_encode (V : ZFCModel.{0}) (t : Nine V.obj) : unpack V (encode V t) = t := by
  simp only [unpack,encode,packet,datum,P₀,Z₀,Z₁,W₀,U₀,c₀,c₁,c₂,hard,soft,arg,res,π₀_pair,π₁_pair]

abbrev render (t : Nine (Point G)) := encode V (t.map Point.v)

theorem in_nine (t : Nine (Point G)) : V.mem (render t) (nine V G.carrier) :=
  pair_mem (packet_mem t.a.mem t.a'.mem t.c.mem t.c'.mem t.w.mem t.w'.mem t.m.mem t.m'.mem) t.d.mem

theorem parse (h : V.mem x (nine V G.carrier)) : ∃ t : Nine (Point G), x = render t := by
  obtain ⟨g,d,hg,hd,rfl⟩ := (cross_spec V _ _ _).mp h
  obtain ⟨p,q,hp,hq,rfl⟩ := (cross_spec V _ _ _).mp hg
  obtain ⟨u,v,hu,hv,rfl⟩ := (cross_spec V _ _ _).mp hp
  obtain ⟨i,j,hi,hj,rfl⟩ := (cross_spec V _ _ _).mp hq
  obtain ⟨a,b,ha,hb,rfl⟩ := (cross_spec V _ _ _).mp hu
  obtain ⟨c,e,hc,he,rfl⟩ := (cross_spec V _ _ _).mp hv
  obtain ⟨w,r,hw,hr,rfl⟩ := (cross_spec V _ _ _).mp hi
  obtain ⟨m,n,hm,hn,rfl⟩ := (cross_spec V _ _ _).mp hj
  exact ⟨⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨e,he⟩,⟨w,hw⟩,⟨r,hr⟩,⟨m,hm⟩,⟨n,hn⟩,⟨d,hd⟩⟩,rfl⟩

variable {s : Letters G} {G' : GroupCode V}
def readRow (s : Letters G) (F : V.obj) (D' : V.obj → Point G') (i : V.obj) : Nine (Point G') :=
  ⟨D' ((early s s.b).row i),D' ((early s s.c).row i),D' ((middle s s.b).row i),
    D' ((middle s s.c).row i),D' ((finalRole s F s.b).row i),D' ((finalRole s F s.c).row i),
    D' ((mark s s.b).row i),D' ((mark s s.c).row i),D' ((control s).row i)⟩

theorem rowsDF {D' : V.obj → Point G'} (a : Reading s X D') (F : V.obj) :
    DF (singleC V) (fun i => render (readRow s F D' i)) := by
  have d (w : Line s) := a.df (w.rowDF (DF.input V))
  have g := d (early s s.b)
  exact ((((g.ordered (d (early s s.c))).ordered ((d (middle s s.b)).ordered (d (middle s s.c)))).ordered
    (((d (finalRole s F s.b)).ordered (d (finalRole s F s.c))).ordered
      ((d (mark s s.b)).ordered (d (mark s s.c))))).ordered (d (control s)))

end Alternation
end Interval
end IU1636.Relative
