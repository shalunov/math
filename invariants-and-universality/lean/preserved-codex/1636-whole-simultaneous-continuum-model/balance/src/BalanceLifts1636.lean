import BalanceField1636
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
namespace Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

variable {s : Letters G}
namespace Guest
variable (u' : Guest s K E A X Y f I μ)
abbrev base (G : GroupCode V) (f : V.obj) := V.ev f (neutral G)

def Lifts (_u : Guest s K E A X Y f I μ) (y : V.obj) (α : V.obj → Point G) :=
  ∃ x, V.mem x X ∧ V.ev f x = y ∧ ∀ i, V.mem i (coords V) → seen G x i = α i

theorem Lifts.mem {u' : Guest s K E A X Y f I μ} (p : u'.Lifts x α) : V.mem x Y := by
  obtain ⟨x,h,rfl,_⟩ := p
  exact ev_mem u'.image.map h

theorem Lifts.eq {u' : Guest s K E A X Y f I μ} (p : u'.Lifts x α) (q : u'.Lifts y β)
    (h : ∀ i, α i = β i) : x = y := by
  obtain ⟨z,a,rfl,l⟩ := p
  obtain ⟨t,b,rfl,m⟩ := q
  apply congrArg (V.ev f)
  have g := (u'.part.legal a).1
  have w := (u'.part.legal b).1
  apply ev_ext g w
  intro i hi
  exact (Derivation.pointRead (ev_mem g hi)).symm.trans
    ((congrArg Point.v ((l i hi).trans ((h _).trans (m i hi).symm))).trans
       (Derivation.pointRead (ev_mem w hi)))

theorem Lifts.op {u' : Guest s K E A X Y f I μ} (p : u'.Lifts x α) (q : u'.Lifts y β)
    (l : V.mem k K) {w : Point G → Point G → Point G}
    (e : ∀ a b : Point G, μ k a.v b.v = (w a b).v) :
    u'.Lifts (law V f I μ k x y) (fun i => w (α i) (β i)) := by
  obtain ⟨x,a,rfl,m⟩ := p
  obtain ⟨y,b,rfl,n⟩ := q
  refine ⟨_,u'.part.closed _ l a b,u'.image.hom l a b,?_⟩
  intro i hi
  dsimp only
  rw [←m _ hi,←n _ hi]
  have t := u'.part.sig
  have r := (u'.part.legal a).1
  have d := (u'.part.legal b).1
  have v := powerVal (binary t.df k) (t.closed _ l) r d hi
  have g := e (seen G x i) (seen G y i)
  unfold seen at g
  rw [Derivation.pointRead (ev_mem r hi),Derivation.pointRead (ev_mem d hi)] at g
  exact (congrArg (Point.read G) (v.trans g)).trans (Point.read_v _)

theorem zero : u'.Lifts (base G f) (fun _ => 1) :=
  ⟨_,u'.part.zero,rfl,fun _ h => (congrArg (Point.read G) (silent_at G.unit_mem h)).trans (Point.read_v 1)⟩

theorem lift (a : V.mem x Y) : ∃ α, u'.Lifts x α := by
  obtain ⟨t,h,rfl⟩ := u'.image.exists_lift a
  exact ⟨seen G t,t,h,rfl,fun _ _ => rfl⟩
end Guest

end Balance
end Interval
end IU1636.Relative
