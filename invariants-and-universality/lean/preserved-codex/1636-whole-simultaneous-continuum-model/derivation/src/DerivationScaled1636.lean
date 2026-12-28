import DerivationLinear1636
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
namespace Derivation
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

structure Scaled (R' : Ring V) (K A B e L E : V.obj)
    (μ : V.obj → V.obj → V.obj → V.obj) : Prop where
  alphabet : Alphabet V.toSets K L
  df : Equations.Ternary V μ
  closed : Equations.Closed V L R'.space μ
  agr : ∀ x y, V.mem x R'.space → V.mem y R'.space →
    μ V.empty x y = V.productAt R'.M x y ∧ μ V.one x y = R'.G.prod x y ∧ μ V.two x y = V.app R'.G.inv x
  laws : Linear V.toSets K A B e R'.space μ
  eqs : Equations.Satisfies V L E R'.space R'.G.id μ

theorem scaled {P : V.obj} (g : Field V.toSets K A B z e) (s : Alphabet V.toSets K L)
    (h : Model V.toSets K A B e L E X P o I M H) :
    Scaled (ringOf h.1) K A B e L E (act V H) := by
  have c := displays h.2.1
  have r := compare (μ:=run V.toSets H) s h.1.1.2.2.1 c.closed (fun _ _ _ l a b => (c.atSlot l a b).symm)
  refine ⟨s,actDF V H,c.closed,?_,transport r g h.2.2.2.1,?_⟩
  · intro x y a b
    obtain ⟨m,p,i⟩ := h.2.2.1 _ _ a b
    exact ⟨(c.atSlot r.mul a b).symm.trans m,(c.atSlot r.plus a b).symm.trans p,
      (c.atSlot r.neg a b).symm.trans i⟩
  exact (equations (fun _ l _ _ a b => c.atSlot l a b)).mp h.2.2.2.2

theorem pointRead {G : GroupCode V} (hx : V.mem x G.carrier) :
    (Point.read G x).v = x := congrArg Point.v (Point.read_v (⟨x,hx⟩:Point G))

variable {R' : Ring V} {φ : V.obj → V.obj → V.obj}

theorem Scaled.view (s : Scaled R' K A B e L E μ) (n : Equations.Ternary V ν)
    (r : ReflectsOps V K L R'.space R'.G.id Y d I μ ν φ) :
    View R' Y d I ν (fun i x => Point.read R'.G (φ i x)) := by
  refine ⟨r.zz,n,r.cl _ r.mul,r.cl _ r.plus,r.cl _ r.neg,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [r.atZero hi]
    exact Point.read_v 1
  · intro i x y hi hx hy
    apply Point.ext
    change _ = R'.G.prod _ _
    rw [pointRead (r.into hi (r.cl _ r.plus hx hy)),r.slot hi r.plus hx hy,
      pointRead (r.into hi hx),pointRead (r.into hi hy)]
    exact (s.agr _ _ (r.into hi hx) (r.into hi hy)).2.1
  · intro i x y hi hx hy
    apply Point.ext
    change _ = R'.G.inverse _
    rw [pointRead (r.into hi (r.cl _ r.neg hx hy)),r.slot hi r.neg hx hy,
      pointRead (r.into hi hx)]
    exact (s.agr _ _ (r.into hi hx) (r.into hi hy)).2.2
  · intro i x y hi hx hy
    apply Point.ext
    change _ = V.productAt R'.M _ _
    rw [pointRead (r.into hi (r.cl _ r.mul hx hy)),r.slot hi r.mul hx hy,
      pointRead (r.into hi hx),pointRead (r.into hi hy)]
    exact (s.agr _ _ (r.into hi hx) (r.into hi hy)).1
  intro x y hx hy p
  apply r.ext hx hy
  intro i hi
  exact (pointRead (r.into hi hx)).symm.trans
    ((congrArg Point.v (p i hi)).trans (pointRead (r.into hi hy)))

end Derivation
end Interval
end IU1636.Relative
