import DerivationScaled1636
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

variable {R' : Ring V}
abbrev values (R' : Ring V) (i x : V.obj) := Point.read R'.G (V.ev x i)
abbrev Across (R' : Ring V) (Y d : V.obj) (ν : V.obj → V.obj → V.obj → V.obj) :=
  View R' Y d (grid V) ν (values R')

theorem Scaled.subpower (s : Scaled R' K A B e L E μ) (g : Field V.toSets K A B z e)
    (m : ∀ x, V.mem x Y → V.Map x (grid V) R'.space)
    (h : V.mem (silent V (grid V) R'.G.id) Y)
    (c : Equations.Closed V L Y (powers V (grid V) μ)) :
    Across R' Y (silent V (grid V) R'.G.id) (powers V (grid V) μ) ∧
    ∃ P J N H, Model V.toSets K A B e L E Y P (silent V (grid V) R'.G.id) J N H ∧
       Represents V Y N (powers V (grid V) μ V.empty) := by
  have r : ReflectsOps V K L R'.space R'.G.id Y (silent V (grid V) R'.G.id) (grid V)
      μ (powers V (grid V) μ) (fun i x => V.ev x i) :=
    ⟨s.alphabet,c,h,fun _ _ i x => ev_mem (m _ x) i,fun _ i => silent_at R'.G.unit_mem i,
      fun _ k _ _ i l x y => powerVal (binary s.df k) (s.closed k l) (m _ x) (m _ y) i,
      fun _ _ x y t => ev_ext (m _ x) (m _ y) t⟩
  have v := s.view (internal s.df (grid V)) r
  obtain ⟨P,J,N,l,p,n,i⟩ := v.present
  obtain ⟨H,w⟩ := make_chart (internal s.df (grid V)) c
  have t := compare (μ:=powers V (grid V) μ) s.alphabet h (run_closed w.chart) w.atSlot
  refine ⟨v,P,J,N,H,⟨l,w.chart,?_,transport t g (transport r g s.laws),?_⟩,n⟩
  · intro x y a b
    exact ⟨(w.atSlot r.mul a b).trans (n.same a b).symm,(w.atSlot r.plus a b).trans (p.same a b).symm,
      (w.atSlot r.neg a b).trans ((v.minus a b).trans (i x a).symm)⟩
  apply (equations (fun _ l _ _ a b => w.atSlot l a b)).mpr
  exact Equations.subpower m (fun _ t => r.atZero t) (fun _ l _ _ x y _ t => r.slot t l x y) s.eqs

theorem line_value (l : Conjugation.Line R'.G) (i) (v : V.mem t (grid V)) :
    values R' t (l.row i) = l.val i t := by
  unfold values
  have p : V.ev (l.row i) t = (l.val i t).v :=
    Interval.read (l.atDF i) (fun _ _ => (l.val _ _).mem) v
  rw [p,Point.read_v]

end Derivation
end Interval
end IU1636.Relative
