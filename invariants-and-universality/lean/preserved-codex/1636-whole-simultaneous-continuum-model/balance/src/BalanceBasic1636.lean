import BalanceDescend1636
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

inductive Basic (s : Letters G) : (Point G → Point G → Point G) → Prop
  | add (h : Sorts s) : Basic s (fun x y => x*y)
  | neg (h : Sorts s) : Basic s (fun x _ => x⁻¹)
  | br (h : AdditiveLaw s) : Basic s s.br
  | scale (f : Point G → Point G) (h : Scalar s f) : Basic s (fun x _ => f x)

abbrev zip (f : Point G → Point G → Point G) (x y : Seq G) : Seq G :=
  fun i => ⟨f (x i).x (y i).x,f (x i).y (y i).y,f (x i).u (y i).u,f (x i).v (y i).v⟩

variable {s : Letters G}
namespace Basic
variable {w : Point G → Point G → Point G}

theorem legal (u : Basic s w) {x y : Seq G} (a : Eligible s x) (b : Eligible s y) :
    Eligible s (zip w x y) := by
  cases u with
  | add _ => exact a.product b
  | neg _ => exact a.inv
  | br _ => exact Eligible.act s x y
  | scale _ t => exact a.scale t

theorem descend (u : Basic s w) (p : Related s A B) (q : Related s X Y)
    (a : Eligible s (sectionAt G A)) (b : Eligible s (sectionAt G B)) (x : Eligible s (sectionAt G X)) :
    Eqn s (zip w (sectionAt G A) (sectionAt G X)) (zip w (sectionAt G B) (sectionAt G Y)) := by
  cases u with
  | add k => exact p.mul q k b
  | neg k => exact p.inv k a
  | br k => exact p.act q k b x
  | scale _ t => exact p.scale t
end Basic

structure Signature (s : Letters G) (K : V.obj) (μ : V.obj → V.obj → V.obj → V.obj) : Prop where
  df : Equations.Ternary V μ
  closed : Equations.Closed V K G.carrier μ
  acts : ∀ k, V.mem k K → ∃ w, Basic s w ∧ ∀ x y : Point G, μ k x.v y.v = (w x y).v

abbrev rows (V : ZFCModel.{0}) (μ : V.obj → V.obj → V.obj → V.obj) := powers V (coords V) μ
abbrev neutral (G : GroupCode V) := silent V (coords V) G.id
def Legal (s : Letters G) (x : V.obj) := V.Map x (coords V) G.carrier ∧ Eligible s (sectionAt G x)

theorem unit_legal (s : Letters G) : Legal s (neutral G) := by
  have a : ∀ i, V.mem i (coords V) → seen G (neutral G) i = (1 : Point G) := by
    intro i t
    exact (congrArg (Point.read G) (silent_at G.unit_mem t)).trans (Point.read_v 1)
  exact ⟨vector (fun _ => DF.const _ _) (fun _ _ => G.unit_mem),
    (Eligible.one s).transfer (fun _ h => (corners a h).symm)⟩

theorem Signature.row_at (h : Signature s K μ) (l : V.mem k K)
    (a : Legal s x) (b : Legal s y) {w : Point G → Point G → Point G}
    (m : ∀ x y : Point G, μ k x.v y.v = (w x y).v) (t : V.mem i V.omegaTwo) :
    sectionAt G (rows V μ k x y) i = zip w (sectionAt G x) (sectionAt G y) i := by
  have u (z) (kz : V.mem z (coords V)) :
      seen G (rows V μ k x y) z = w (seen G x z) (seen G y z) := by
    have r := powerVal (binary h.df k) (h.closed _ l) a.1 b.1 kz
    have e := m (seen G x z) (seen G y z)
    unfold seen at e
    rw [Derivation.pointRead (ev_mem a.1 kz),Derivation.pointRead (ev_mem b.1 kz)] at e
    exact (congrArg (Point.read G) (r.trans e)).trans (Point.read_v _)
  exact corners u t

end Balance
end Interval
end IU1636.Relative
