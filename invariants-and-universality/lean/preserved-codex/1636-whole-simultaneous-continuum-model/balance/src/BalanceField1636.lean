import BalanceGuest1636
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

open Derivation (Ring Scaled)
variable {R' : Ring V}
def lieLetters (h : ∀ x y, R'.br (R'.br x y) y = 1)
    (a b c : Point R'.G) (p : R'.br (R'.br b c) a ≠ 1) : Letters R'.G :=
  ⟨lie R' h,a,b,c,p⟩

theorem scaling (h : ∀ x y, R'.br (R'.br x y) y = 1)
    (a b c : Point R'.G) (p : R'.br (R'.br b c) a ≠ 1)
    (w : Scaled R' K A B e L E μ) (d : V.mem k K) :
    ∃ f, Scalar (lieLetters h a b c p) f ∧
      ∀ x y : Point R'.G, μ (V.ordered V.empty k) x.v y.v = (f x).v := by
  let l := V.ordered V.empty k
  have m : V.mem l L := (w.alphabet _).mpr (.inr (.inr (.inr ⟨k,d,rfl⟩)))
  let f : Point R'.G → Point R'.G := fun x => ⟨μ l x.v x.v,w.closed l m x.mem x.mem⟩
  refine ⟨f,⟨?_,?_,?_⟩,fun x y => w.laws.1 _ _ _ d x.mem y.mem⟩
  · intro _ _ _ j
    exact w.df (DF.const _ l) j.val j.val
  · intro x y
    apply Point.ext
    have t := (w.laws.2.2.2 _ _ _ d x.mem y.mem).1
    rw [(w.agr _ _ x.mem y.mem).2.1,(w.agr _ _ (f x).mem (f y).mem).2.1] at t
    exact t
  intro x y
  apply Point.ext
  have t := (w.laws.2.2.2 _ _ _ d x.mem y.mem).2.1
  rw [(w.agr _ _ x.mem y.mem).1,(w.agr _ _ (f x).mem y.mem).1] at t
  exact t

theorem lieSignature (h : ∀ x y, R'.br (R'.br x y) y = 1)
    (a b c : Point R'.G) (p : R'.br (R'.br b c) a ≠ 1)
    (w : Scaled R' K A B e L E μ) : Signature (lieLetters h a b c p) L μ := by
  have u : AdditiveLaw (lieLetters h a b c p) :=
    fun x y => Point.ext (R'.comm _ _ x.mem y.mem)
  refine ⟨w.df,w.closed,?_⟩
  intro k hk
  rcases (w.alphabet k).mp hk with rfl|rfl|rfl|⟨j,d,rfl⟩
  · exact ⟨_,.br u,fun x y => (w.agr _ _ x.mem y.mem).1⟩
  · exact ⟨_,.add (.inr u),fun x y => (w.agr _ _ x.mem y.mem).2.1⟩
  · exact ⟨_,.neg (.inr u),fun x y => (w.agr _ _ x.mem y.mem).2.2⟩
  obtain ⟨f,t,r⟩ := scaling h a b c p w d
  exact ⟨_,.scale f t,r⟩

theorem lieGuest (h : ∀ x y, R'.br (R'.br x y) y = 1)
    (a b c : Point R'.G) (p : R'.br (R'.br b c) a ≠ 1)
    (w : Scaled R' K A B e L E μ) (u : V.AtMost K V.omegaTwo)
    (m : ∀ x, V.mem x S → Legal (lieLetters h a b c p) x) (l : V.AtMost S V.omegaTwo) :
    ∃ X Y f I, Guest (lieLetters h a b c p) L E S X Y f I μ :=
  (lieSignature h a b c p w).guest w.eqs (alphabet_low w.alphabet u) m l

end Balance
end Interval
end IU1636.Relative
