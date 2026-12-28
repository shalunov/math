import FoldInduct1636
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
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Fold
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Cyclic
open IU16410 (FiniteSet)
open IU16410.Construct (sep sep_df sep_iff)
variable {P' : Presentation V X} {g h : V.obj}
open Exponents
variable {G H D' : GroupCode V} {C' : Cube G I}
variable {x' y' : Point G} {Q' : Presentation V I}
variable {u' v' : V.obj → Point G}
variable {P'' : Presentation V G.carrier}
variable {B' : Sparse.Sum G I}

variable (B' : Sparse.Sum G I)

def ev (f : V.obj) (x : Point B'.H) := Point.read G (V.ev f x.v)
def Part (S f : V.obj) :=
  (∀ x y : Point B'.H, ev B' f (x*y) = ev B' f x * ev B' f y) ∧
    ∀ i, V.mem i S → ∀ u : Point G, ev B' f (B'.atom i u) = u

theorem evD {u : 𝒳 → V.obj} {v : 𝒳 → Point B'.H} (a : DF 𝒞 u) (b : DG 𝒞 v) :
    DG 𝒞 (fun z => ev B' (u z) (v z)) :=
  DG.read (a.ev b.val)

theorem partD : Internal2 V (Part B') := by
  intro _ _ _ _ s f
  apply DP.both
  · apply IU16410.DP.allG
    apply IU16410.DP.allG
    exact IU16410.DP.eqG (evD B' f.up.up ((DG.read DF.here1).mul (DG.read (DF.here _))))
      ((evD B' f.up.up (DG.read DF.here1)).mul (evD B' f.up.up (DG.read (DF.here _))))
  apply DP.every
  apply DP.imp (DP.mem (DF.here _) s.up)
  apply IU16410.DP.allG
  exact IU16410.DP.eqG (evD B' f.up.up (B'.atomD DF.here1 (DG.read (DF.here _)))) (DG.read (DF.here _))

def arrow (m : Part B' S f) : Arrow B'.H G where
  val := ev B' f
  df := fun h => evD _ (DF.const _ _) h
  times := m.1

theorem encode (q : Arrow B'.H G) (e : ∀ i, V.mem i S → ∀ x, q.val (B'.atom i x) = x) :
    ∃ f, Part B' S f := by
  obtain ⟨f,_,p⟩ := V.func B'.H.carrier G.carrier (fun x => (q.val (Point.read B'.H x)).v)
    (q.df (DG.read (DF.input _))).val (fun _ _ => Point.mem _)
  have k : ev B' f = q.val := by
    funext x
    rw [ev,p _ x.mem,Point.read_v,Point.read_v]
  exact ⟨f,by unfold Part;rw [k];exact ⟨q.times,e⟩⟩

def remove (i : V.obj) (x : Point B'.H) := x * (B'.atom i (B'.get x i))⁻¹

theorem removeD (i : V.obj) {v : 𝒳 → Point B'.H} (a : DG 𝒞 v) :
    DG 𝒞 (fun z => remove B' i (v z)) :=
  a.mul (B'.atomD (DF.const _ i) (B'.df a (DF.const _ i))).inv

theorem at_remove (b : V.mem j I) (i : V.obj) (x : Point B'.H) :
    B'.get (remove B' i x) j = if j = i then 1 else B'.get x j := by
  rw [remove,B'.times b,B'.inverse b,B'.at_atom _ _ b]
  split
  · subst j;exact mul_inv_cancel _
  rw [inv_one,mul_one]
end Fold
end Interval
end IU1636.Relative
