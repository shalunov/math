import CharacterBundle1636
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
namespace Skew
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open Heisenberg
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}
variable {w' : Bilinear G H D}
open TorsionPairs (Tor tor)
variable {B' : Sparse.Sum G I} {p' : Presentation V D.carrier} {i₁ i₂ i₃ : V.N}
open TorsionPairs (All)
open Rational (Clear through div_sum proj powers kernel equalizer)
variable {B₁ : Sparse.Sum C.G I} {T₁ : Circle V} {B₂ : Sparse.Sum T₁.G I}
open Rational (Dual)
open BorelFunctions (idArrow)
variable {R₁ : Rational.Line V}
open Summands (Linear Into)

def Encompasses (w : Bilinear G G D) :=
  (∀ x, w.val x x = 1) ∧
  ∀ H : GroupCode V, Abelian H → V.AtMost H.carrier (V.power V.omega) →
    ∀ v : Bilinear H H D, (∀ x, v.val x x = 1) → ∃ p : Arrow H G,
      Function.Injective p.val ∧ ∀ x y, w.val (p.val x) (p.val y) = v.val x y

theorem product (c : V.Equinum (V.power V.omega) V.omegaTwo) (d : Abelian D)
    (v : Divisible D) (l : Law p') (M : OneCircle.Host p') (a : OneCircle.Universal M) :
    ∃ (G : GroupCode V) (P : Presentation V G.carrier) (w : Bilinear G G D),
      Abelian G ∧ Law P ∧ w.Borel P P p' ∧ Encompasses w := by
  obtain ⟨T⟩ := twist (null M.X M.Y) M.right
  obtain ⟨P,u⟩ := Normalized.product T M.law₁ M.law₂
  let t := entry T M.t
  have b : t.Borel P P p' := fun k x y => M.borel k (u.fst k x) (u.snd k y)
  let w := OneCircle.diff d t (Rational.flip t)
  refine ⟨_,P,w,swap T M.left M.right,u.law,fun k x y => l.mul k (b k x y) (l.inv k (b k y x)),
    fun _ => mul_inv_cancel _,?_⟩
  intro H h m r e
  obtain ⟨s,i⟩ := IntegralForms.alternation h d v
    (IU16410.ZFCModel.trans m (IU16410.small_of_equinum c)) r e
  obtain ⟨p,q,j,_,f⟩ := a H H h h m m s
  refine ⟨both T p q,both_inj T _ _ j,?_⟩
  intro x y
  simpa only [w,t,OneCircle.diff,Rational.flip,both,entry_eq,f] using i x y

def Alt (V : Sets.{0}) (X D w : V.obj) :=
  ∀ x, V.mem x X → V.productAt w x x = D

def Exact (V : Sets.{0}) (X M D T o w : V.obj) :=
  ∀ Y N p I f, Discrete.AbelianOn V Y N p I → V.AtMost Y (V.power V.omega) →
    Linear V Y N Y N D T f → Alt V Y o f →
    ∃ q, Into V Y N X M q ∧ ∀ x y, V.mem x Y → V.mem y Y →
      V.productAt w (V.app q x) (V.app q y) = V.productAt f x y

def General (V : Sets.{0}) (X M D T w : V.obj) :=
  ∀ Y N p I U E j J f, Discrete.AbelianOn V Y N p I → Discrete.AbelianOn V U E j J →
    V.AtMost Y (V.power V.omega) → V.AtMost U (V.power V.omega) →
    Linear V Y N Y N U E f → Alt V Y j f → ∃ q r, Into V Y N X M q ∧ Into V U E D T r ∧
      ∀ x y, V.mem x Y → V.mem y Y →
        V.productAt w (V.app q x) (V.app q y) = V.app r (V.productAt f x y)
end Skew
end Interval
end IU1636.Relative
