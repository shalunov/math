import AdicSelectors1636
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
namespace Adic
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
open TorsionPairs (Tor All tor)
variable {x y z : Point G} {i j n m : V.N}
variable {K : Point G → Prop}
open Residue (multiples)
open Rational (Clear)
open Summands (Compatible)
variable {q : Cosets.Quot (multiples G n) H} {F : Point H → Point D → Prop}
open Heisenberg (Exponent)
variable {R : Point G → Point H → Prop}
open Envelope (Cong congD)
open Normalized (Regular Internal)
variable {F : Factorial V} {B : Sparse.Sum G I} {P : Presentation V I}
  {Q : Presentation V B.H.carrier} {C : Cube G V.omega} {W : Presentation V C.H.carrier}

open Rational (proj powers)
variable (B : Sparse.Sum G I)

def liftedRoot (R : Roots G) : Roots B.H where
  get n := route B B (fun _ => R.get n)
  df {𝒳} {𝒞} {k} {v} n x := routeD B B (Φ:=fun t _ => R.get (k t))
    (fun _ => fun _ h => R.df (DN.const _ _) h) x (fun _ h => R.df n.up.up h)
  one n := by
    apply B.ext
    intro i h
    rw [Normalized.coord B B (R.df (DN.const _ _)) (R.one n) _ h,B.one h,R.one]
  exactAt n x a := by
    apply B.ext
    intro i h
    rw [powers B h,Normalized.coord B B (R.df (DN.const _ _)) (R.one n) _ h]
    apply R.exactAt
    obtain ⟨y,rfl⟩ := a
    exact ⟨_,(powers B h _ _).symm⟩

theorem from_entries (R : Roots G) {x y : Point B.H}
    (a : ∀ i, V.mem i I → Cong n (B.get x i) (B.get y i)) : Cong n x y := by
  refine ⟨(liftedRoot B R).get n (x*y⁻¹),B.ext ?_⟩
  intro i h
  change B.get (power (route B B (fun _ => R.get n) _) _) _ = _
  rw [powers B h,Normalized.coord B B (R.df (DN.const _ _)) (R.one n) _ h,
    B.times h,B.inverse h]
  exact R.exactAt _ _ (a _ h)

def lifted (R : Roots G) (s : Selector G) : Selector B.H where
  cut n := route B B (fun _ => s.cut n)
  df {𝒳} {𝒞} {k} {v} n x := routeD B B (Φ:=fun t _ => s.cut (k t))
    (fun _ => fun _ h => s.df (DN.const _ _) h) x (fun _ h => s.df n.up.up h)
  one n := by
    apply B.ext
    intro i h
    rw [Normalized.coord B B (s.df (DN.const _ _)) (s.one n) _ h,B.one h,s.one]
  same n x := by
    apply from_entries B R
    intro i h
    rw [Normalized.coord B B (s.df (DN.const _ _)) (s.one n) _ h]
    exact s.same _ _
  constant n x y a := by
    apply B.ext
    intro i h
    rw [Normalized.coord B B (s.df (DN.const _ _)) (s.one n) _ h,
      Normalized.coord B B (s.df (DN.const _ _)) (s.one n) _ h]
    exact s.constant _ _ _ (Cong.map (proj B h) a)

end Adic
end Interval
end IU1636.Relative
