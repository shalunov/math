import ResidueClosed1636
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
namespace Residue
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
variable {B' : Box G} {E' : Box D} {R : Presentation V D.carrier}
variable {w : Bilinear G G D} {V₁ V₂ : GroupCode V} {W : Bilinear V₁ V₂ E'.H}

theorem into (B : Box G) (s : Abelian H) (h : V.AtMost H.carrier (V.power V.omega))
    (u : ∀ K : GroupCode V, Abelian K → V.AtMost K.carrier (V.power V.omega) →
      ∃ f, IU16410.Embedding K G f) :
    ∃ p : Arrow H B.H, ∀ x, p.val x = 1 ↔ Residual H x := by
  obtain ⟨Y,t⟩ := V.map_space H.carrier G.carrier
  obtain ⟨r,l⟩ := V.defineRel V.omega Y (fun i f => Axis G H (N.read V i).next f)
    (axisD _ _ (DN.read DF.here1).next (DF.here _))
  obtain ⟨f,m,e⟩ := select l (fun i _ => by
    let n := (N.read V i).next
    obtain ⟨Q,q,a,j,b⟩ := quotient s n
    obtain ⟨_,d,c⟩ := u Q a (IU16410.ZFCModel.trans j h)
    let z := Arrow.ofMap d
    have g : Function.Injective z.val := fun _ _ eq =>
      Point.ext (c _ _ (Point.mem _) (Point.mem _) (congrArg Point.v eq))
    obtain ⟨y,v,k,_⟩ := code (n':=n) (Summands.compose q.toArrow z)
      (fun x => by change power (z.val _) _ = _;rw [←z.pow,b,z.one])
      (fun x => by change z.val _ = 1 ↔ _;rw [←z.one,g.eq_iff,q.kernel])
    exact ⟨y,(t _).mpr v,k⟩)
  obtain ⟨q,p,_⟩ := assemble (H:=H) B (α:=V.ev f) (fun i => (DF.const _ _).ev i)
    (fun _ a => by rw [ev_map m a];exact e _ a)
  exact ⟨q,p⟩

theorem separated_iff (B : Box G) (s : Abelian H) (h : V.AtMost H.carrier (V.power V.omega))
    (u : ∀ K : GroupCode V, Abelian K → V.AtMost K.carrier (V.power V.omega) →
      ∃ f, IU16410.Embedding K G f) :
    Separated H ↔ ∃ p : Arrow H B.H, Function.Injective p.val := by
  constructor
  · obtain ⟨p,q⟩ := into B s h u
    exact fun a => ⟨_,injective p a q⟩
  rintro ⟨p,i⟩ x a
  apply i
  rw [p.one]
  apply B.separated
  intro n e
  obtain ⟨z,rfl⟩ := a _ e
  exact ⟨p.val z,(p.pow _ _).symm⟩

def post (w : Bilinear G H D) (p : Arrow D T') : Bilinear G H T' where
  val x y := p.val (w.val x y)
  df x y := p.df (w.df x y)
  left x y z := by rw [w.left,p.times]
  right x y z := by rw [w.right,p.times]

theorem cycle_embed (r : Complete w) (s : Abelian H) (h : V.AtMost H.carrier (V.power V.omega))
    (i : Separated H) : ∃ p : Arrow H G, Function.Injective p.val := by
  obtain ⟨p,_,v,_⟩ := factors r s s h h i i (null H D)
  exact ⟨_,v⟩

end Residue
end Interval
end IU1636.Relative
