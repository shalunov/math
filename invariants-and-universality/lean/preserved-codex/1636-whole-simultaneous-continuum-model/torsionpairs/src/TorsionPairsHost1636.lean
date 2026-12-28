import TorsionPairsSlice1636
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
namespace TorsionPairs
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
open Truncation (Forms Quiet)
variable {Y' : GroupCode V} {C₁ : Cube Y' V.omega} {P₄ : Presentation V D.carrier}
  {Q₁ : Presentation V Y'.carrier} {D₁ : Factorial V} {F₁ : Forms Y' D}
open Residue (read readD)
variable {c : V.obj} {D₂ : Factorial V} {s : V.obj}
open Stitch (Late)
variable {y₁ y₂ : Point C₁.H}

def All (G : GroupCode V) := ∀ x : Point G, Tor x

theorem restrict_arrow (r : Restriction (Tor (G:=G)) H) (p : Arrow T' G)
    (h : Function.Injective p.val) (t : All T') :
    ∃ q : Arrow T' H, Function.Injective q.val ∧ ∀ x, r.val (q.val x) = p.val x := by
  let v (x) := Point.read H (p.val x).v
  have a (x) : r.val (v x) = p.val x := r.back (tor_map p (t x))
  refine ⟨⟨v,fun d => DG.read (p.df d).val,?_⟩,?_,a⟩
  · intro x y
    apply r.inj
    rw [r.times,a,a,a,p.times]
  intro x y e
  exact h ((a x).symm.trans ((congrArg r.val e).trans (a y)))

def Universal (w : Bilinear G G D) :=
  ∀ H K : GroupCode V, Abelian H → Abelian K → All H → All K →
    V.AtMost H.carrier (V.power V.omega) → V.AtMost K.carrier (V.power V.omega) →
    ∀ v : Bilinear H K D, Palette.Factors v w

theorem host (u : Displays V) (a : Abelian D) (v : Divisible D) (ld : Law P₄) :
    ∃ (G : GroupCode V) (P : Presentation V G.carrier) (w : Bilinear G G D),
      Abelian G ∧ All G ∧ Law P ∧ w.Borel P P P₄ ∧ Universal w := by
  obtain ⟨G,P,w,g,l,b,h⟩ := slices u a v ld
  obtain ⟨H,⟨r⟩⟩ := Cosets.restrict (tor g)
  obtain ⟨Q,d,e⟩ := induced l (tor_borel l) r
  refine ⟨_,Q,Heisenberg.pull r.toArrow w,?_,?_,d,?_,?_⟩
  · intro x y
    apply r.inj
    rw [r.times,r.times,g]
  · intro x
    obtain ⟨n,i,p⟩ := r.mem x
    exact ⟨_,i,r.inj (by rw [r.toArrow.pow,p,r.toArrow.one])⟩
  · intro Z A x y t i j
    exact b t (e.mp i) (e.mp j) (fun _ => r.mem _) (fun _ => r.mem _)
  intro J K j k f o m n z
  obtain ⟨p,q,i,y,c⟩ := h _ _ j k m n z
  obtain ⟨s,si,sp⟩ := restrict_arrow r p i f
  obtain ⟨t,ti,tq⟩ := restrict_arrow r q y o
  refine ⟨s,t,si,ti,?_⟩
  intro x y
  change w.val (r.val _) (r.val _) = _
  rw [sp,tq,c x y (f x) (o y)]

def Embeds (w : Bilinear G G D) :=
  ∀ H K L : GroupCode V, Abelian H → Abelian K → Abelian L → All H → All K →
    V.AtMost H.carrier (V.power V.omega) → V.AtMost K.carrier (V.power V.omega) →
    V.AtMost L.carrier (V.power V.omega) →
    ∀ v : Bilinear H K L, ∃ (p : Arrow H G) (q : Arrow K G) (r : Arrow L D),
      Function.Injective p.val ∧ Function.Injective q.val ∧ Function.Injective r.val ∧
        ∀ x y, w.val (p.val x) (q.val y) = r.val (v.val x y)

def Presented (V : ZFCModel.{0}) :=
  ∃ (G D : GroupCode V) (P : Presentation V G.carrier) (R : Presentation V D.carrier)
      (w : Bilinear G G D),
    Abelian G ∧ All G ∧ Abelian D ∧ Divisible D ∧ Law P ∧ Law R ∧ w.Borel P P R ∧ Universal w ∧ Embeds w

theorem presented (d : Displays V) : Presented V := by
  obtain ⟨D,R,a,v,l,u⟩ := Palette.divisible_output V
  obtain ⟨G,P,w,g,k,t,b,r⟩ := host d a v l
  refine ⟨_,_,P,R,w,g,k,a,v,t,l,b,r,?_⟩
  intro H K L i j h e z c f y x
  obtain ⟨_,m,n⟩ := u L h y
  obtain ⟨p,q,pi,qi,o⟩ := r _ _ i j e z c f (Residue.post x (Arrow.ofMap m))
  exact ⟨p,q,Arrow.ofMap m,pi,qi,fun _ _ s => Point.ext (n _ _ (Point.mem _) (Point.mem _) (congrArg Point.v s)),o⟩

theorem from_consistency (a : IU1634.Syntax.Con IU1634.Syntax.ordinary) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧ Heisenberg.Combined M.toSets ∧
      Presented M ∧ Residue.Presented M := by
  obtain ⟨M,n,b,h,_⟩ := Residue.from_consistency a
  exact ⟨M,n,b,presented (Charts.core b.1.1.1).2.2.2,h⟩
end TorsionPairs
end Interval
end IU1636.Relative
