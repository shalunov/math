import SpliceBundle1636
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
namespace Closure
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
open Heisenberg (Twist null col both row)
open Summands (compose)
variable {X' Y' A' B' : GroupCode V} {R : Presentation V D.carrier}
variable {P₄ : Presentation V X'.carrier} {P₅ : Presentation V Y'.carrier}
variable {T : Twist (null G H)} {P₆ : Presentation V T.H.carrier}

def Supplies (P : Presentation V G.carrier) (Q : Presentation V H.carrier) :=
  ∃ (p : Arrow G H) (s : Arrow H G), Regular P Q p.val ∧ ∀ x, p.val (s.val x) = x

def idMap (G : GroupCode V) : Arrow G G := ⟨fun x => x,fun x => x,fun _ _ => rfl⟩

theorem Supplies.self (P : Presentation V G.carrier) : Supplies P P :=
  ⟨idMap G,idMap G,fun _ h => h,fun _ => rfl⟩

theorem Supplies.trans (p : Supplies P₁ P₂) (q : Supplies P₂ R) : Supplies P₁ R := by
  obtain ⟨a,b,r,e⟩ := p
  obtain ⟨c,d,s,f⟩ := q
  exact ⟨compose a c,compose d b,fun k h => s k (r k h),
    fun x => (congrArg c.val (e (d.val x))).trans (f x)⟩

theorem fst (j : Normalized.Product V G H P₁ P₂ T P₆) : Supplies P₆ P₁ :=
  ⟨row T,Normalized.first T,j.fst,fun _ => Heisenberg.row_eq _ _ _⟩

theorem snd (j : Normalized.Product V G H P₁ P₂ T P₆) : Supplies P₆ P₂ :=
  ⟨col T,Normalized.last T,j.snd,fun _ => Heisenberg.col_eq _ _ _⟩

structure Split (P : Presentation V G.carrier) where
  left : Arrow G G
  right : Arrow G G
  first : Regular P P left.val
  second : Regular P P right.val
  merge : ∀ X : GroupCode V, ∀ p q : Arrow X G, ∃ h : Arrow X G,
    ∀ x, left.val (h.val x) = p.val x ∧ right.val (h.val x) = q.val x

def Renders (P : Presentation V G.carrier) (Q : Presentation V D.carrier) :=
  ∃ t : Bilinear G G D, t.Borel P P Q ∧ AdicForms.Represents t

def Expands (Q : Presentation V D.carrier) :=
  ∀ (G : GroupCode V) (P : Presentation V G.carrier), Split P → Supplies P Q → Renders P Q

theorem Renders.by_input (h : Supplies P₁ P₂) (r : Renders P₂ R) : Renders P₁ R := by
  obtain ⟨p,s,b,e⟩ := h
  obtain ⟨t,a,u⟩ := r
  refine ⟨Truncation.pull t p p,fun k i j => a k (b k i) (b k j),?_⟩
  intro X Y x y l m v
  obtain ⟨f,g,w⟩ := u X Y x y l m v
  refine ⟨compose f s,compose g s,fun x y => ?_⟩
  simp only [Truncation.pull,Summands.compose,e,w]

theorem closed (c : Character.Closed P₁) : Expands P₁ :=
  fun _ _ _ h => Renders.by_input h c

end Closure
end Interval
end IU1636.Relative
