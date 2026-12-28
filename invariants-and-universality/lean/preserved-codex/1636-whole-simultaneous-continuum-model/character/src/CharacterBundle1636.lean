import CharacterFamilies1636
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
namespace Character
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
variable {M : Dual T' D} {N : Dual H D} {B : Sparse.Sum C.G (Tag V)} {Y' : Dual C.G B.H}
variable {PB : Presentation V B.H.carrier} {PY : Presentation V Y'.H.carrier}

structure Piece (V : ZFCModel.{0}) where
  H : GroupCode V
  P : Presentation V H.carrier
  comm : Abelian H
  law : Law P
  closed : Closed P

namespace Piece
variable (A B : Piece V)

theorem pair :
    ∃ (T : Twist (null A.H B.H)) (P : Presentation V T.H.carrier),
      Normalized.Product V A.H B.H A.P B.P T P ∧ Closed P := by
  obtain ⟨T⟩ := twist (null A.H B.H) B.comm
  obtain ⟨P,k⟩ := Normalized.product T A.law B.law
  exact ⟨T,P,k,product k A.closed B.closed⟩

theorem combine :
    ∃ (C : Piece V) (p : Arrow C.H A.H) (q : Arrow C.H B.H),
      Normalized.Regular C.P A.P p.val ∧ Normalized.Regular C.P B.P q.val ∧
      ∀ D : GroupCode V, ∀ (f : Arrow D A.H) (g : Arrow D B.H),
        ∃ h : Arrow D C.H, ∀ x, p.val (h.val x) = f.val x ∧ q.val (h.val x) = g.val x := by
  obtain ⟨T,P,r,k⟩ := pair A B
  exact ⟨⟨T.H,P,swap T A.comm B.comm,r.law,k⟩,Heisenberg.row T,col T,r.fst,r.snd,
    fun _ f g => ⟨both T f g,fun x => ⟨Heisenberg.row_eq _ _ _,col_eq _ _ _⟩⟩⟩
end Piece

structure System (V : ZFCModel.{0}) extends Factors V where
  A : Piece V
  separated : Residue.Separated A.H
  boxes : ∀ (D : GroupCode V) (R : Presentation V D.carrier) (k : Law R) (E : Residue.Box D),
    Abelian D → ∃ v : Bilinear A.H A.H E.H, v.Borel A.P A.P (E.chart k) ∧ Residue.Complete v

theorem system (u : Displays V) : Nonempty (System V) := by
  obtain ⟨f⟩ := factors u
  obtain ⟨H,P,w,g,a,l,b,k,e⟩ := Residue.closed u
  exact ⟨⟨f,⟨H,P,g,l,residue b k⟩,a,e⟩⟩

theorem from_consistency (h : Syntax.Con Syntax.ordinary) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧ Guest.Combined M.toSets ∧
      Nonempty (System M) := by
  obtain ⟨M,n,a⟩ := Guest.realized (named_stages h)
  exact ⟨M,n,a,system (Charts.core a.1.1.1.1).2.2.2⟩
end Character
end Interval
end IU1636.Relative
