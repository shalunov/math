import RationalExtend1636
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
namespace Rational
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

variable {L : Line V}

theorem into (B : Sparse.Sum L.H (V.power V.omega)) (a : Abelian G) (c : Clear G)
    (l : V.AtMost G.carrier (V.power V.omega)) : ∃ p : Arrow G B.H, Function.Injective p.val := by
  obtain ⟨I,b,_,_,e⟩ := represent L a l
  obtain ⟨S⟩ := direct_sum L.swap I
  obtain ⟨p,_,d⟩ := e S
  obtain ⟨_,m,j⟩ := IU16410.ZFCModel.trans (sub_bound b) l
  obtain ⟨q,k,_⟩ := Palette.relabel S B m j
  refine ⟨Summands.compose p q,k.comp ?_⟩
  intro x y h
  apply mul_inv_eq_one.mp
  exact c _ ((d _).mp (by rw [p.times,p.inverse,h,mul_inv_cancel]))

def Universal (w : Bilinear G G D) :=
  ∀ H K : GroupCode V, Abelian H → Abelian K → Clear H → Clear K →
    V.AtMost H.carrier (V.power V.omega) → V.AtMost K.carrier (V.power V.omega) →
    ∀ v : Bilinear H K D, Palette.Factors v w

theorem form (d : Displays V) (L : Line V)
    (P : Presentation V L.H.carrier) (B : Sparse.Sum L.H (Tag V))
    {Q : Presentation V B.H.carrier} (b : Layout (Charts.tags V) P L.H.id Q)
    (a : Abelian D) (v : Divisible D) (l : Law p') :
    ∃ w : Bilinear B.H B.H D, w.Borel Q Q p' ∧ Universal w := by
  obtain ⟨M,h₁,h₂⟩ := Palette.universal d P P L.count L.count l
  obtain ⟨w,u,e⟩ := M.interpolate B B b b a l h₁
  refine ⟨w,u,?_⟩
  intro H K h k i j m n z
  obtain ⟨S⟩ := direct_sum L.swap (V.power V.omega)
  obtain ⟨r,ri⟩ := into (L:=L) S h i m
  obtain ⟨s,si⟩ := into (L:=L) S k j n
  obtain ⟨t,o⟩ := extend_clear k j S.abelian (clear_sum S L.clear) S.abelian a v r s ri si z
  obtain ⟨f,g,fi,gi,c⟩ := Palette.complete B B h₂ w e _ (V.refl_bound _) S S t
  exact ⟨Summands.compose r f,Summands.compose s g,fi.comp ri,gi.comp si,
    fun x y => (c _ _).trans (o x y)⟩

theorem closed (d : Displays V) :
    ∃ (G : GroupCode V) (P : Presentation V G.carrier) (w : Bilinear G G G),
      Abelian G ∧ Clear G ∧ Divisible G ∧ Law P ∧ w.Borel P P P ∧ Universal w ∧
      ∀ (D : GroupCode V) (R : Presentation V D.carrier), Abelian D → Divisible D → Law R →
        ∃ t : Bilinear G G D, t.Borel P P R ∧ Universal t := by
  obtain ⟨L⟩ := line V
  obtain ⟨P⟩ := Palette.present L.count L.H.unit_mem
  obtain ⟨B,Q,_,b,l,_⟩ := standard_sum (Charts.tags V) L.swap (Palette.law L.count P)
  have h := div_sum B L.div
  obtain ⟨w,u,e⟩ := form d L P B b B.abelian h l
  exact ⟨_,Q,w,B.abelian,clear_sum B L.clear,h,l,u,e,fun _ _ a v k => form d L P B b a v k⟩
end Rational
end Interval
end IU1636.Relative
