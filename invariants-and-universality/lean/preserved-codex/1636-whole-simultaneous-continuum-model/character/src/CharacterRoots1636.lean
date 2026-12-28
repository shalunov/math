import CharacterComplete1636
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

open BorelFunctions (Roots)
variable {QI : Presentation V I} {Q : Presentation V B'.H.carrier}

theorem roots (s : Layout QI P₁ G.id Q) (g : Abelian G) (l : Law P₁) (v : Roots P₁) :
    Roots Q := by
  intro n a
  obtain ⟨f,i,j,k⟩ := v n a
  let φ (x) := f x * (f 1)⁻¹
  have d : Normalized.Internal φ := fun t => (i t).mul (DG.const _ _)
  have r : Normalized.Regular P₁ P₁ φ := fun a h => l.mul a (j a h)
    (show Sample P₁ _ _ (fun _ => (f 1)⁻¹) from P₁.const a (Point.mem _))
  have b : φ 1 = 1 := mul_inv_cancel _
  refine ⟨route B' B' (fun _ => φ),Normalized.route_internal _ _ d,
    Normalized.route_plot (B':=B') (N':=B') s s d b r,?_⟩
  intro x
  apply B'.ext
  intro i y
  rw [Rational.powers _ y,Normalized.coord _ _ d b _ y]
  unfold φ
  rw [Exponents.prod (g _ _),Exponents.inv,k,k,inv_one,mul_one]

theorem action (u : Displays V) (C : Circle V) (Q : Presentation V C.G.carrier)
    (B : Sparse.Sum C.G (Tag V)) (Y : Dual C.G B.H)
    {P : Presentation V B.H.carrier} {S : Presentation V Y.H.carrier}
    (b : Layout (Charts.tags V) Q C.G.id P) (y : Y.eval.Borel S Q P)
    (d : Abelian D) (v : Divisible D) (l : Law p') :
    ∃ w : Bilinear B.H Y.H D, w.Borel P S p' ∧ OneCircle.Reads w := by
  obtain ⟨E,h,r⟩ := OneCircle.Entries.universal u C.count Q d l
  obtain ⟨F⟩ := direct_sum d (Tag V)
  obtain ⟨o⟩ := operator F d
  obtain ⟨_,k⟩ := layout (Charts.tags V) p' D.unit_mem F.carrier
  exact ⟨_,OneCircle.borel E B o Y b k l h y,OneCircle.complete C E B o Y r d v⟩

theorem closed (u : Displays V) :
    ∃ (G H : GroupCode V) (P : Presentation V G.carrier) (Q : Presentation V H.carrier)
      (t : Bilinear H H H),
      Abelian G ∧ All G ∧ Roots P ∧ Law P ∧ Abelian H ∧ Clear H ∧ Law Q ∧ t.Borel Q Q Q ∧
      Complete t ∧ ∀ (D : GroupCode V) (R : Presentation V D.carrier),
      Abelian D → Divisible D → Law R →
      ∃ w : Bilinear G H D, w.Borel P Q R ∧ OneCircle.Reads w := by
  obtain ⟨C⟩ := circle V
  obtain ⟨R⟩ := Palette.present C.count C.G.unit_mem
  have l := Palette.law C.count R
  obtain ⟨B,P,_,b,m,_⟩ := standard_sum (Charts.tags V) C.swap l
  obtain ⟨Y⟩ := Rational.dual C.G B.abelian
  obtain ⟨Q,k,e,a⟩ := presentation Y C.count R m
  have v := roots (B':=B) b C.swap l (BorelFunctions.countable C.count C.divisible R)
  obtain ⟨w,p,h⟩ := action u C R B Y b e B.abelian v.div m
  obtain ⟨t,i,j⟩ := square Y e a p
  exact ⟨_,_,P,Q,t,B.abelian,Essential.all_sum (C:=C) B,v,m,Y.swap,
    OneCircle.dual_clear Y C.divisible,k,i,complete C B Y h j,fun _ _ => action u C R B Y b e⟩
end Character
end Interval
end IU1636.Relative
