import ResolutionCoefficients1636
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
namespace Normalized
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
open Resolution (Choice)
variable {R : Resolution.Cover V} {x₁ y₁ z₁ : Point R.F} {x₂ y₂ z₂ : Point R.K}
variable {Y' : Dual R.K G} {w : Bilinear G G D}
variable {c : Choice R G} {P₄ : Presentation V Y'.H.carrier}
  {P₅ : Presentation V R.F.carrier} {P₆ : Presentation V R.K.carrier}

def Regular (P : Presentation V G.carrier) (Q : Presentation V H.carrier)
    (f : Point G → Point H) :=
  ∀ {Z A} {x : V.obj → Point G}, Family V Z A → Sample P Z A x →
    Sample Q Z A (fun z => f (x z))

def Internal (f : Point G → Point H) :=
  ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {x : 𝒳 → Point G}, DG 𝒞 x → DG 𝒞 (fun z => f (x z))

structure Split (j : Arrow H G) (P : Presentation V G.carrier) where
  cut : Point G → Point H
  df : Internal cut
  slide : ∀ x y, cut (x * j.val y) = cut x * y
  measurable : Regular P P (fun x => j.val (cut x))

theorem split_quotient {j : Arrow H G} (g : Abelian G) (l : Law P₁) (s : Split j P₁) :
    ∃ (T : GroupCode V) (q : Cosets.Quot (j.image (whole H)) T),
      Abelian T ∧ Regular P₁ P₁ (fun x => q.sectionAt (q.val x)) := by
  obtain ⟨T,_,⟨q⟩⟩ := (Essential.normal g (j.subgroup (all_group H))).quotient
  have k (x) : q.val (j.val x) = 1 := (q.kernel _).mpr ⟨_,True.intro,rfl⟩
  let p (x : Point G) := x * (j.val (s.cut x))⁻¹
  have m (x y) (h : q.val x = q.val y) : p x = p y := by
    obtain ⟨z,_,e⟩ := (q.eq_iff _ _).mp h
    have t : x = y * j.val z := by rw [g y,e,inv_mul_cancel_right]
    unfold p
    rw [t,s.slide,j.times,mul_inv_rev,←mul_assoc,mul_inv_cancel_right]
  let q' : Cosets.Quot (j.image (whole H)) T :=
    ⟨q.toArrow,fun t => p (q.sectionAt t),
      fun t => (q.lift_df t).mul (j.df (s.df (q.lift_df t))).inv,
      fun t => by unfold p;rw [q.times,q.toArrow.inverse,k,inv_one,mul_one,q.back],q.kernel⟩
  refine ⟨T,q',?_,?_⟩
  · intro x y
    obtain ⟨x,rfl⟩ := q.onto x
    obtain ⟨y,rfl⟩ := q.onto y
    rw [←q.times,←q.times,g]
  intro Z A x a v
  change Sample P₁ Z A (fun t => p (q.sectionAt (q.val (x t))))
  simp only [m _ _ (q.back _)]
  exact l.mul a v (l.inv a (s.measurable a v))
end Normalized
end Interval
end IU1636.Relative
