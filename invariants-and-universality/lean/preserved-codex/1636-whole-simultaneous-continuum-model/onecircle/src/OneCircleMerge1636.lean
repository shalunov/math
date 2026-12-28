import OneCircleCorrection1636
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
namespace OneCircle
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
variable {L : Dual G H}
variable {B : Sparse.Sum G I} {F₁ : Sparse.Sum D I} {E : Entries G D}
  {Y₁ : Dual G B.H} {O₁ : Fold.Operator F₁}
variable {P₀ : Presentation V I} {Q₀ : Presentation V B.H.carrier}
  {R₀ : Presentation V F₁.H.carrier} {U₀ : Presentation V Y₁.H.carrier}

structure Host (P : Presentation V D.carrier) where
  X : GroupCode V
  Y : GroupCode V
  Q : Presentation V X.carrier
  R : Presentation V Y.carrier
  left : Abelian X
  right : Abelian Y
  law₁ : Law Q
  law₂ : Law R
  t : Bilinear X Y D
  borel : t.Borel Q R P

namespace Host
variable (L R : Host p')

def flip : Host p' where
  X := L.Y
  Y := L.X
  Q := L.R
  R := L.Q
  left := L.right
  right := L.left
  law₁ := L.law₂
  law₂ := L.law₁
  t := Rational.flip L.t
  borel a b c := L.borel a c b

theorem merge (d : Abelian D) (l : Law p') :
    ∃ M : Host p', ∀ (G H : GroupCode V) (w z : Bilinear G H D),
      Image z L.t → Image (diff d w z) R.t → Image w M.t := by
  obtain ⟨X⟩ := twist (null L.X R.X) R.left
  obtain ⟨Y⟩ := twist (null L.Y R.Y) R.right
  obtain ⟨P,g,a⟩ := Heisenberg.chart X L.law₁ R.law₁ (null_borel _ _)
  obtain ⟨Q,h,b⟩ := Heisenberg.chart Y L.law₂ R.law₂ (null_borel _ _)
  let u := Truncation.pull L.t (Heisenberg.row X) (Heisenberg.row Y)
  let v := Truncation.pull R.t (col X) (col Y)
  let t : Bilinear X.H Y.H D := {
    val := fun x y => u.val x y * v.val x y
    df := fun x y => (u.df x y).mul (v.df x y)
    left := by
      let _ : CommGroup (Point D) := { (inferInstance : _root_.Group (Point D)) with mul_comm := d }
      intro x y z
      rw [u.left,v.left]
      ac_rfl
    right := by
      let _ : CommGroup (Point D) := { (inferInstance : _root_.Group (Point D)) with mul_comm := d }
      intro x y z
      rw [u.right,v.right]
      ac_rfl }
  have e : t.Borel P Q p' := by
    intro Z A x y r m n
    exact l.mul r
      (L.borel r (Law.read (Charts.fst _ _ r (a.mp m))) (Law.read (Charts.fst _ _ r (b.mp n))))
      (R.borel r (Law.read (Charts.snd _ _ r (a.mp m))) (Law.read (Charts.snd _ _ r (b.mp n))))
  refine ⟨⟨_,_,P,Q,swap X L.left R.left,swap Y L.right R.right,g,h,t,e⟩,?_⟩
  rintro G H w z ⟨f,q,k⟩ ⟨i,j,o⟩
  refine ⟨both X f i,both Y q j,?_⟩
  intro x y
  change t.val (X.pair _ _) (Y.pair _ _) = _
  have c := o x y
  change R.t.val _ _ = w.val x y * (z.val x y)⁻¹ at c
  simp only [t,u,v,Truncation.pull,Heisenberg.row_eq,Heisenberg.col_eq,k,c]
  rw [d,mul_assoc,inv_mul_cancel,mul_one]

theorem pad (L : Host p') :
    ∃ M : Host p', ∀ (G H : GroupCode V), Abelian G → Abelian H →
      V.AtMost G.carrier (V.power V.omega) → V.AtMost H.carrier (V.power V.omega) →
      ∀ w : Bilinear G H D, Image w L.t → Palette.Factors w M.t := by
  obtain ⟨C,K,g,_,l,d⟩ := Palette.divisible_output V
  obtain ⟨X⟩ := twist (null L.X C) g
  obtain ⟨Y⟩ := twist (null L.Y C) g
  obtain ⟨P,i,a⟩ := Heisenberg.chart X L.law₁ l (null_borel _ _)
  obtain ⟨Q,j,b⟩ := Heisenberg.chart Y L.law₂ l (null_borel _ _)
  let t := Truncation.pull L.t (Heisenberg.row X) (Heisenberg.row Y)
  have e : t.Borel P Q p' := fun k m n =>
    L.borel k (Law.read (Charts.fst _ _ k (a.mp m))) (Law.read (Charts.fst _ _ k (b.mp n)))
  refine ⟨⟨_,_,P,Q,swap X L.left g,swap Y L.right g,i,j,t,e⟩,?_⟩
  rintro G H p q m n w ⟨s,r,k⟩
  obtain ⟨_,f,u⟩ := d G p m
  obtain ⟨_,v,z⟩ := d H q n
  refine ⟨both X s (Arrow.ofMap f),both Y r (Arrow.ofMap v),?_,?_,?_⟩
  · intro x y h
    exact Point.ext (u _ _ x.mem y.mem (congrArg Point.v (X.same.mp h).2))
  · intro x y h
    exact Point.ext (z _ _ x.mem y.mem (congrArg Point.v (Y.same.mp h).2))
  intro x y
  change t.val (X.pair _ _) (Y.pair _ _) = _
  simp only [t,Truncation.pull,Heisenberg.row_eq,k]
end Host
end OneCircle
end Interval
end IU1636.Relative
