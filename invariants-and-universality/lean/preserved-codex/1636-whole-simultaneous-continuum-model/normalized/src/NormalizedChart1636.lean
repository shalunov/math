import NormalizedSections1636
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
variable {q' : Cosets.Quot K' H} {f' : Arrow G H}

theorem chart (q : Cosets.Quot K' H) (l : Law P₁)
    (s : Regular P₁ P₁ (fun x => q.sectionAt (q.val x))) :
    ∃ Q : Presentation V H.carrier, Law Q ∧ Regular P₁ Q q.val ∧ Regular Q P₁ q.sectionAt := by
  let Q : Presentation V H.carrier :=
    { K := P₁.K
      put := fun y => P₁.put (q.sectionAt (Point.read H y)).v
      read := fun x => (q.val (Point.read G (P₁.read x))).v
      low := P₁.low
      encode := fun a => P₁.encode (q.lift_df (DG.read a)).val
      decode := fun a => (q.df (DG.read (P₁.decode a))).val
      codes := fun _ _ => P₁.codes _ (Point.mem _)
      typed := fun _ _ => Point.mem _
      left := by
        intro y a
        let t : Point H := ⟨_,a⟩
        change (q.val (Point.read G (P₁.read (P₁.put (q.sectionAt (Point.read H t.v)).v)))).v = t.v
        rw [Point.read_v,P₁.left _ (Point.mem _),Point.read_v,q.back]
      norm := by
        intro Z A α a d h e
        simp only [Point.read_v]
        exact (s a (Law.read (P₁.decoded a d h e))).2.2 }
  have r : Regular P₁ Q q.val := by
    intro Z A x a b
    refine ⟨fun t => (q.df (b.dg t)).val,fun _ _ => Point.mem _,?_⟩
    simp only [Q,Point.read_v]
    exact (s a b).2.2
  have t : Regular Q P₁ q.sectionAt := by
    intro Z A x a b
    refine ⟨fun i => (q.lift_df (b.dg i)).val,fun _ _ => Point.mem _,?_⟩
    simpa only [Q,Point.read_v] using b.2.2
  refine ⟨Q,⟨?_,?_⟩,r,t⟩
  · intro Z A x y a i j
    simpa only [q.times,q.back] using r a (l.mul a (t a i) (t a j))
  intro Z A x a i
  simpa only [q.toArrow.inverse,q.back] using r a (l.inv a (t a i))

theorem descend (q : Cosets.Quot K' H) (r : Regular P₂ P₁ q.sectionAt)
    (w : Bilinear G G D) (b : w.Borel P₁ P₁ p') (kill : ∀ x, K' x → ∀ y,
      w.val x y = 1 ∧ w.val y x = 1) :
    ∃ v : Bilinear H H D, v.Borel P₂ P₂ p' ∧ ∀ x y, v.val (q.val x) (q.val y) = w.val x y := by
  obtain ⟨u,e⟩ := Rational.descend q w (fun x y i => (kill x i y).1)
  obtain ⟨v,f⟩ := Rational.descend q (Rational.flip u) (by
    intro x y i
    obtain ⟨y,rfl⟩ := q.onto y
    exact (e y x).trans (kill x i y).2)
  have t (x y) : (Rational.flip v).val (q.val x) (q.val y) = w.val x y :=
    (f y (q.val x)).trans (e x y)
  have d (x y) : w.val (q.sectionAt x) (q.sectionAt y) = (Rational.flip v).val x y := by
    rw [←t,q.back,q.back]
  refine ⟨Rational.flip v,?_,t⟩
  intro Z A x y a h k
  simpa only [d] using b a (r a h) (r a k)
end Normalized
end Interval
end IU1636.Relative
