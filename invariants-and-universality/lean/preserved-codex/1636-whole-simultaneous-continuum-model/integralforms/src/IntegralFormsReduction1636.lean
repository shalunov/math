import IntegralFormsAlternation1636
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
namespace IntegralForms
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
  {P₃ : Presentation V D'.carrier} {N g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open Heisenberg
open Stitch (Late)
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}

/-- One actual small bilinear guest suffices per class-two group. The group
may have commutators of unbounded or infinite order. -/
theorem reduction (a : Abelian D) (v : Divisible D) (d : Receives D)
    (cl : Two G) (z : V.AtMost G.carrier V.omegaTwo) :
    ∃ (L : GroupCode V) (w : Bilinear L L D), Abelian L ∧ V.AtMost L.carrier V.omegaTwo ∧
      ∀ (R S : GroupCode V) (b : Bilinear R S D)
        (A : Twist (null R S)) (B : Twist (entry A b)), Palette.Factors w b → Contains B.H G := by
  have s := central_of_class_two cl
  obtain ⟨L,h,⟨q⟩⟩ := s.normal.quotient
  obtain ⟨j,t⟩ := s.embed z d
  obtain ⟨p,e,o⟩ := descended cl q j
  have g := q.swap s.small
  have k := IU16410.ZFCModel.trans h z
  obtain ⟨w,l⟩ := alternation g a v k p e
  refine ⟨L,w,g,k,?_⟩
  rintro R S b A B ⟨f,y,i,_,u⟩
  let α := both A f y
  let β := Summands.compose q.toArrow α
  have ker (x) : β.val x = 1 ↔ center G x := by
    rw [←q.kernel]
    change α.val (q.val x) = 1 ↔ _
    rw [←α.one,(both_inj A f y i).eq_iff]
  have mat (x y) : (entry A b).val (β.val x) (β.val y) *
      ((entry A b).val (β.val y) (β.val x))⁻¹ = j.val ⁅x,y⁆ := by
    simp only [β,α,Summands.compose,both,entry_eq,u]
    exact (l _ _).trans (o x y)
  obtain ⟨f',i',_⟩ := Heisenberg.lift a v s t B β ker mat
  exact ⟨f',i'⟩

def GroupHost (V : Sets.{0}) :=
  ∃ X M o I K, Heisenberg.Model V X M o I K ∧
    ∀ Y N p J, Conjugation.GroupOn V Y N p J → ClassTwo V Y N p J →
      V.AtMost Y (V.power V.omega) → Language.Hom V Y N X M

theorem transfer (c : V.Equinum (V.power V.omega) V.omegaTwo)
    (g : Abelian G) (h : Abelian H) (d : Abelian D') (v : Divisible D') (r : Receives D')
    (u : Law P₁) (l : Law P₂) (j : Law P₃)
    (b : Bilinear G H D') (m : b.Borel P₁ P₂ P₃)
    (f : ∀ L : GroupCode V, Abelian L → V.AtMost L.carrier V.omegaTwo →
      ∀ w : Bilinear L L D', Palette.Factors w b) :
    GroupHost V.toSets := by
  obtain ⟨A⟩ := twist (null G H) h
  obtain ⟨B⟩ := twist (entry A b) d
  obtain ⟨Q,k⟩ := Heisenberg.presentation A u l j m B
  obtain ⟨s⟩ := realize k
  obtain ⟨q,e⟩ := represent s
  have a := onto_two q e (B.two d (swap A g h))
  refine ⟨_,_,_,_,_,⟨s.group,(class_iff _).mpr a,s.std,s.inv,s.table.2⟩,?_⟩
  intro Y N p J y t z
  let W := Conjugation.group y
  obtain ⟨L,w,x,i,o⟩ := reduction d v r ((class_iff W).mp t)
    (IU16410.ZFCModel.trans z (IU16410.small_of_equinum c))
  obtain ⟨p,p'⟩ := o _ _ b A B (f L x i w)
  obtain ⟨k,n,_⟩ := Summands.into s p p'
  exact ⟨k,n⟩

end IntegralForms
end Interval
end IU1636.Relative
