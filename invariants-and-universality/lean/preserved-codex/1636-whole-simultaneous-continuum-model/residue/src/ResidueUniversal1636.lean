import ResidueRepresent1636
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

def Universal (w : Bilinear G G D) :=
  ∀ H K : GroupCode V, Abelian H → Abelian K →
    V.AtMost H.carrier (V.power V.omega) → V.AtMost K.carrier (V.power V.omega) →
    ∀ v : Bilinear H K D, Palette.Factors v w

theorem pad (a : Abelian G) (l : Law P₁)
    (b : w.Borel P₁ P₁ R) (r : Complete w) :
    ∃ (H : GroupCode V) (Q : Presentation V H.carrier) (u : Bilinear H H D),
      Abelian H ∧ Law Q ∧ u.Borel Q Q R ∧ Universal u := by
  obtain ⟨C,P,g,_,t,d⟩ := Palette.divisible_output V
  obtain ⟨A⟩ := twist (null G C) g
  obtain ⟨Q,h,e⟩ := Heisenberg.chart A l t (null_borel _ _)
  have p : ∀ H : GroupCode V, Abelian H → V.AtMost H.carrier (V.power V.omega) →
      ∃ f : Arrow H C, Function.Injective f.val := by
    intro H u m
    obtain ⟨_,j,i⟩ := d H u m
    exact ⟨Arrow.ofMap j,fun _ _ z => Point.ext (i _ _ (Point.mem _) (Point.mem _) (congrArg Point.v z))⟩
  have u : (Heisenberg.pull (row A) w).Borel Q Q R := by
    intro Z K x y t i j
    exact b t (Law.read (Charts.fst _ _ t (e.mp i))) (Law.read (Charts.fst _ _ t (e.mp j)))
  refine ⟨_,Q,_,swap A a g,h,u,?_⟩
  intro H K i j m n v
  obtain ⟨f,q,_,_,y⟩ := r H K i j m n v
  obtain ⟨f',fi⟩ := p H i m
  obtain ⟨q',qi⟩ := p K j n
  refine ⟨both A f f',both A q q',fun _ _ z => fi (A.same.mp z).2,fun _ _ z => qi (A.same.mp z).2,?_⟩
  intro x z
  simp only [Heisenberg.pull,both,Heisenberg.row_eq,y]

theorem host (d : Displays V) (a : Abelian D) (k : Law R) (E : Box D) :
    ∃ (H : GroupCode V) (Q : Presentation V H.carrier) (u : Bilinear H H E.H),
      Abelian H ∧ Law Q ∧ u.Borel Q Q (E.chart k) ∧ Universal u := by
  obtain ⟨G,P,w,g,t,h,e⟩ := Summands.host d a k
  obtain ⟨B⟩ := box g
  exact pad B.swap (B.law t) (borel B E w t k h) (complete B E (channel e))

end Residue
end Interval
end IU1636.Relative
