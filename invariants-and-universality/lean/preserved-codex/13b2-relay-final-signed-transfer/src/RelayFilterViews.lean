import RelayFaceValues
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

def reveals (V : ZFCModel.{0}) (G I : Set V.obj) :=
  ∀ {E : ZFCModel.{0}}, ∀ e : Inclusion V E, ∀ B, Visible e B G → ∃ X, Visible e X I

theorem reveals.trans {J : Set V.obj} (a : reveals V G I) (b : reveals V I J) :
    reveals V G J := by
  intro E e X v
  obtain ⟨Y,w⟩ := a e X v
  exact b e Y w

theorem views_iso {O' : IU11121.Forcing.Order V.toSets}
    (M : Presentation O) (g : Generic O G) (N : Presentation O') (h : Generic O' I)
    (a : reveals V G I) (b : reveals V I G) :
    let E := extension M g
    let K := extension N h
    let u := checkInclusion M g
    let v := checkInclusion N h
    ∃ j : Inclusion E K, Function.Surjective j.j ∧ (∀ x, j.j (u.j x) = v.j x) ∧
      (∀ x, j.j (g.name x) = interpret K (j.j (filterObj M g)) (v.j x)) ∧
      ∃ F, j.j F = filterObj N h ∧ ∀ x, j.j (interpret E F (u.j x)) = h.name x := by
  intro E K u v
  obtain ⟨F,p⟩ := a u (filterObj M g) (filter_mem M g)
  obtain ⟨X,q⟩ := b v (filterObj N h) (filter_mem N h)
  obtain ⟨j,r,t,d⟩ := embed_extension M g q
  have y : j.j F = filterObj N h := by
    apply K.laws.ext
    intro z
    refine (j.members _ z).trans (Iff.trans ?_ (filter_mem N h z).symm)
    constructor
    · rintro ⟨x,m,rfl⟩
      obtain ⟨i,k,rfl⟩ := (p x).mp m
      exact ⟨i,k,(t i).symm⟩
    rintro ⟨x,m,rfl⟩
    exact ⟨_,(p _).mpr ⟨x,m,rfl⟩,t x⟩
  have l (x) : j.j (interpret E F (u.j x)) = h.name x :=
    (interpret_lift j _ _).trans ((congrArg₂ (interpret K) y (t x)).trans (interpret_name N h x))
  refine ⟨j,?_,t,fun x => (r x).trans (congrArg (fun z => interpret K z (v.j x)) d.symm),F,y,l⟩
  intro z
  obtain ⟨x,rfl⟩ := as_name h z
  exact ⟨_,l x⟩

end IU13B2.Dyadic.InternalTree.Loom
