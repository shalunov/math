import RelayObserveInverse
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem through_label (M : Presentation O) (g : Generic O G)
    (N : Presentation O') (h : Generic O' (segment V G Q))
    (d : Cut V M.carrier a Q)
    {R' : IU11121.Forcing.Order (extension N h).toSets} (R : Presentation R')
    (b : Generic R' (imageFilter (checkInclusion N h) G)) (τ : V.obj) :
    let J := extension R b
    let E := extension M g
    let u := checkInclusion N h
    let v := checkInclusion M g
    let l := checkInclusion R b
    ∃ ι : Inclusion J E, Function.Surjective ι.j ∧
      (∀ x, ι.j (l.j (u.j x)) = v.j x) ∧
      (∀ x, ι.j (b.name (u.j x)) = g.name x) ∧ ι.j (filterObj R b) = filterObj M g ∧
      fetchParam true E (filterObj M g) (v.j (V.ordered a τ)) (ι.j (l.j (h.name τ))) := by
  intro J E u v l
  obtain ⟨j,ι,s,x,z,r,t,o,_⟩ := residual_names M g N h R b
  have vis : Visible v (j.j (filterObj N h)) (segment V G Q) := by
    intro y
    refine (j.members _ _).trans ?_
    constructor
    · rintro ⟨p,i,rfl⟩
      obtain ⟨p',m,rfl⟩ := (filter_mem N h _).mp i
      exact ⟨p',m,(x p').symm⟩
    rintro ⟨p',m,rfl⟩
    exact ⟨_,(filter_mem N h _).mpr ⟨p',m,rfl⟩,x p'⟩
  have c := visible_cut v (show Visible v (filterObj M g) G from filter_mem M g)
    vis (to_meets M g).inside d
  refine ⟨ι,s,fun y => (z _).trans (x y),?_,o,?_⟩
  · intro p
    exact (t _).trans ((congrArg (interpret E (filterObj M g)) (x p)).trans (interpret_name M g _))
  exact ⟨_,_,v.ordered _ _,(readsBefore.only c).mpr ((r τ).symm.trans (z _).symm)⟩

theorem sub_image_of (e : Inclusion V E) (d : V.sub x y) : E.sub (e.j x) (e.j y) := by
  intro z k
  obtain ⟨_,m,rfl⟩ := (e.members _ _).mp k
  exact (e.mem _ _).mpr (d _ m)

theorem packet_image (e : Inclusion V E) (X f p : V.obj) :
    e.j (packets V X f p) = packets E (e.j X) (e.j f) (e.j p) := by
  unfold packets
  rw [e.ordered,e.ordered]

end IU13B2.Dyadic.InternalTree.Loom
