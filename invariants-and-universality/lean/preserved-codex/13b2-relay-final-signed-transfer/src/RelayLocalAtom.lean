import RelayWholeLift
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

theorem NameSlice.decides_mem (h : NameSlice M H A U f forms G)
    (v : Visible e G₀ (ownFilter V A f G)) (d : V.Product U U D)
    (x₀ : V.mem x A) (y₀ : V.mem y A) :
    ∃ t ∈ G, ∀ I, ∀ g : Generic O I, t ∈ I →
      ((extension M g).mem (g.name x) (g.name y) ↔
        E.mem (localValue e G₀ f x) (localValue e G₀ f y)) := by
  have a := (h.model v d).member _ _ x₀ y₀
  obtain ⟨u,l,k|k⟩ := h.visit h.cuts.tests x₀ y₀ (seek_decision M x y)
  · refine ⟨_,l,?_⟩
    intro I g m
    exact ⟨fun _ => a.mp ⟨_,l,k⟩,fun _ => ⟨_,m,(seek_at M (h.good l)).mp k⟩⟩
  have no : ¬ locallyFound M G x y := by
    rintro ⟨_,m,i⟩
    obtain ⟨_,_,j,t⟩ := h.refine l m
    exact k _ ((M.edge _ _).mpr j)
      ((seek_at M j.1).mpr (((seek_at M (h.good m)).mp i).mono t))
  refine ⟨_,l,?_⟩
  intro I g m
  refine ⟨?_,fun i => (no (a.mpr i)).elim⟩
  rintro ⟨_,i,j⟩
  obtain ⟨_,_,b,t⟩ := g.directed _ m _ i
  exact (k _ ((M.edge _ _).mpr b) ((seek_at M b.1).mpr (j.mono t))).elim

theorem NameSlice.transfer_sub [Countable V.obj] (h : NameSlice M H A U f forms G)
    (v : Visible e G₀ (ownFilter V A f G)) (d : V.Product U U D)
    (x₀ : V.mem x A) (y₀ : V.mem y A) (m : p ∈ G)
    (r : ∀ I, ∀ g : Generic O I, p ∈ I → (extension M g).sub (g.name x) (g.name y)) :
    E.sub (localValue e G₀ f x) (localValue e G₀ f y) := by
  intro z j
  have z₀ := h.transitive v d _ (((h.model v d).domain _).mpr ⟨_,x₀,rfl⟩) _ j
  obtain ⟨a,a₀,rfl⟩ := ((h.model v d).domain _).mp z₀
  obtain ⟨_,l,i⟩ := h.decides_mem v d a₀ x₀
  obtain ⟨_,k,u⟩ := h.decides_mem v d a₀ y₀
  obtain ⟨_,t,b,c⟩ := h.refine l k
  obtain ⟨_,z',e',f'⟩ := h.refine t m
  obtain ⟨I,g,q⟩ := generate O (h.good z')
  exact (u _ g (g.weaker _ q _ (e'.trans c))).mp
    (r _ g (g.weaker _ q _ f') _ ((i _ g (g.weaker _ q _ (e'.trans b))).mpr j))

end IU13B2.Dyadic.InternalTree.Loom
