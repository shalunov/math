import RelayRelation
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

theorem NameSlice.step (h : NameSlice M H A U f forms G)
    (vis : Visible e G₀ (ownFilter V A f G))
    {R v : E.obj} (u : Read.Evaluation E (e.j U) G₀ R v)
    (m : V.mem x A) (n : V.mem y A)
    (ih : ∀ a, V.mem a A → localChild V G x a → ∀ b, V.mem b A →
      (locallySame M G a b ↔ E.app v (collapsed e f a) = E.app v (collapsed e f b))) :
    locallySame M G x y ↔ E.app v (collapsed e f x) = E.app v (collapsed e f y) := by
  have rx := collapse_rule h.c vis h.gen u m
  have ry := collapse_rule h.c vis h.gen u n
  constructor
  · intro r
    apply E.laws.ext
    intro z
    rw [rx,ry]
    constructor
    · rintro ⟨a,i,j,rfl⟩
      obtain ⟨b,l,t,g⟩ := (h.found i n).mp (h.follow i n r j)
      exact ⟨_,l,t,((ih _ i j _ l).mp g).symm⟩
    rintro ⟨b,l,t,rfl⟩
    obtain ⟨a,i,j,g⟩ := (h.found l m).mp (h.follow l m (h.symmetry r) t)
    exact ⟨_,i,j,(ih _ i j _ l).mp (h.symmetry g)⟩
  intro r
  apply h.extensional m n
  · intro a i j
    have z := (rx _).mpr ⟨_,i,j,rfl⟩
    rw [r,ry] at z
    obtain ⟨b,l,t,d⟩ := z
    exact (h.found i n).mpr ⟨_,l,t,(ih _ i j _ l).mpr d.symm⟩
  intro b l t
  have z := (ry _).mpr ⟨_,l,t,rfl⟩
  rw [← r,rx] at z
  obtain ⟨a,i,j,d⟩ := z
  exact (h.found l m).mpr ⟨_,i,j,h.symmetry ((ih _ i j _ l).mpr d)⟩

end IU13B2.Dyadic.InternalTree.Loom
