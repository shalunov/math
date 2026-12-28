import RelaySourceReverse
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

variable {F' B' H' : E.obj}

theorem Traced.reverse_inside (tr : Traced e X f i B' F' G) (p : Actual e Y j B' I)
    {U₁ : Set V.obj} (s : Traced e Y g j F' H' U₁)
    (r : ∀ x, V.mem x j → ∃ z, V.atPair g x z ∧ V.atPair f z x)
    (a : ∀ x, V.mem x j → agreesTo E H' B' (e.j x)) :
    U₁ ⊆ I := by
  intro q m
  apply (p.test _ (s.inside m)).mp
  intro y w t
  obtain ⟨x,v,l,rfl,rfl⟩ := old_entries e t
  have d := p.caps q (s.inside m) _ ⟨v,l⟩
  obtain ⟨z,k,u⟩ := r _ d
  obtain ⟨y₀,n,b⟩ := s.answer m l k
  refine ⟨y₀,(a _ d).read.mp n,?_⟩
  obtain ⟨p',w',m',t',w₀⟩ := b
  obtain ⟨v',v₀,rfl⟩ := (tr.seen _).mp m'
  obtain ⟨u',rfl⟩ := original_end e t'
  obtain ⟨y',r',i'⟩ := tr.answer v₀ ((e.graph _ _ _).mp t') u
  obtain ⟨L,c⟩ := cut_exists E F' (e.j z)
  exact (((readsBefore.only c).mp r').symm.trans ((readsBefore.only c).mp w₀)) ▸ i'

theorem agrees_filters (e : Inclusion V E) {J : Set V.obj} (h : Visible e F' G)
    (k : Visible e H' J) (c : Cut V X x Q) (r : ∀ p ∈ G, V.mem p X)
    (s : ∀ p ∈ J, V.mem p X) (l : segment V G Q = segment V J Q) :
    agreesTo E F' H' (e.j x) := by
  intro m v
  rw [h,k]
  constructor
  · rintro ⟨p,n,rfl⟩
    have d : p ∈ segment V G Q := ⟨n,(c _).mpr ⟨r _ n,(early_image e).mp v⟩⟩
    rw [l] at d
    exact ⟨p,d.1,rfl⟩
  rintro ⟨p,n,rfl⟩
  have d : p ∈ segment V J Q := ⟨n,(c _).mpr ⟨s _ n,(early_image e).mp v⟩⟩
  rw [←l] at d
  exact ⟨p,d.1,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
