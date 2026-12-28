import RelayLabelLink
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

theorem LabelLink.matches {r : V.obj → V.obj → Prop} (h : LabelLink V H r)
    (u : r x y) (a : V.mem x H) (b : V.mem f H) (m : V.Map f x V.omega) (z : V.InjOn f x)
    (l : ∀ t i, V.mem t x → r t i → t = i) : x = y := by
  apply V.laws.ext
  intro t
  rw [h.countable u a b m z]
  constructor
  · intro v
    obtain ⟨_,j⟩ := h.covers (h.trans _ a _ v)
    exact ⟨_,v,(l _ _ v j).symm ▸ j⟩
  rintro ⟨_,v,j⟩
  exact l _ _ v j ▸ v

theorem LabelLink.finite {r : V.obj → V.obj → Prop} (h : LabelLink V H r)
    (u : r x y) (a : V.mem x H) (i : insideFinite V H V.omega x)
    (l : ∀ t i, V.mem t x → r t i → t = i) : x = y := by
  obtain ⟨n,b,_,d,m,z⟩ := i
  exact h.matches u a d ⟨m.1,fun _ i => ⟨V.omega_ord.1 _ b _ (m.2 _ i).1,(m.2 _ i).2⟩⟩ z l

theorem LabelLink.assignment {r : V.obj → V.obj → Prop} (h : LabelLink V H r)
    (v : V.mem X H) (c : Portion V H (C V) X) (u : r x y)
    (i : innerAssignment V H V.omega V.empty X x) : x = y := by
  obtain ⟨g,d,⟨a,b,⟨f,z,m,w⟩,j⟩,_⟩ := i
  obtain ⟨Y,s⟩ := h.covers v
  obtain ⟨a',s'⟩ := h.covers b
  have l := h.matches s' b z m w (by
    intro t n t₀ e
    obtain ⟨q,o⟩ := (j _).mp t₀
    obtain ⟨_,_,t₁,_,eq⟩ := g _ o
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    exact h.real e ((c _).mp t₁).2)
  subst a'
  have all (t) (k : V.mem t X) : r t t := by
    obtain ⟨_,x⟩ := h.covers (h.trans _ v _ k)
    exact (h.real x ((c _).mp k).2).symm ▸ x
  have forward (t) (k : V.mem t x) : V.mem t y := by
    obtain ⟨_,_,p,q,rfl⟩ := g _ k
    exact h.edge u (all _ p) (all _ q) k
  apply V.laws.ext
  intro t
  refine ⟨forward t,?_⟩
  intro k
  obtain ⟨t,b',_,_,rfl⟩ := h.graph u s g _ k
  have e := (h.domain s' u j _).mpr ⟨_,k⟩
  obtain ⟨q,o⟩ := (j _).mp e
  have eq := h.unique u d _ _ _ (forward _ o) k
  exact eq ▸ o

end IU13B2.Dyadic.InternalTree.Loom
