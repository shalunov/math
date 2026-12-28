import RelayProjectBranch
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

def quartet (V : ZFCModel.{0}) (π x y u v t : V.obj) :=
  V.mem t (C V) ∧ ∃ a b, V.mem a (C V) ∧ V.mem b (C V) ∧
    JoinBits V π x y a ∧ JoinBits V π u v b ∧ JoinBits V π a b t

theorem quartet.total (h : Grid V π) (x y u v : V.obj) : ∃ t, quartet V π x y u v t := by
  obtain ⟨_,m,l⟩ := join_bits h x y
  obtain ⟨_,n,r⟩ := join_bits h u v
  obtain ⟨_,b,w⟩ := join_bits h _ _
  exact ⟨_,b,_,_,m,n,l,r,w⟩

theorem quartet.unique (h : quartet V π x y u v t) (k : quartet V π x y u v s) : t = s := by
  obtain ⟨_,a,b,_,_,p,q,r⟩ := h
  obtain ⟨_,i,j,_,_,p',q',r'⟩ := k
  have l : a = i := V.laws.ext _ _ (fun n => (p n).trans (p' n).symm)
  have d₁ : b = j := V.laws.ext _ _ (fun n => (q n).trans (q' n).symm)
  subst i j
  exact V.laws.ext _ _ (fun n => (r n).trans (r' n).symm)

theorem quartet.charts (h : Grid V π) :
    ∃ f g a b, BorelMap V f ∧ BorelMap V g ∧ BorelMap V a ∧ BorelMap V b ∧
      ∀ x y u v t, V.mem x (C V) → V.mem y (C V) → V.mem u (C V) → V.mem v (C V) →
        quartet V π x y u v t → V.app f t = x ∧ V.app g t = y ∧ V.app a t = u ∧ V.app b t = v := by
  obtain ⟨l,r,p,q,k⟩ := splitChart.obtain_maps h
  obtain ⟨_,a,e⟩ := compose p p
  obtain ⟨_,b,f⟩ := compose p q
  obtain ⟨_,c,g⟩ := compose q p
  obtain ⟨_,d,i⟩ := compose q q
  refine ⟨_,_,_,_,a,b,c,d,?_⟩
  rintro x y u v t m n w z ⟨s,j,j',o,o',t₁,t₂,t₃⟩
  obtain ⟨l₀,r₀⟩ := k _ _ _ o o' s t₃
  rw [e _ s,f _ s,g _ s,i _ s,l₀,r₀]
  exact ⟨(k _ _ _ m n o t₁).1,(k _ _ _ m n o t₁).2,k _ _ _ w z o' t₂⟩

end IU13B2.Dyadic.InternalTree.Loom
