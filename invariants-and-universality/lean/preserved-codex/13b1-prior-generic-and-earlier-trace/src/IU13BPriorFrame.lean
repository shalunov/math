import IU13BPrefixRootStep

namespace IU13B1.Prior
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


/-- The prior filter may be new in this world. Its collapsed trace only contains
images of conditions from the original hull. -/
def Thin (V : ZFCModel.{0}) (A f F I : V.obj) :=
  ∀ z, V.mem z I ↔ ∃ p, V.mem p A ∧ V.mem p F ∧ V.app f p = z

def Children (V : ZFCModel.{0}) (T A F : V.obj) :=
  ∀ x, V.mem x T → V.mem x A → Count V (interpret V F x) →
    ∀ z, V.mem z (interpret V F x) →
      ∃ y p, V.mem y A ∧ V.mem p A ∧ V.mem p F ∧ V.atPair x y p ∧ interpret V F y = z

def Recovers (V : ZFCModel.{0}) (T A f F I z : V.obj) :=
  ∀ x, V.mem x T → V.mem x A → interpret V F x = z → interpret V I (V.app f x) = z

structure Frame (V : ZFCModel.{0}) (T A f F I : V.obj) : Prop where
  mapped : ∃ U, V.Map f A U
  tree : V.isTrans T
  thin : Thin V A f F I
  cover : Children V T A F
  below : ∀ x, V.mem x A → ∀ z w, V.atPair (V.app f x) z w ↔
    ∃ y p, V.mem y A ∧ V.mem p A ∧ V.atPair x y p ∧ V.app f y = z ∧ V.app f p = w
  injective : V.InjOn f A

theorem Frame.step (e : Frame V T A f F I) (c : Count V z)
    (h : ∀ u, V.mem u z → Recovers V T A f F I u) :
    Recovers V T A f F I z := by
  intro x t' a' r
  apply V.laws.ext
  intro v
  rw [Rise.interpret_iff]
  constructor
  · rintro ⟨y,⟨p',m,yp⟩,rfl⟩
    obtain ⟨q,k,n,rfl⟩ := (e.thin _).mp m
    obtain ⟨u,p₀,j,l,d,rfl,b'⟩ := (e.below x a' _ _).mp yp
    obtain rfl := e.injective _ _ l k b'
    have b : Read.Live V F x u := ⟨_,n,d⟩
    have y' := (Rise.interpret_iff V F x _).mpr ⟨u,b,rfl⟩
    rw [h _ (r ▸ y') u (Read.stays e.tree t' b) j rfl]
    exact r ▸ y'
  intro l
  obtain ⟨y,p₀,y₀,j,l',yp,h'⟩ := e.cover x t' a' (r.symm ▸ c) _ (r.symm ▸ l)
  exact ⟨_,⟨_,(e.thin _).mpr ⟨_,j,l',rfl⟩,(e.below _ a' _ _).mpr ⟨_,_,y₀,j,yp,rfl,rfl⟩⟩,
    h v l y (Read.stays e.tree t' ⟨_,l',yp⟩) y₀ h'⟩

end IU13B1.Prior
