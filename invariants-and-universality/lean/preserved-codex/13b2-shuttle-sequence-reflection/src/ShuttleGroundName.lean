import ShuttleOldTape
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

def bundle (V : ZFCModel.{0}) (P L τ γ : V.obj) :=
  V.ordered (V.ordered P L) (V.ordered τ γ)

def readsBundle (V : ZFCModel.{0}) (α B P L τ γ : V.obj) :=
  ∃ X R β₀ f T g, Marked V α X R β₀ f B T g (bundle V P L τ γ)

theorem bundle_unique (q : readsBundle V α B P L τ γ) (v : readsBundle V α B Q R N δ) :
    P = Q ∧ L = R ∧ τ = N ∧ γ = δ := by
  obtain ⟨_,_,_,_,_,_,q⟩ := q
  obtain ⟨_,_,_,_,_,_,v⟩ := v
  obtain ⟨a,b⟩ := ordered_inj (M := V) (marked_equal q v).2
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) a
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) b
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem bundle_up (q : readsBundle V α B P L τ γ) (e : Inclusion V E) :
    readsBundle E (e.j α) (e.j B) (e.j P) (e.j L) (e.j τ) (e.j γ) := by
  obtain ⟨X,R,Y,f,T,g,u⟩ := q
  refine ⟨e.j X,e.j R,e.j Y,e.j f,e.j T,e.j g,?_⟩
  simpa only [bundle,e.ordered] using u.up e

def signedGround (M : Presentation O) (φ₀ : SilverLanguage.Formula (Fin 2))
    (τ γ α β₀ B s : V.obj) :=
  V.Ordinal α ∧ V.Ordinal β₀ ∧ V.sub B β₀ ∧ silverAt V φ₀ B s ∧
    readsBundle V α B M.carrier M.edges τ γ

theorem ground_name (M : Presentation O) (φ₀ : SilverLanguage.Formula (Fin 2))
    (h : silverHolds V (silverEvery φ₀)) (τ γ : V.obj) :
    ∃ α β₀ B s, signedGround M φ₀ τ γ α β₀ B s := by
  obtain ⟨_,_,_,_,_,B,_,_,d⟩ := encode_root V (bundle V M.carrier M.edges τ γ)
  obtain ⟨s,a⟩ := (silver_every _ _).mp h B
  exact ⟨_,_,B,s,d.addresses.square.1,d.addresses.ord,d.bounded,a,_,_,_,_,_,_,d⟩

theorem ground_read (M : Presentation O) (φ₀ : SilverLanguage.Formula (Fin 2))
    (h : signedGround M φ₀ τ γ α β₀ B s) (g : Generic O G) :
    let E := extension M g
    let j := checkInclusion M g
    readsBundle E (j.j α) (j.j B) (j.j M.carrier) (j.j M.edges) (j.j τ) (j.j γ) ∧
    ∀ P L N δ, readsBundle E (j.j α) (j.j B) P L N δ →
      P = j.j M.carrier ∧ L = j.j M.edges ∧ δ = j.j γ ∧ N = j.j τ ∧
        interpret E (filterObj M g) N = g.name τ := by
  intro E j
  have z := bundle_up h.2.2.2.2 j
  refine ⟨z,?_⟩
  intro P L N δ v
  obtain ⟨rfl,rfl,rfl,rfl⟩ := bundle_unique v z
  exact ⟨rfl,rfl,rfl,rfl,interpret_name M g τ⟩

end IU13B2.Dyadic.InternalTree.Loom
