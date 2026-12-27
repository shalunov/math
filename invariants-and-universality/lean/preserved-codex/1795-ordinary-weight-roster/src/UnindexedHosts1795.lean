import InternalChoice1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Weight
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary IU1795.Ordinary.Normalize
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K J L W Y : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
variable {F I T Z X U P Q E H a b i j t r f β τ : S.{u}} {N : Clock O}

/-- The two operation graphs and the topology precede any enumeration.
The last field records the metric pair or the invariant-base branch. -/
structure Raw where
  X : S.{u}
  e : S.{u}
  mul : S.{u}
  inv : S.{u}
  opens : S.{u}
  mode : S.{u}

namespace Raw
variable (d : Raw.{u})

def code := pairSet (pairSet d.X d.e)
  (pairSet (pairSet d.mul d.inv) (pairSet d.opens d.mode))

def indexed (K β : S.{u}) : Row := ⟨d.X,d.e,d.mul,d.inv,d.opens,K,β⟩

def times (x y z : S.{u}) := pairSet (pairSet x y) z ∈ d.mul
def inverses (x y : S.{u}) := pairSet x y ∈ d.inv

/-- Algebra and topology only. There is no stored enumeration of open sets. -/
structure Sound (V : S.{u}) : Prop where
  carrier : d.X ∈ V
  unit : d.e ∈ d.X
  product : d.mul ∈ V
  inverse : d.inv ∈ V
  topology : d.opens ∈ V
  modeIn : d.mode ∈ V
  binary : ∃ p ∈ V, squareSet d.X p ∧ SetFunction p d.X d.mul
  unary : SetFunction d.X d.X d.inv
  left : ∀ x ∈ d.X, d.times d.e x x
  right : ∀ x ∈ d.X, d.times x d.e x
  invLaw : ∀ {x y}, d.inverses x y → d.times x y d.e ∧ d.times y x d.e
  assoc : ∀ {x y z a b w}, d.times x y a → d.times y z b →
    (d.times a z w ↔ d.times x b w)
  subsets : ∀ U ∈ d.opens, Normalize.sub U d.X
  top : d.X ∈ d.opens
  empty : ∃ U ∈ d.opens, ∀ x, x ∉ U
  inter : ∀ {P Q}, P ∈ d.opens → Q ∈ d.opens →
    ∃ U ∈ d.opens, ∀ x, x ∈ U ↔ x ∈ P ∧ x ∈ Q
  unions : ∀ F ∈ V, Normalize.sub F d.opens →
    ∃ U ∈ d.opens, ∀ x, x ∈ U ↔ ∃ P ∈ F, x ∈ P
  hausdorff : ∀ {x y}, x ∈ d.X → y ∈ d.X → ¬ x.Equiv y →
    ∃ P ∈ d.opens, ∃ Q ∈ d.opens, x ∈ P ∧ y ∈ Q ∧ ∀ z ∈ P, z ∉ Q
  continuous : ∀ {x y z U}, d.times x y z → U ∈ d.opens → z ∈ U →
    ∃ P ∈ d.opens, ∃ Q ∈ d.opens, x ∈ P ∧ y ∈ Q ∧
      ∀ a ∈ P, ∀ b ∈ Q, ∀ t, d.times a b t → t ∈ U
  inversion : ∀ {x y U}, d.inverses x y → U ∈ d.opens → y ∈ U →
    ∃ P ∈ d.opens, x ∈ P ∧ ∀ a ∈ P, ∀ b, d.inverses a b → b ∈ U

/-- Both old alternative predicates inspect only the group and topology.
The dummy fields here repeat existing sets and impose no indexing laws. -/
def Alternative (V : S.{u}) (N : Clock O) :=
  (∃ δ Z, d.mode.Equiv (pairSet δ Z) ∧ Compatible V N (d.indexed d.X d.X) δ Z) ∨
  (d.mode.Equiv d.X ∧ (d.indexed d.X d.X).SIN V)

theorem allowed (h : d.Alternative V N) (K β : S.{u}) : Allowed V N (d.indexed K β) := by
  rcases h with ⟨δ,Z,_,a⟩ | ⟨_,s⟩
  · exact Or.inl ⟨δ,Z,a.distance,a.values,a.fn,a.cuts,a.zero,a.symm,a.triangle,a.balls,a.localBase⟩
  exact Or.inr s

end Raw

def Injection (U K f : S.{u}) :=
  SetFunction U K f ∧ ∀ i ∈ K, ∀ P ∈ U, ∀ Q ∈ U,
    pairSet P i ∈ f → pairSet Q i ∈ f → P.Equiv Q

def BaseFor (τ U : S.{u}) :=
  Normalize.sub U τ ∧ ∀ W ∈ τ, ∀ x ∈ W, ∃ P ∈ U, x ∈ P ∧ Normalize.sub P W

def Witness (τ K U f : S.{u}) := BaseFor τ U ∧ Injection U K f

def SmallWeight (V τ K : S.{u}) :=
  ∃ U ∈ V, ∃ f ∈ V, Witness τ K U f

structure Family (V : S.{u}) (N : Clock O) (K T : S.{u}) : Prop where
  codes : T ∈ V
  members : ∀ t ∈ T, ∃ d : Raw, t.Equiv d.code ∧ d.Sound V ∧
    d.Alternative V N ∧ SmallWeight V d.opens K

end IU1795.Ordinary.Weight
end
