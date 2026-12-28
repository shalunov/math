import IU13BPriorResponse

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


open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {h : V.obj} {env : Env V}
variable {α : Property}

theorem fix_digits (c : Fragment.Collapse V H A U f l₀)
    (ax : V.mem x A) (s : V.sub x V.omega) : V.app f x = x := by
  apply V.laws.ext
  intro n
  rw [c.graph.image ax]
  constructor
  · rintro ⟨m,_,l,rfl⟩
    rwa [c.digit (s _ l)]
  exact fun m => ⟨n,c.hull.digits _ (s _ m),m,c.digit (s _ m)⟩

theorem fix_pairing (c : Fragment.Collapse V H A U f l₀)
    (ah : V.mem h A) (p : Pairing V h) : V.app f h = h := by
  obtain ⟨S,k,m,_⟩ := p
  have word (x) (q : V.mem x h) : V.mem x A ∧ V.app f x = x := by
    obtain ⟨t,ht,rfl⟩ := m.1 _ q
    have u := (m.2 _ ht).1
    obtain ⟨i,j,hi,hj,rfl⟩ := (k _).mp ht
    have v := c.hull.pairs _ _ (c.hull.digits _ hi) (c.hull.digits _ hj)
    have a := c.hull.pairs _ _ v (c.hull.digits _ u)
    exact ⟨a,by rw [c.ordered a,c.ordered v,c.digit hi,c.digit hj,c.digit u]⟩
  apply V.laws.ext
  intro x
  rw [c.graph.image ah]
  constructor
  · rintro ⟨m,_,l,rfl⟩
    rwa [(word _ l).2]
  exact fun l => ⟨_,(word _ l).1,l,(word _ l).2⟩

end IU13B1.Prior
