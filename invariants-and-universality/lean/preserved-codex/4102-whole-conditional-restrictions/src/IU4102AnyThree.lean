import IU4102WiredReach
import IU4102IndependentDisagreement
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {D₀ D₁ T₀ T₁ m₀ m₁ n₀ n₁ r₀ r₁ b₀ b₁ U₂ U₃ : V}
variable {z₀ i₁ i₂ i₃ N : V}
variable {J₀ J₁ J₂ J₃ I₀ I₁ I₂ S₀ S₁ S₂ D₂ D₃ Y₀ Y₁ Y₂ Y₃ x₀ x₁ x₂ x₃
  y₀ y₁ y₂ y₃ w₀ w₁ w₂ z₁ z₂ z₃ X₀ X₁ X₂ G₀ G₁ G₂ H₂ G₃ a₀ a₁ a₂ f₀ f₁ f₂ f₃
  c₂ c₃ c₄ c₅ p₂ p₃ p₄ p₅ q₂ q₃ q₄ q₅ e₂ e₃ e₄ e₅ g₀ g₁ g₂ u₀ u₁ u₂ t₀ t₁ t₂
  h₀ h₁ h₂ j₀ j₁ j₂ l₀ l₁ l₂ k₀ k₁ k₂ m₂ n₂ b₂ d₀ d₁ d₂ r₂ : V}
variable {priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop}
variable {u₃ s s₀ s₁ s₂ i₀ j₃ a₃ b₃ d₃ V₂ V₃ V₄ G₄ H₃ Z₀ Z₁ Z₂ Z₃ N₀ N₁ N₂ N₃ R₀ R₁ R₂ M₀ M₁ M₂ : V}

theorem DualPattern.anyThree (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (ki : succ k i) (ij : succ i j) (ka : k ∈ a)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ad : AD w)
    (pat : DualPattern w a L W k i j
      c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ priv₀ priv₁ local₀ local₁ local₂ local₃)
    (left : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (right' : OpenTypedChart w a I z o N X k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃)
    (tzero : RealTests w U₀) (tone : RealTests w U₁) (tests : RealTests w D) :
    ∃ D₀ D₁ D₂, ReachesThree w a L W V₀ V₁ V₂ V₃ p₄ p₅ U₀ U₁ D D₀ D₁ D₂ := by
  rcases succLt H trees.height ki ka with ia|eq
  · obtain ⟨l,jl⟩ := adjunction H j j
    -- The outer matching construction is uniform in its miss predicate.
    -- The empty relation realizes the vacuous case on any test.
    have miss : MissesThroughout w z₀ z₀ p₄ p₅ D := by
      rintro _ _ _ ⟨_,_,_,_,_,_,_,⟨r,rz,_⟩,_⟩
      exact zz r rz
    exact pat.reachBeforeLast H trees zz tr data lad tw ki ij jl ia num bank chart mask
      pair' ad left right' tests miss tzero tone tests
  exact pair'.lastReach H trees data lad tw num bank chart mask ad ki ij (eq ▸ ki)
    pat left right' tzero tone tests

theorem DualPattern.agreementObstruction (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (ki : succ k i) (ij : succ i j) (ka : k ∈ a)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ad : AD w)
    (pat : DualPattern w a L W k i j
      c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ priv₀ priv₁ local₀ local₁ local₂ local₃)
    (left : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (right' : OpenTypedChart w a I z o N X k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃)
    (gt : graph t (el X) (cls (el X) (meet R a))) (rt : ∀ x D, val t x D → rawClass X R a x D)
    (gf : fam f (cls (el X) (meet R a))) (miss : ResidualMiss w t f p₄ p₅)
    (hit₀ : ResidualHit w t f V₀ V₁) (hit₁ : ResidualHit w t f V₂ V₃) : False := by
  obtain ⟨D,td,md⟩ := miss
  obtain ⟨U₀,tu,hu⟩ := hit₀
  obtain ⟨U₁,tv,hv⟩ := hit₁
  obtain ⟨D₀,D₁,D₂,reach⟩ := pat.anyThree H trees zz tr data lad tw ki ij ka num bank chart
    mask pair' ad left right' tu tv td
  have law := data.reindexTriangle H trees.nats trees.height lad tw gt rt gf D₀ D₁ D₂
  exact law.incompatible left.graphs right'.graphs hu hv md reach

#print axioms DualPattern.anyThree
#print axioms DualPattern.agreementObstruction
end IU4102.Native
