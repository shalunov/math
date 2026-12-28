import IU4102PrefixAtSplit
import IU4102FixedPassages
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

variable {P' : V}
variable {W₀ : V}
def PrefixPassages (w a L W X O R B E I z o N θ F₀ t T S p u v J U W₀ : V) : Prop :=
  ∀ k, k ∈ a → ∃ S' g p₄ p₅, (∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j) ∧
    IndependentChart w X p u v S' g p₄ p₅ ∧
    ∀ n f b, val F₀ n f → val J n b → k ∈ b → ∃ D, SplitTests w a L W X O R B E I z o θ F₀ t T S k p₄ p₅ f D ∧
      ∀ priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop, ∃ i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ V₀ V₁ V₂ V₃,
        succ k i ∧ succ i j ∧ PatternComparison w a L W X O R B E I z o θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ priv₀ priv₁ local₀ local₁ local₂ local₃ ∧
        OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ ∧ OpenTypedChart w a I z o N X k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃ ∧
        (i ∈ a → ∀ A', RealTests w A' →
          ∃ D'', RealTests w D'' ∧
            (∀ r, Passes w D'' r ↔ Passes w D r ∧ Passes w W₀ r ∧ Passes w A' r) ∧
            PrefixVectorBase w a L W I z o N X B E k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ V₀ V₁ V₂ V₃ D'' F₀ t J U)

theorem VectorPassages.prefixPassages (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q) (ad : AD w)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D)
    (ls : MapList X R a θ F₀)
    (all' : UniformSplices w a I z o N p u v t F₀ J U W₀)
    (obs : VectorPassages w a L W X O R B E I z o N θ F₀ t T S p u v J U W₀) :
    PrefixPassages w a L W X O R B E I z o N θ F₀ t T S p u v J U W₀ := by
  intro k ka
  obtain ⟨S',g,p₄,p₅,mask,pair',supply⟩ := obs k ka
  refine ⟨S',g,p₄,p₅,mask,pair',?_⟩
  intro n f b nf nb kb
  obtain ⟨D,split,patterns⟩ := supply n f b nf nb kb
  refine ⟨D,split,?_⟩
  intro priv₀ priv₁ local₀ local₁ local₂ local₃
  obtain ⟨i,j,c₀,c₁,c₂,c₃,c₄,p₀,p₁,p₂,p₃,q₀,q₁,q₂,q₃,e₀,e₁,e₂,e₃,V₀,V₁,V₂,V₃,ki,ij,comp,left,right',_⟩ :=
    patterns priv₀ priv₁ local₀ local₁ local₂ local₃
  refine ⟨i,j,c₀,c₁,c₂,c₃,c₄,p₀,p₁,p₂,p₃,q₀,q₁,q₂,q₃,e₀,e₁,e₂,e₃,V₀,V₁,V₂,V₃,
    ki,ij,comp,left,right',?_⟩
  intro ia
  have hw := trees.nats
  have ha := trees.height
  have inc := data.allIncidences H hw ha lad tw ad num bank chart mask pair' ka ki ij ia comp split
  have paths := inc.privatePaths H hw ha ad num bank chart mask pair' ka ki ij ia comp.pattern
  have windows := paths.windows H trees num bank chart mask pair' ka ad ki ij ia comp.pattern
  have go : PassingSupply w a L W X O R B E I z o N θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄
      p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D p priv₀ priv₁ := by
    intro U₀ U₁ joint back
    obtain ⟨r,b',Y₀,Y₁,Z,l,A',G',D₀,D₁,D₂,gr',gb,pr,pb,pd,rd,rr,post,jl,first,second,
      mid,seed,ext',rest,privA,privB,tri,obstruction⟩ := windows U₀ U₁ joint back
    have passage := tri.outer.passage H hw ad num bank chart pair' ka ia ki ij jl
      split.tests split.independent
    exact ⟨r,b',Y₀,Y₁,Z,l,A',G',D₀,D₁,D₂,gr',gb,pr,pb,pd,rd,rr,post,jl,first,second,
      mid,seed,ext',rest,privA,privB,tri,passage,obstruction⟩
  exact go.prefixBaseAtSplit H trees zz tr data lad tw ki ij ia num bank chart mask pair' ad
    comp.pattern left right' split.tests split.independent gt rt ls all'

#print axioms VectorPassages.prefixPassages
end IU4102.Native
