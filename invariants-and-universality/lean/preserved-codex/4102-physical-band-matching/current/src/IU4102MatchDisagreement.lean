import IU4102MatchFuse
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


def AdjacentConflict (w a L W X t f D₀ D₁ D₂ : V) : Prop :=
  ∀ V₀ V₁ V₂ V₃ U₀ U₁, RawChart w X V₀ V₁ → RawChart w X V₂ V₃ →
    MeetsByIndex w a L W V₀ V₁ U₀ D₀ D₂ → MeetsByIndex w a L W V₂ V₃ U₁ D₁ D₂ →
    ¬ (HitsThroughout w t f V₀ V₁ U₀ ∧ HitsThroughout w t f V₂ V₃ U₁)

theorem ReindexTriangle.outerConflict (tri : ReindexTriangle w a L W t f D₀ D₁ D₂)
    (outer : MeetsByIndex w a L W p₄ p₅ D D₀ D₁) (miss : MissesThroughout w t f p₄ p₅ D) :
    AdjacentConflict w a L W X t f D₀ D₁ D₂ := by
  rintro V₀ V₁ V₂ V₃ U₀ U₁ ch₀ ch₁ left right' ⟨yes₀,yes₁⟩
  exact tri.incompatible ch₀ ch₁ yes₀ yes₁ miss ⟨left,right',outer⟩

def LowOuter (w a L W X O R B E I z o N θ F₀ t T S p u v J : V) : Prop :=
  ∀ k i, void k → succ k i → i ∈ a →
    ∃ S' g p₄ p₅, (∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j) ∧
      IndependentChart w X p u v S' g p₄ p₅ ∧
      ∀ n f b, val F₀ n f → val J n b → k ∈ b → ∃ D,
        SplitTests w a L W X O R B E I z o θ F₀ t T S k p₄ p₅ f D ∧
        ∀ priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop,
        ∃ j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃, succ i j ∧
        PatternComparison w a L W X O R B E I z o θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ priv₀ priv₁ local₀ local₁ local₂ local₃ ∧
        (a = j ∨ succ j a → ∃ l D₀ D₁ D₂,
          TripleWindows w a L W X B E I z o N k i j l c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ ∧
          OuterExtension w a L W I z o N k p₄ p₅ D D₀ D₁ ∧
          MeetsByIndex w a L W p₄ p₅ D D₀ D₁ ∧ AdjacentConflict w a L W X t f D₀ D₁ D₂)

set_option maxHeartbeats 1300000 in
theorem LowService.fused (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q) (ad : AD w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D)
    (ls : MapList X R a θ F₀)
    (srv : LowService w a L W X O R B E I z o N θ F₀ t T S p u v J) :
    LowOuter w a L W X O R B E I z o N θ F₀ t T S p u v J := by
  have trees : AddressTrees w a L W := ⟨hw,ha,lad,data.spaced,data.words⟩
  intro k i zk ki ia
  have ka := ha.1 i ia k (succMem ki)
  obtain ⟨S',g,p₄,p₅,mask,pair',supply⟩ := srv k i zk ki ia
  refine ⟨S',g,p₄,p₅,mask,pair',?_⟩
  intro n f b nf nb kb
  obtain ⟨D,split,patterns⟩ := supply n f b nf nb kb
  refine ⟨D,split,?_⟩
  intro priv₀ priv₁ local₀ local₁ local₂ local₃
  obtain ⟨j,c₀,c₁,c₂,c₃,c₄,p₀,p₁,p₂,p₃,q₀,q₁,q₂,q₃,e₀,e₁,e₂,e₃,ij,comp,go⟩ :=
    patterns priv₀ priv₁ local₀ local₁ local₂ local₃
  refine ⟨j,c₀,c₁,c₂,c₃,c₄,p₀,p₁,p₂,p₃,q₀,q₁,q₂,q₃,e₀,e₁,e₂,e₃,ij,comp,?_⟩
  intro height
  obtain ⟨l,D₀,D₁,D₂,tri,ext'⟩ := go height
  have outer := ext'.fuse H trees num bank chart pair' ((chart.space _).mp tri.seed.in₀)
    ((chart.space _).mp tri.seed.in₁) ad ka tri.beginOuter
  have triangle := data.reindexTriangle H hw ha lad tw gt rt (ls.2 n f nf) D₀ D₁ D₂
  exact ⟨l,D₀,D₁,D₂,tri,ext',outer,triangle.outerConflict outer split.independent⟩


end IU4102.Native
