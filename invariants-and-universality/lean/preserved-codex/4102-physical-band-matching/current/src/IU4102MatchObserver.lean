import IU4102MatchCofinal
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


def LowService (w a L W X O R B E I z o N θ F₀ t T S p u v J : V) : Prop :=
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
          OuterExtension w a L W I z o N k p₄ p₅ D D₀ D₁)

set_option maxHeartbeats 1200000 in
theorem ObserverPassages.lowService (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (ad : AD w)
    (obs : ObserverPassages w a L W X O R B E I z o N θ F₀ t T S p u v J) :
    LowService w a L W X O R B E I z o N θ F₀ t T S p u v J := by
  intro k i zk ki ia
  obtain ⟨S',g,p₄,p₅,mask,pair',supply⟩ := obs k (trees.height.1 i ia k (succMem ki))
  refine ⟨S',g,p₄,p₅,mask,pair',?_⟩
  intro n f b nf nb kb
  obtain ⟨D,split,patterns⟩ := supply n f b nf nb kb
  refine ⟨D,split,?_⟩
  intro priv₀ priv₁ local₀ local₁ local₂ local₃
  obtain ⟨i',j,c₀,c₁,c₂,c₃,c₄,p₀,p₁,p₂,p₃,q₀,q₁,q₂,q₃,e₀,e₁,e₂,e₃,ki',ij,comp,go,_⟩ :=
    patterns priv₀ priv₁ local₀ local₁ local₂ local₃
  cases succEq H ki ki'
  refine ⟨j,c₀,c₁,c₂,c₃,c₄,p₀,p₁,p₂,p₃,q₀,q₁,q₂,q₃,e₀,e₁,e₂,e₃,ij,comp,?_⟩
  intro height
  exact (go ia).realized H trees zz tr zk ki ij ia (firstThreeOfHeight zk ki ij height)
    num bank chart mask pair' ad split.tests split.independent

set_option maxHeartbeats 1600000 in
theorem lowWindowService (H : ZF V) {w a : V} (hw : omega w) (ad : AD w)
    (ha : ord a) (pa : ¬ void a) (cnt : emb (el a) (el w)) :
    ∃ L C E Q W P A G K M X B F' R Y q O t p S J z' o e N' h u v D,
      ladder w a L ∧ tower w a L C E Q ∧
      FixedDiagram w a L C E Q W P A G K M X B F' R Y q O ∧
      Presentation w X O R a Q S p ∧ PrefixGeometry Q a S ∧ Attained Q S a ∧
      graph t (el X) (cls (el X) (meet R a)) ∧
      (∀ x Z, val t x Z → rawClass X R a x Z) ∧
      PairNumbering w J z' o ∧ ColumnBank w a J z' o e N' ∧
      PhysicalChart w a J z' o N' X h ∧ StreamProduct w u v ∧ RealTests w D ∧
      (∀ x, maps x w w → (Passes w D x ↔ FreeColumns w J z' o x)) ∧
      ∀ θ F₀, ord θ → MapList X R a θ F₀ →
        ∃ Z U T j, ChartTable w X θ F₀ t Z U T ∧
          ObserverPassages w a L W X O R B E J z' o N' θ F₀ t T D h u v j ∧
          LowService w a L W X O R B E J z' o N' θ F₀ t T D h u v j := by
  obtain ⟨L,C,E,Q,W,P,A,G,K,M,X,B,F',R,Y,q,O,z,_,_,_,_,_,_,t,_,p,S,J,z',o,D,e,N',h,u,v,
    lad,tw,_,zz,tr,data,_,_,_,_,_,_,present,geometry,attained,gt,read,_,_,num,tests,free,
    bank,chart,prod,get,_⟩ := allHeightWindows H hw ad ha pa cnt
  have trees : AddressTrees w a L W := ⟨hw,ha,lad,data.spaced,data.words⟩
  refine ⟨L,C,E,Q,W,P,A,G,K,M,X,B,F',R,Y,q,O,t,p,S,J,z',o,e,N',h,u,v,D,lad,tw,data,
    present,geometry,attained,gt,read,num,bank,chart,prod,tests,free,?_⟩
  intro θ F₀ ht list
  obtain ⟨Z,U,T,j,tab,_,_,_,_,obs⟩ := get θ F₀ ht list
  exact ⟨Z,U,T,j,tab,obs,obs.lowService H trees zz tr num bank chart ad⟩


end IU4102.Native
