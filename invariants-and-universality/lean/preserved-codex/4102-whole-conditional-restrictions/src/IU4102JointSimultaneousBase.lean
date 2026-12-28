import IU4102JointCompatibleWords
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

def SimultaneousBase (w a L W I z o N X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ V₀ V₁ V₂ V₃ D : V) : Prop :=
  ∀ U₀ U₁, RealTests w U₀ → RealTests w U₁ →
    ∃ D₀ D₁ D₂, TripleCore w a L W X B E I z o N k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ ∧ MeetsByIndex w a L W p₄ p₅ D D₀ D₁ ∧
      DenseOverSplit w k V₀ V₁ U₀ D₀ D₂ ∧ DenseOverSplit w k V₂ V₃ U₁ D₁ D₂ ∧
      OnSplit w k V₀ V₁ V₂ V₃ U₀ U₁ D₀ D₁ D₂ ∧
      BothMatrices w a L W I z o N k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ V₀ V₁ V₂ V₃ D₀ D₁ D₂ ∧
      ∀ T₀ T₁, MatrixTests w k i j c₀ V₁ T₀ → MatrixTests w k i j c₁ V₃ T₁ →
        ReachesThree w a L W V₀ V₁ V₂ V₃ p₄ p₅ T₀ T₁ D D₀ D₁ D₂

set_option maxHeartbeats 1800000 in
theorem PassingSupply.simultaneousBase (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (zk : void k) (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ad : AD w)
    (supply : PassingSupply w a L W X O R B E I z o N θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D p priv₀ priv₁) (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃) (left : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (right' : OpenTypedChart w a I z o N X k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃) (famB : fam B (el X))
    (tests : RealTests w D) (miss : MissesThroughout w t f p₄ p₅ D) :
    SimultaneousBase w a L W I z o N X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ V₀ V₁ V₂ V₃ D := by
  intro U₀ U₁ tests₀ tests₁
  have hw := trees.nats
  have ka := trees.height.1 _ ia _ (succMem ki)
  have prod := pair'.splice.product
  obtain ⟨f₂,g₀,g₁,h₀,h₁,labels⟩ := pat.tripleLabels H hw ad
  have col := labels.colours
  obtain ⟨L',gl,lift₀⟩ := left.fullSections H hw num bank ad chart ka zk prod ki ij
    pat.mid₀.common labels.left col.first col.i₀ col.sep₀₁ tests₀
  obtain ⟨R',gr,lift₁⟩ := right'.fullSections H hw num bank ad chart ka zk prod ki ij
    pat.mid₁.common labels.right col.first col.i₀ col.sep₀₂ tests₁
  obtain ⟨A,ga,read⟩ := intersectTests H hw gl gr
  obtain ⟨D₀,D₁,D₂,x,core,outer,reserve,gx,pa,hd,ht,hm⟩ :=
    supply.jointBase H trees zz tr zk ki ij ia num bank chart mask pair' ad pat labels
      famB tests miss ga
  have seed := core.seed
  have first := (lift₀ x gx ((read _).mp pa).1).dense H hw num chart left ka zk
    labels.left.labels col.first seed.in₀ seed.in₂ gx hd hm
  have second := (lift₁ x gx ((read _).mp pa).2).dense H hw num chart right' ka zk
    labels.right.labels col.first seed.in₁ seed.in₂ gx ht hm
  obtain ⟨r,Y₀,Y₂,gr,pr,r₀,r₂,d₀,d₂⟩ := first.obtainMatch hw left seed.in₀ seed.in₂ seed.left
  obtain ⟨s,Y₁,Y₃,gs,ps,s₁,s₃,d₁,d₃⟩ := second.obtainMatch hw right' seed.in₁ seed.in₂ seed.right
  have mat := core.matrices H trees zz tr num bank chart prod ad ki ij ia pat left right' reserve
  refine ⟨D₀,D₁,D₂,core,outer,first,second,
    ⟨r,s,Y₀,Y₁,Y₂,Y₃,gr,gs,pr,ps,r₀,r₂,s₁,s₃,d₀,d₁,d₂,d₃⟩,mat,?_⟩
  intro T₀ T₁ l r'
  exact ⟨(mat _ _ l r').2.2.1,(mat _ _ l r').2.2.2,outer⟩

end IU4102.Native
