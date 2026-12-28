import IU4102JointOnSplit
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

set_option maxHeartbeats 2200000 in
theorem PassingSupply.allFullTests (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (zk : void k) (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ad : AD w)
    (supply : PassingSupply w a L W X O R B E I z o N θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D p priv₀ priv₁) (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃) (left : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (right' : OpenTypedChart w a I z o N X k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃) (gf : fam B (el X))
    (tests : RealTests w D) (miss : MissesThroughout w t f p₄ p₅ D)
    (tests₀ : RealTests w U₀) (tests₁ : RealTests w U₁) :
    ∃ D₀ D₁ D₂, TripleCore w a L W X B E I z o N k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ ∧ MeetsByIndex w a L W p₄ p₅ D D₀ D₁ ∧
      OnSplit w k V₀ V₁ V₂ V₃ U₀ U₁ D₀ D₁ D₂ := by
  have hw := trees.nats
  have ka := trees.height.1 _ ia _ (succMem ki)
  have prod := pair'.splice.product
  obtain ⟨f₂,g₀,g₁,h₀,h₁,labels⟩ := pat.tripleLabels H hw ad
  obtain ⟨A,ga,read⟩ := labels.traceTests H trees num bank chart ad prod ka zk ki ij
    pat left right' tests₀ tests₁
  obtain ⟨P,gp,get⟩ := prod.alignedSections H hw num bank ad labels.left.labels
    labels.left.inject labels.right.labels labels.right.inject labels.disjoint k ga
  obtain ⟨D₀,D₁,T₂,tri,_,outer,r,b,Y₀,Y₁,pr,_,ry,rz,first,second⟩ :=
    supply.retainReserve H trees zz tr zk ki ij ia num bank chart mask pair' ad pat
      tests miss gp tests
  obtain ⟨x,y,z',rx,ry',gz,ok,ax,ay⟩ := get r (typed pair'.graphs.1 ry).1 pr
  obtain ⟨x',rx',xy⟩ := (pair'.fst _ _).mp ry
  cases unique prod.fst rx rx'
  have yz := (pair'.emptySplice H mask zk rx ry' _).mp rz
  have hd := ax.onEndpoint H hw num bank chart labels.left.labels ka gz tri.seed.in₀ xy first
  have ht := ay.onEndpoint H hw num bank chart labels.right.labels ka gz tri.seed.in₁ yz second
  obtain ⟨D₂,core,hm,_⟩ := tri.rebase H trees num bank chart mask pair' zk ki ij ia pat labels
    gf gz hd ht
  exact ⟨D₀,D₁,D₂,core,outer,(read z' gz ok).onSplit H hw num chart ka zk labels left right'
    gz core.seed hd ht hm⟩

end IU4102.Native
