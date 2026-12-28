import IU4102JointPrivateCells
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

def ScheduledEnd (w I z o N k h₀ h₁ p₄ p₅ u v S A D₀ D₁ : V) : Prop :=
  ∃ r x y b Y Z, val u r x ∧ val v r y ∧ val p₄ r Y ∧ val p₅ r Z ∧
    (∀ g, val Y k g ↔ val D₀ k g) ∧ (∀ g, val Z k g ↔ val D₁ k g) ∧
    maps b w w ∧ GoodSection w S A b ∧
    AlignedDigits w I z o N k h₀ x b ∧ AlignedDigits w I z o N k h₁ y b

set_option maxHeartbeats 2400000 in
theorem PassingSupply.scheduleEndpoints (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (zk : void k) (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ad : AD w)
    (supply : PassingSupply w a L W X O R B E I z o N θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D p priv₀ priv₁) (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃) (labels : TripleLabels w c₀ c₁ c₃ c₄ f₂ g₀ g₁ h₀ h₁) (tests : RealTests w D) (miss : MissesThroughout w t f p₄ p₅ D)
    (join : RealTests w T₀) (background : RealTests w T₁) (N₀ : V) :
    ∃ D₀ D₁ D₂, TripleCore w a L W X B E I z o N k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ ∧ MeetsByIndex w a L W p₄ p₅ D D₀ D₁ ∧
      ScheduledEnd w I z o N k h₀ h₁ p₄ p₅ u v N₀ T₀ D₀ D₁ ∧
      ReserveSource w i c₂ p D₂ T₁ := by
  have hw := trees.nats
  have ka := trees.height.1 _ ia _ (succMem ki)
  have prod := pair'.splice.product
  obtain ⟨_,mix⟩ := splicer H prod N₀
  obtain ⟨E',ge,goodE⟩ := mix.goodSections H hw ad join
  obtain ⟨F,prior,lookup⟩ := prod.alignedSections H hw num bank ad labels.left.labels
    labels.left.inject labels.right.labels labels.right.inject labels.disjoint k ge
  obtain ⟨R',tail'⟩ := outsideRows H w I z o N k i j
  obtain ⟨h,g₂,A,sect⟩ := prod.tailTest H hw ad tests R'
  obtain ⟨P,gp,patch⟩ := prod.patchTests H hw ad num sect.tests
  obtain ⟨M,gm,read⟩ := intersectTests H hw tests gp
  have miss' : MissesThroughout w t f p₄ p₅ M := fun x gx pass => miss x gx ((read x).mp pass).1
  obtain ⟨G,gG,choose⟩ := prod.payloadSections H trees num bank ki ia zk ad gm
  obtain ⟨J,gj,both'⟩ := intersectTests H hw gG prior
  obtain ⟨r,b,Y₀,Y₁,Z,l,A',G',D₀,D₁,D₂,gr,gb,pr,pb,_,ry,rz,⟨Y,by',tail₀⟩,_,side₀,side₁,
    mid,_,_,_,_,_,tri,_⟩ := supply J T₁ gj background
  obtain ⟨pg,pt⟩ := (both' r).mp pr
  obtain ⟨x,y,t',rx,ry',gt',hit',ax,ay⟩ := lookup r gr pt
  have left := side₀.throughSplit H trees.height ij ia
  have right' := side₁.throughSplit H trees.height ij ia
  have start := IndependentChart.physicalStart H trees num bank chart mask pair' ki ia zk
    ry rz left right'
  have choices := (choose r gr pg).candidates H trees num bank chart mask pair' ki ia zk ad
    gm miss' ry rz left right'
  have step := (choices.select H trees num bank chart mask pair' ka zk start).sections
    H trees zz tr zk ki ij ia num bank chart mask pair' tail' tri.first tri.second sect patch gp
    (fun x px => ((read x).mp px).2)
  have hit := step.fuse H trees num bank chart pair' ((chart.space _).mp tri.seed.in₀)
    ((chart.space _).mp tri.seed.in₁) ad ka tri.beginOuter
  obtain ⟨Z₀,Z₁,rd,rt,one,two,outer⟩ :=
    sect.transport H trees num bank chart mask pair' zk tail' hit
  exact ⟨Z₀,Z₁,D₂,tri.retainCore H trees num bank chart mask pair' zk ki ij ia pat
    rd rt one two,outer,⟨r,x,y,t',Y₀,Y₁,rx,ry',ry,rz,
    fun v => (left _ (succMem ki) v).trans (one _ (.inl rfl) v),
    fun v => (right' _ (succMem ki) v).trans (two _ (.inl rfl) v),gt',goodE _ gt' hit',ax,ay⟩,
    b,Y,gb,by',reserveBitsFrom H ki ia mid tail₀,pb⟩

end IU4102.Native
