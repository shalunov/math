import IU4102JointSlides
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


theorem IndependentChart.indexWindows (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (trees : AddressTrees w a L W) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S ↔ j ∈ w ∧ HeadMask w I z o N k j) (ka : sub k a)
    (pair' : IndependentChart w X p u v S g p₀ p₁) :
    IndexWindows w a L W p₀ p₁ := by
  intro x y d gx gy dw
  have hw := trees.nats
  have prod := pair'.splice.product
  obtain ⟨x₀,xx₀⟩ := total prod.fst gx
  obtain ⟨x₁,xx₁⟩ := total prod.snd gx
  obtain ⟨y₀,yy₀⟩ := total prod.fst gy
  obtain ⟨y₁,yy₁⟩ := total prod.snd gy
  obtain ⟨U,act,far⟩ := displacedAction H num bank trees dw
  obtain ⟨g₀,h₀,og₀,oh₀,wx₀,wy₀,head⟩ := far.windows H num bank trees act chart
    (typed prod.fst xx₀).2 (typed prod.fst yy₀).2 dw
  obtain ⟨g₁,h₁,og₁,oh₁,wx₁,wy₁,tail'⟩ := far.windows H num bank trees act chart
    (typed prod.snd xx₁).2 (typed prod.snd yy₁).2 dw
  obtain ⟨b,l⟩ := prod.couple H hw og₀ og₁
  obtain ⟨c,r'⟩ := prod.couple H hw oh₀ oh₁
  refine ⟨b,c,l.op,r'.op,l.inside dw prod og₀ og₁ xx₀ xx₁ wx₀ wx₁,
    r'.inside dw prod oh₀ oh₁ yy₀ yy₁ wy₀ wy₁,?_⟩
  intro r i j ri rj
  have gr := (typed l.op.fn ri).1
  obtain ⟨r₀,rr₀⟩ := total prod.fst gr
  obtain ⟨r₁,rr₁⟩ := total prod.snd gr
  obtain ⟨b₀,rb₀⟩ := total og₀.fn (typed prod.fst rr₀).2
  obtain ⟨b₁,rb₁⟩ := total og₁.fn (typed prod.snd rr₁).2
  obtain ⟨c₀,rc₀⟩ := total oh₀.fn (typed prod.fst rr₀).2
  obtain ⟨c₁,rc₁⟩ := total oh₁.fn (typed prod.snd rr₁).2
  obtain ⟨ib₀,ib₁⟩ := l.run r i r₀ r₁ b₀ b₁ ri rr₀ rr₁ rb₀ rb₁
  obtain ⟨jc₀,jc₁⟩ := r'.run r j r₀ r₁ c₀ c₁ rj rr₀ rr₁ rc₀ rc₁
  obtain ⟨D₀,bd₀⟩ := total chart.fn (typed og₀.fn rb₀).2
  obtain ⟨D₁,bd₁⟩ := total chart.fn (typed og₁.fn rb₁).2
  obtain ⟨T₀,ct₀⟩ := total chart.fn (typed oh₀.fn rc₀).2
  obtain ⟨T₁,ct₁⟩ := total chart.fn (typed oh₁.fn rc₁).2
  obtain ⟨id₀,ev₀⟩ := pair'.evaluate H hw num bank chart mask ka ib₀ ib₁ bd₀ bd₁
  obtain ⟨jt₀,ev₁⟩ := pair'.evaluate H hw num bank chart mask ka jc₀ jc₁ ct₀ ct₁
  have hd := head r₀ b₀ c₀ D₀ T₀ rb₀ rc₀ bd₀ ct₀
  have tl := tail' r₁ b₁ c₁ D₁ T₁ rb₁ rc₁ bd₁ ct₁
  constructor
  · intro D T id' jt
    exact ⟨U,(unique pair'.graphs.1 id₀ id') ▸ (unique pair'.graphs.1 jt₀ jt) ▸ hd⟩
  intro D T id' jt
  obtain ⟨hl,sl⟩ := ev₀ D id'
  obtain ⟨hr,sr⟩ := ev₁ T jt
  exact ⟨U,hd.splice tl ((chart.space D).mp (typed pair'.graphs.2 id').2)
    ((chart.space T).mp (typed pair'.graphs.2 jt).2) hl hr sl sr⟩

end IU4102.Native
