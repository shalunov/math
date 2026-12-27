import IU4102IndependentWindows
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


theorem FixedDiagram.observerDichotomy (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ad : AD w)
    (gt : graph t (el X) (cls (el X) (meet R a))) (rt : ∀ x D, val t x D → rawClass X R a x D)
    (ch : RawChart w X p₀ p₁) (win : IndexWindows w a L W p₀ p₁) (f : V) :
    ResidualHit w t f p₀ p₁ ∨ ResidualMiss w t f p₀ p₁ := by
  rcases agreementOrWindowMiss H hw ad t f p₀ p₁ with hit|⟨x,k,gx,kw,A,ta,miss⟩
  · exact .inl hit
  right
  obtain ⟨Z,eZ⟩ := hitSet H w t f p₀ p₁
  rcases windowOrResidual H hw ad Z with ⟨y,l,gy,lw,B',tb,hit⟩|⟨T,tests,no⟩
  · obtain ⟨d,dw,kd,ld⟩ := jointLength H hw kw lw
    obtain ⟨g,h,og,oh,wx,wy,act⟩ := win x y d gx gy dw
    obtain ⟨T,gt',pass⟩ := intersectTests H hw ta tb
    obtain ⟨D,gd,read⟩ := doubleTests H hw gt' og oh
    obtain ⟨r,gr,ok⟩ := passRealTests H hw ad gd
    obtain ⟨i,ri⟩ := total og.fn gr
    obtain ⟨j,rj⟩ := total oh.fn gr
    obtain ⟨pi',pj'⟩ := read r i j ri rj ok
    have gi := (typed og.fn ri).2
    have gj := (typed oh.fn rj).2
    have no := miss i gi ((wx r i ri).cut kd) ((pass i).mp pi').1
    obtain ⟨_,b,c,jb,jc,bc⟩ := (eZ j).mp (hit j gj ((wy r j rj).cut ld) ((pass j).mp pj').2)
    obtain ⟨u,iu⟩ := total ch.1 gi
    obtain ⟨v,iv⟩ := total ch.2 gi
    obtain ⟨left,right⟩ := act r i j ri rj
    have uv := (data.observedReindexed H hw ha lad tw gt rt
      (left u b iu jb) (right v c iv jc)).mpr bc
    exact (no ⟨u,v,iu,iv,uv⟩).elim
  exact ⟨T,tests,fun y gy pass ok => no y gy pass ((eZ y).mpr ⟨gy,ok⟩)⟩

theorem FixedDiagram.independentDisagreement (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ad : AD w) (obs : RawObservations w a X O Z N₀ z₀ i₁ i₂ i₃)
    (zz : void z₁) (tr : ∀ l n r, rel L l n r → TripleRank w a z₁ r)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (mask : ∀ j, j ∈ S ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (cut : ComeagerCut w I z o N X R t a f j) (kj : k ∈ j)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D) (gf : fam f (cls (el X) (meet R a))) (pair' : IndependentChart w X p u v S g p₀ p₁) :
    ResidualMiss w t f p₀ p₁ := by
  have trees : AddressTrees w a L W := ⟨hw,ha,lad,data.spaced,data.words⟩
  have win := pair'.indexWindows H num bank trees chart mask (ha.1 k (subOfLe ha cut.1 k kj))
  exact (data.observerDichotomy H hw ha lad tw ad gt rt pair'.graphs win f).resolve_left
    (data.independentObstruction H hw ha lad tw ad obs zz tr num bank chart mask cut kj gt rt gf pair')

end IU4102.Native
