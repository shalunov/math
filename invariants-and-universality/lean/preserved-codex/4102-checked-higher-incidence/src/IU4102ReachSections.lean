import IU4102RelabelSplit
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



theorem SingletonWing.graphs
    (src : SingletonWing w a L W I z o X k c₃ c₀ D₀ D₂ u₀ u₂) : RawChart w X u₀ u₂ := by
  obtain ⟨_,_,_,_,_,l,m⟩ := src.charts
  exact ⟨l.chart,m.chart⟩

theorem rawMeets (H : ZF V) (trees : AddressTrees w a L W)
    (space : ∀ d, d ∈ X ↔ RawAddressData w a d)
    (ch : RawChart w X p₄ p₅)
    (gr : maps r w w) (pr : Passes w D r) (rx : val p₄ r x) (ry : val p₅ r y) :
    MeetsByIndex w a L W p₄ p₅ D x y :=
  ⟨r,x,y,gr,pr,rx,ry,Reindexed.refl H trees ((space x).mp (typed ch.1 rx).2),
    Reindexed.refl H trees ((space y).mp (typed ch.2 ry).2)⟩

theorem EndpointLift.reached (H : ZF V) (trees : AddressTrees w a L W)
    (space : ∀ d, d ∈ X ↔ RawAddressData w a d)
    (src : RawChart w X u₀ u₁) (dst : RawChart w X p₄ p₅)
    (bx : val u₀ b x) (by' : val u₁ b y) (lift' : EndpointLift w D p₄ p₅ u₀ u₁ b) :
    MeetsByIndex w a L W p₄ p₅ D x y := by
  obtain ⟨r,x',y',gr,pr,bx',by'',rx,ry⟩ := lift'
  cases unique src.1 bx bx'
  cases unique src.2 by' by''
  exact rawMeets H trees space dst gr pr rx ry

/-- Two independently labelled adjacent row charts over one background.
The third test is on the full, unrestricted independent chart. -/
def ReachesOnSections (w a L W X O R B E I z o k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
    D₀ D₁ D₂ t u₀ u₁ u₂ S p₄ p₅ f D : V) : Prop :=
  ∀ V₀ V₁ V₂ V₃, SingletonWing w a L W I z o X k c₃ c₀ D₀ D₂ V₀ V₁ →
    SingletonWing w a L W I z o X k c₄ c₁ D₁ D₂ V₂ V₃ →
  ∀ H₀ H₁ H₂, history w H₀ → history w H₁ → history w H₂ →
  ∃ x d, PhysicalWindow w O u₀ u₁ u₂ D₀ D₁ D₂ H₀ H₁ H₂ x d ∧
  ∀ U₀ U₁ U₂, RealTests w U₀ → RealTests w U₁ → RealTests w U₂ →
  ∀ y l, maps y w w → l ∈ w → SameWord x y d → sub d l →
  ∃ r x₀ x₁ x₂, maps r w w ∧ SameWord y r l ∧
    Passes w S r ∧ Passes w U₂ r ∧ FreeColumns w I z o r ∧
    val u₀ r x₀ ∧ val u₁ r x₁ ∧ val u₂ r x₂ ∧
    (MatchesRead O H₀ D₀ x₀ ∧ MatchesRead O H₁ D₁ x₁ ∧ MatchesRead O H₂ D₂ x₂) ∧
    JointSplit X R B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      x₀ x₁ x₂ False False ∧
    ¬ Observed t f x₀ x₁ ∧ (¬ Observed t f x₀ x₂ ∨ ¬ Observed t f x₁ x₂) ∧
    ReachesThree w a L W V₀ V₁ V₂ V₃ p₄ p₅ U₀ U₁ D x₀ x₁ x₂

theorem FiniteDisagreement.reachSections (H : ZF V) (hw : omega w) (ad : AD w)
    (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (ka : k ∈ a)
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      False False local₀ local₁ local₂ local₃)
    (ch : ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂) (pair' : RawChart w X p₄ p₅)
    (finite : FiniteDisagreement w X O R B E I z o k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
    D₀ D₁ D₂ t u₀ u₁ u₂ S p₄ p₅ f D False False) :
    ReachesOnSections w a L W X O R B E I z o k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
    D₀ D₁ D₂ t u₀ u₁ u₂ S p₄ p₅ f D := by
  intro V₀ V₁ V₂ V₃ L' R' H₀ H₁ H₂ s₀ s₁ s₂
  have left : SingletonWing w a L W I z o X k c₃ c₀ D₀ D₂ u₀ u₂ :=
    ⟨⟨f₀,g₀,h₀,ch.labels.colours.i₀,ch.labels.left,ch.left,ch.mid⟩,pat.out₀.common,pat.mid₀.common⟩
  have right' : SingletonWing w a L W I z o X k c₄ c₁ D₁ D₂ u₁ u₂ :=
    ⟨⟨f₀,g₁,h₁,ch.labels.colours.i₀,ch.labels.right,ch.right,ch.mid⟩,pat.out₁.common,pat.mid₁.common⟩
  obtain ⟨x,d,window,refine'⟩ := finite H₀ H₁ H₂ s₀ s₁ s₂
  refine ⟨x,d,window,?_⟩
  intro U₀ U₁ U₂ g₀ g₁ g₂ y l gy lw xy dl
  obtain ⟨A,ga,one⟩ := left.relabel H hw ad num bank chart ka L' g₀
  obtain ⟨B',gb,two'⟩ := right'.relabel H hw ad num bank chart ka R' g₁
  obtain ⟨P,gp,get⟩ := intersectTests H hw ga gb
  obtain ⟨r,x₀,x₁,x₂,s,gr,yr,ps,pp,pu,free,rx,ry,rz,gs,pd,sx,sy,reads,split,miss,bad⟩ :=
    refine' P U₂ gp g₂ y l gy lw xy dl
  obtain ⟨pa,pb⟩ := (get r).mp pp
  exact ⟨r,x₀,x₁,x₂,gr,yr,ps,pu,free,rx,ry,rz,reads,split,miss,bad,
    (one r gr pa).reached H trees chart.space left.graphs L'.graphs rx rz,
    (two' r gr pb).reached H trees chart.space right'.graphs R'.graphs ry rz,
    rawMeets H trees chart.space pair' gs pd sx sy⟩

end IU4102.Native
