import IU4102LockTransport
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



def StripService (w I z o N k u v p₄ p₅ D t f Y₀ Y₁ b : V) : Prop :=
  ∃ M q, (∀ j, j ∈ M ↔ BottomStrip w I z o N k b j) ∧ maps q w w ∧
    (∃ s, maps s w w ∧ Locks u v M q s ∧ val p₄ s Y₀ ∧ val p₅ s Y₁) ∧
    ∀ s d n, maps s w w → Locks u v M q s → d ∈ w → n ∈ w →
    ∃ r l Z₀ Z₁, maps r w w ∧ SameWord s r d ∧ sub d l ∧ Locks u v M q r ∧
      Passes w D r ∧ Served w D n r l ∧ val p₄ r Z₀ ∧ val p₅ r Z₁ ∧
      KeepPayloads k b Y₀ Z₀ ∧ KeepPayloads k b Y₁ Z₁ ∧ ¬ Observed t f Z₀ Z₁

theorem RawBelow.keep (low : RawBelow A Y i) (ki : succ k i)
    (keep : KeepPayloads k b A Z) : KeepPayloads k b Y Z := by
  rintro m x mb ⟨r,kr,mx⟩
  exact keep m x mb ⟨r,(low _ (succMem ki) _).mpr kr,mx⟩

theorem SafeSection.service (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ki : succ k i) (ia : i ∈ a) (zk : void k)
    (bw : b ∈ w) (strip : ∀ j, j ∈ M ↔ BottomStrip w I z o N k b j)
    (q₀ : val p₄ q Z₀) (q₁ : val p₅ q Z₁)
    (left : RawBelow Z₀ Y₀ i) (right' : RawBelow Z₁ Y₁ i)
    (yx : Y₀ ∈ X) (tx : Y₁ ∈ X)
    (safe : SafeSection w u v M D q) (miss : MissesThroughout w t f p₄ p₅ D) :
    StripService w I z o N k u v p₄ p₅ D t f Y₀ Y₁ b := by
  obtain ⟨A,all'⟩ := headMask H w I z o N i
  obtain ⟨s,gs,lock,sy,st⟩ := pair'.startLocked H trees num bank chart mask all' zk ia q₀ q₁ yx tx left right'
  have ma : sub M A := by
    intro j jm
    obtain ⟨m,n,_,pos⟩ := (strip j).mp jm
    exact (pos.head num bank all').mpr (succMem ki)
  have keep : Locks u v M q s := by
    intro x y l r qx qy sl sr
    obtain ⟨le',ri⟩ := lock _ _ _ _ qx qy sl sr
    exact ⟨le'.cut ma,ri.cut ma⟩
  refine ⟨M,q,strip,(typed pair'.graphs.1 q₀).1,⟨s,gs,keep,sy,st⟩,?_⟩
  intro x d n gx qx dw nw
  obtain ⟨r,l,gr,qr,same,dl,pass,serve⟩ := safe _ _ _ gx qx dw nw
  obtain ⟨V₀,rv⟩ := total pair'.graphs.1 gr
  obtain ⟨V₁,rt⟩ := total pair'.graphs.2 gr
  obtain ⟨p₀,p₁⟩ := IndependentChart.keepStrip H trees num bank chart mask pair' ki ia zk bw strip qr q₀ q₁ rv rt
  exact ⟨r,l,V₀,V₁,gr,same,dl,qr,pass,serve,rv,rt,left.keep ki p₀,right'.keep ki p₁,
    fun eq => miss _ gr pass ⟨_,_,rv,rt,eq⟩⟩

def PhysicalSections (w a L W I z o N k u v p₄ p₅ D t f D₀ D₁ : V) : Prop :=
  ∀ U₀ U₁ Y₀ Y₁, DiagramMove w a L W U₀ D₀ Y₀ → DiagramMove w a L W U₁ D₁ Y₁ →
    ∀ b, b ∈ w → StripService w I z o N k u v p₄ p₅ D t f Y₀ Y₁ b

theorem PayloadSections.transport (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ki : succ k i) (ia : i ∈ a) (zk : void k) (ad : AD w) (tests : RealTests w D)
    (miss : MissesThroughout w t f p₄ p₅ D)
    (supply : PayloadSections w a L W I z o N k u v D r) (r₀ : val p₄ r A) (r₁ : val p₅ r G)
    (left : RawBelow A D₀ i) (right' : RawBelow G D₁ i) : PhysicalSections w a L W I z o N k u v p₄ p₅ D t f D₀ D₁ := by
  intro U₀ U₁ Y₀ Y₁ mv₀ mv₁ b bw
  have prod := pair'.splice.product
  obtain ⟨M,strip⟩ := bank.strip H k b
  obtain ⟨x,y,x₀,x₁,q,rx,ry,mx,my',q₀,q₁,safe⟩ :=
    supply.atWindow H trees num bank prod ad tests (typed pair'.graphs.1 r₀).1 bw strip
      mv₀.per mv₁.per
  obtain ⟨z',rz,zA⟩ := (pair'.fst _ _).mp r₀
  cases unique prod.fst rx rz
  have yg := (pair'.emptySplice H mask zk rx ry _).mp r₁
  obtain ⟨Z₀,xz⟩ := total chart.fn mx.1
  obtain ⟨Z₁,yz⟩ := total chart.fn my'.1
  exact safe.service H trees num bank chart mask pair' ki ia zk bw strip ((pair'.fst _ _).mpr ⟨_,q₀,xz⟩)
    ((pair'.emptySplice H mask zk q₀ q₁ _).mpr yz)
    (chart.moveBelow H trees num bank ia mv₀ left zA xz mx)
    (chart.moveBelow H trees num bank ia mv₁ right' yg yz my')
    ((chart.space _).mpr mv₀.target) ((chart.space _).mpr mv₁.target) miss


end IU4102.Native
