import IU4102LockOpen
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



def RigidBottom (D k : V) : Prop :=
  ∀ m n x, rel D k m x → rel D k n x → m = n

theorem PhysicalChart.rigid (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (ka : k ∈ a) (xd : val p x D) (free : FreeColumns w I z o x) (zk : void k) :
    RigidBottom D k := by
  intro m n y my' ny
  have raw := (chart.space _).mp (typed chart.fn xd).2
  have dom {t : V} (ty' : rel D k t y) : t ∈ w := by
    obtain ⟨f,kf,fy⟩ := ty'
    exact (typed (raw.base k f kf zk) fy).1
  obtain ⟨l,ml⟩ := bank.slot ka (dom my')
  obtain ⟨r,nr⟩ := bank.slot ka (dom ny)
  have eq := (free.noCollision H hw num (typed chart.fn xd).1 (bank.typeOf ml).2.2
    (bank.typeOf nr).2.2 ((chart.cell bank xd ml).mp my') ((chart.cell bank xd nr).mp ny)).mp rfl
  subst l
  exact (bank.distinct num ml nr).2

theorem RigidBottom.agree (rigid : RigidBottom D k) (low : RawBelow D Y i) (ki : succ k i) :
    RigidBottom Y k := by
  rintro m n x ⟨f,kf,mx⟩ ⟨g,kg,nx⟩
  exact rigid m n x ⟨f,(low _ (succMem ki) _).mpr kf,mx⟩ ⟨g,(low _ (succMem ki) _).mpr kg,nx⟩

theorem RigidBottom.fixes (rigid : RigidBottom D k) (zk : void k)
    (ki : succ k i) (low : RawBelow D Y i) (move : DiagramMove w a L W U D Y)
    (mn : rel U k m n) : m = n := by
  obtain ⟨x,mx⟩ := move.source.cellAt (move.per.types mn).1 (move.per.types mn).2.1
  obtain ⟨f,kf,nx⟩ := move.bottomFixed zk mn mx
  exact rigid m n x mx ⟨f,(low _ (succMem ki) _).mpr kf,nx⟩

theorem ClassBits.blocks (H : ZF V) (ka : k ∈ a) (zk : void k) (ki : succ k i)
    (rigid : RigidBottom D k) (bits : ClassBits D i c p)
    (group : InGroup p m n) (low : RawBelow D Y i) (move : DiagramMove w a L W U D Y)
    (mr : rel U i m r) (ns : rel U i n s) : ¬ TraceSplit w i c Y r s := by
  rintro ⟨l,lw,⟨b,bl⟩,yes,no⟩
  obtain ⟨t,tl⟩ := move.per.ontoAt ka lw
  cases rigid.fixes zk ki low move tl
  exact no ((move.link H ki ns tl).mp
    ((bits m n _ group ⟨b,bl,bl⟩).mp ((move.link H ki mr tl).mpr yes)))


end IU4102.Native
