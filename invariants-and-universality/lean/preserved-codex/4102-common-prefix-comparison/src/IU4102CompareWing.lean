import IU4102WingChart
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

def Compared (X R B E k c₀ c₁ x y : V) (priv : Prop) : Prop :=
  (∃ J J', val B x J ∧ val B y J' ∧ SimplePrefix E J k ∧
    ∀ m n, SameNode E J J' k m n ↔ SharedIndex c₀ c₁ m n) ∧
  FirstSplit X R k x y ∧
    (StrictAt X R B E k x y ↔ ¬ priv) ∧ ¬ StrictAt X R B E k y x ∧
    (ForkAt X R B E k x y ↔ priv)

theorem FixedDiagram.compareWing (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q) (num : PairNumbering w I z o) (ka : k ∈ a)
    (left : PairSide w a L W k i j c₀ p₀ q₀ e₀ priv₀ local₀)
    (right : PairSide w a L W k i j c₁ p₁ q₁ e₁ True local₁)
    (l : SplitChart w I z o a D₀ k h X u₀) (r' : SplitChart w I z o a D₁ k f X u₁)
    (wing : WingLabels w c₀ c₁ f g h) (fi : inj f) (fg : ApartRows f g)
    (dj : val B D₀ J₀) (good : SimplePrefix E J₀ k)
    (vx : val u₀ t x) (vy : val u₁ t y) (free : FreeColumns w I z o t)
    (pair' : TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ x y) : Compared X R B E k c₀ c₁ x y priv₀ := by
  have xx := (typed l.chart vx).2
  have yx := (typed r'.chart vy).2
  obtain ⟨J,xj⟩ := total data.family xx
  obtain ⟨J',yj⟩ := total data.family yx
  have old : ReadDiagrams w a L W P A G K M C E Q X B D₀ x J₀ J :=
    ⟨data.toFixedBank,hw,ha,lad,tw,dj,xj⟩
  have dgm : ReadDiagrams w a L W P A G K M C E Q X B x y J J' :=
    ⟨data.toFixedBank,hw,ha,lad,tw,xj,yj⟩
  have simple : SimplePrefix E J k := fun b bk r br =>
    good b bk r ((old.commonRead H ka (l.before H vx) b bk r).mpr br)
  have rx := dgm.lraw
  have ry := dgm.swap.lraw
  have coin (m n z' : V) (mz : rel x k m z') (nz : rel y k n z') : SharedIndex c₀ c₁ m n := by
    obtain ⟨s,xs,ms⟩ := mz
    obtain ⟨u,yu,nu⟩ := nz
    obtain ⟨b,mb⟩ := total l.slots (typed (rx.roster xs) ms).1
    obtain ⟨d,nd⟩ := total r'.slots (typed (ry.roster yu) nu).1
    exact (wing.exact fi fg mb nd).mp ((l.coincidence H hw num ka r' vx vy free mb nd
      ⟨s,xs,ms⟩ ⟨u,yu,nu⟩).mp rfl)
  have coin' (n m z : V) (nz : rel y k n z) (mz : rel x k m z) : SharedIndex c₁ c₀ n m := by
    obtain ⟨r,rm,rn⟩ := coin m n z mz nz
    exact ⟨r,rn,rm⟩
  obtain ⟨sp,lt',gt',fr⟩ := dgm.splitTests H data ka left right (.inr trivial) pair' simple
      (left.common.privateWitness hw ka rx coin) (right.common.privateWitness hw ka ry coin')
  refine ⟨⟨J,J',xj,yj,simple,?_⟩,sp,lt',fun g' => gt'.mp g' trivial,
    fr.trans ⟨And.left,fun pr => ⟨pr,trivial⟩⟩⟩
  intro m n
  constructor
  · intro node
    obtain ⟨_,mw,nw⟩ := dgm.extent node
    obtain ⟨u,mu⟩ := rx.cellAt ka mw
    obtain ⟨v,nv⟩ := ry.cellAt ka nw
    exact coin m n u mu ((dgm.reflectCell H ka pair'.1 simple node mu nv).symm ▸ nv)
  · intro sh
    have mw : m ∈ w := by
      obtain ⟨_,rm,_⟩ := sh
      exact (typed left.common.labels rm).2
    obtain ⟨u,mu⟩ := rx.cellAt ka mw
    exact dgm.commonCell H ka pair'.1 (sh.sameParent left.common right.common) mu
      ((pair'.2.1 m n sh u).mp mu)


end IU4102.Native
