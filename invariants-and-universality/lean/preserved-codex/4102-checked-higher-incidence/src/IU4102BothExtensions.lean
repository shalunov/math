import IU4102MiddleExtension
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



def RichSide (w a L W i j p q D : V) : Prop :=
  ∃ f, FibreInjection w a L W i f ∧
    (∀ t m r, val f t m → val q t r → val p m r) ∧ FibreTrials w a L W i j f D

theorem PairSide.richTests (H : ZF V) (ad : AD w) (num : PairNumbering w I z o)
    (trees : AddressTrees w a L W) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (side : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀) :
    ∃ T, RealTests w T ∧ ∀ x D Y, val p x D → Passes w T x → RawAfter a D Y k →
      RichSide w a L W i j p₂ q₂ Y := by
  obtain ⟨f,fi,read⟩ := side.classes.transversal H trees.nats side.sharedClasses
  obtain ⟨T,gt,run⟩ := fibreTrials H ad num trees bank chart ki ij ia fi
  exact ⟨T,gt,fun x D Y xd pass tail' => ⟨f,fi,read,run x D Y xd pass tail'⟩⟩

def BothExtensions (w a L W i j c₀ c₁ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D : V) : Prop :=
  MiddleExtension w a L W i j c₀ p₀ p₁ p₃ q₃ q₁ D ∧
  MiddleExtension w a L W i j c₁ p₁ p₀ p₂ q₂ q₀ D

theorem MiddleRealization.extensionsFrom (H : ZF V) (hw : omega w) (ha : ord a) (ia : i ∈ a)
    (ki : succ k i) (ij : succ i j)
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (mid : MiddleRealization w a k c₂ D₀ D₁ Z i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D₂)
    (seed : TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂)
    (l : RichSide w a L W i j p₂ q₂ Y₀) (r' : RichSide w a L W i j p₃ q₃ Y₁)
    (links₀ : ∀ m n, LinkBit Y₀ i m n ↔ LinkBit D₀ i m n)
    (links₁ : ∀ m n, LinkBit Y₁ i m n ↔ LinkBit D₁ i m n)
    (grid : GridTrials w a L W i j p₀ p₁ Z) :
    BothExtensions w a L W i j c₀ c₁ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D₂ := by
  obtain ⟨_,fi₀,read₀,tr₀⟩ := l
  obtain ⟨_,fi₁,read₁,tr₁⟩ := r'
  have other (m b : V) (mw : m ∈ w) (bw : b ∈ w) (nl : ¬ Incident c₀ b)
      (nr : ¬ Incident c₁ b) : LinkBit D₂ i m b ↔ LinkBit Z i m b := by
    refine (mid.bits ia m b mw bw).trans ⟨?_,fun bit => .inr (.inr ⟨nl,nr,bit⟩)⟩
    rintro (left|right'|free)
    · exact (nl left.incident).elim
    · exact (nr right'.incident).elim
    exact free.2.2
  have ji : j ≠ i := by intro e'; subst j; exact noSelfMem H i (succMem ij)
  have jk : j ≠ k := by
    intro eq
    subst j
    exact noSelfMem H i ((ordMember ha ia).1 k (succMem ki) i (succMem ij))
  have above (m b : V) : LinkBit D₂ j m b ↔ LinkBit Z j m b := by
    constructor
    · rintro ⟨r,⟨f,jf,mr⟩,br⟩
      exact ⟨r,⟨f,(mid.outside j jk ji f).mpr jf,mr⟩,br⟩
    rintro ⟨r,⟨f,jf,mr⟩,br⟩
    exact ⟨r,⟨f,(mid.outside j jk ji f).mp jf,mr⟩,br⟩
  exact ⟨grid.extendClass H hw pat.grid.left pat.out₁ pat.mid₁ fi₁ read₁ tr₁
    seed.left.2.2.2.1 (fun m n r b mn rb =>
      (links₁ m r).trans (seed.right.2.2.2.2.1 m n r b mn rb)) other above,
    grid.swap.extendClass H hw pat.grid.right pat.out₀ pat.mid₀ fi₀ read₀ tr₀
    seed.right.2.2.2.1 (fun m n r b mn rb =>
      (links₀ m r).trans (seed.left.2.2.2.2.1 m n r b mn rb)) (fun m b mw bw nr nl => other m b mw bw nl nr) above⟩

theorem MiddleRealization.extensions (H : ZF V) (hw : omega w) (ha : ord a) (ia : i ∈ a)
    (ki : succ k i) (ij : succ i j)
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (mid : MiddleRealization w a k c₂ D₀ D₁ Z i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D₂)
    (seed : TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂)
    (l : RichSide w a L W i j p₂ q₂ D₀) (r' : RichSide w a L W i j p₃ q₃ D₁)
    (grid : GridTrials w a L W i j p₀ p₁ Z) :
    BothExtensions w a L W i j c₀ c₁ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D₂ :=
  mid.extensionsFrom H hw ha ia ki ij pat seed l r' (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) grid

theorem BothExtensions.install (H : ZF V) (ha : ord a) (ia : i ∈ a)
    (ki : succ k i) (ij : succ i j)
    (mid : SplitChart w I z o a D₂ k f X u₂) (rx : val u₂ r x₂)
    (ext' : BothExtensions w a L W i j c₀ c₁ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D₂) :
    BothExtensions w a L W i j c₀ c₁ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ x₂ := by
  have ik : i ≠ k := by intro eq; subst k; exact noSelfMem H i (succMem ki)
  have jk : j ≠ k := by
    intro eq
    subst j
    exact noSelfMem H i ((ordMember ha ia).1 k (succMem ki) i (succMem ij))
  exact ⟨ext'.1.kept (mid.link rx ik) (mid.link rx jk),ext'.2.kept (mid.link rx ik) (mid.link rx jk)⟩

end IU4102.Native
