import IU4102MatchFilling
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


/-- One new slot may be either endpoint of the observed incidence.
    All inherited assignments are compared on the original source. -/
theorem LinkFit.extend (H : ZF V) (ki : succ k i)
    (att : Attachment w a L W S U T U' r m t) (move : DiagramMove w a L W U' D Y)
    (fit : LinkFit k i b S U D Z)
    (down : i = r → ∀ y, y ∈ b → MarkedTarget S U k y →
      (LinkBit Y i t y ↔ LinkBit Z i t y))
    (up : k = r → ∀ x, x ∈ b → MarkedTarget S U i x →
      (LinkBit Y i x t ↔ LinkBit Z i x t)) : LinkFit k i b T U' D Z := by
  intro c n x y tc tn cx ny xb yb
  have transport := move.link H ki cx ny
  rcases (att.entries i c).mp tc with sc|⟨eir,rfl⟩
  · have old := att.grows.pull att.old sc cx
    rcases (att.entries k n).mp tn with sn|⟨ekr,rfl⟩
    · exact fit _ _ _ _ sc sn old (att.grows.pull att.old sn ny) xb yb
    subst r
    have eq := move.per.single ny att.hits
    subst y
    exact transport.trans (up rfl x xb ⟨c,sc,old⟩)
  subst r
  have eq := move.per.single cx att.hits
  subst x
  rcases (att.entries k n).mp tn with sn|⟨eki,_⟩
  · exact transport.trans (down rfl y yb ⟨n,sn,att.grows.pull att.old sn ny⟩)
  subst k
  exact (irref H i (succMem ki)).elim

theorem BaseFit.extend (att : Attachment w a L W S U T U' r m t)
    (fit : BaseFit k b S U D Z)
    (fresh : k = r → ∀ p q n, rel D k m p → rel Z k t q → n ∈ b →
      (ColumnZero k p n ↔ ColumnZero k q n)) : BaseFit k b T U' D Z := by
  intro c x p q n tc cx xb cp xq nb
  rcases (att.entries k c).mp tc with sc|⟨ekr,rfl⟩
  · exact fit _ _ _ _ _ sc (att.grows.pull att.old sc cx) xb cp xq nb
  subst r
  have eq := att.grows.2.1.single cx att.hits
  subst x
  exact fresh rfl p q n cp xq nb

theorem MarkedUp.matching (H : ZF V) (hw : omega w) (bw : b ∈ w)
    (req : maps g w w) (read : ∀ n v, val g n v → (LinkBit Z i n t ↔ void v))
    (up : MarkedUp Y i t S U b g) :
    ∀ x, x ∈ b → MarkedTarget S U i x → (LinkBit Y i x t ↔ LinkBit Z i x t) := by
  intro x xb marked
  obtain ⟨v,xv⟩ := total req ((omegaOrd H hw).1 _ bw x xb)
  exact (up _ _ xb xv marked).trans (read _ _ xv).symm

theorem ReadsDown.matching (H : ZF V) (hw : omega w) (bw : b ∈ w)
    (req : maps g w w) (read : ∀ n v, val g n v → (LinkBit Z i t n ↔ void v))
    (down : ReadsDown Y i t b g) :
    ∀ y, y ∈ b → (LinkBit Y i t y ↔ LinkBit Z i t y) := by
  intro y yb
  obtain ⟨v,yv⟩ := total req ((omegaOrd H hw).1 _ bw y yb)
  exact (down _ _ yb yv).trans (read _ _ yv).symm


end IU4102.Native
