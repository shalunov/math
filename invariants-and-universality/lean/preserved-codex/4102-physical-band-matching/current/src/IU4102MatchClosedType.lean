import IU4102MatchClosedRows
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

theorem withinSide (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (raw : RawAddressData w a Y) (ki : succ k i) (ij : succ i j)
    (side : PairSide w a L W k i j c p q f priv₀ local₀)
    (ap : ∀ d, d ∈ w → ∃ A, RawAddressData w a A ∧ Near w I z o N d A Y ∧
      ClassBits A i c p ∧ ExtraBits A j p q f) :
    ClassBits Y i c p ∧ ExtraBits Y j p q f := by
  constructor
  · intro m n l mn ll
    obtain ⟨mw,nw⟩ := mn.types side.classes m n
    have lw := (ll.types side.common side.common).1
    apply Synchronized.bits H hw num bank raw raw ki mw nw lw lw
    intro d dw
    obtain ⟨A,rA,near,cls,_⟩ := ap d dw
    exact ⟨A,A,rA,rA,near,near,cls m n l mn ll⟩
  intro m n l mn ll
  obtain ⟨mw,nw⟩ := mn.types side.extra m n
  have lw := (ll.types side.classes side.classes).1
  apply Synchronized.bits H hw num bank raw raw ij mw nw lw lw
  intro d dw
  obtain ⟨A,rA,near,_,extra⟩ := ap d dw
  exact ⟨A,A,rA,rA,near,near,extra m n l mn ll⟩

theorem Synchronized.typed (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (raw : RawAddressData w a Y) (raw' : RawAddressData w a Z)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (below : RawBelow Y Z k)
    (sync : Synchronized w a I z o N Y Z (TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀)) :
    TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ Y Z := by
  obtain ⟨l₀,l₁⟩ := withinSide H hw num bank raw ki ij wing
    (sync.left (fun _ _ h => ⟨h.2.2.1,h.2.2.2.2.2.1⟩))
  obtain ⟨r₀,r₁⟩ := withinSide H hw num bank raw' ki ij mid
    (sync.right (fun _ _ h => ⟨h.2.2.2.1,h.2.2.2.2.2.2⟩))
  refine ⟨below,?_,l₀,r₀,?_,l₁,r₁⟩
  · intro m n both'
    obtain ⟨mw,nw⟩ := both'.types wing.common mid.common
    exact Synchronized.shared H hw num bank raw raw' ka mw nw
      (sync.map (fun _ _ h => h.2.1 m n both'))
  intro m n r s pair' common
  obtain ⟨mw,nw⟩ := pair'.types wing.classes mid.classes
  obtain ⟨rw,sw⟩ := common.types wing.common mid.common
  exact Synchronized.bits H hw num bank raw raw' ki mw nw rw sw
    (sync.map (fun _ _ h => h.2.2.2.2.1 m n r s pair' common))


end IU4102.Native
