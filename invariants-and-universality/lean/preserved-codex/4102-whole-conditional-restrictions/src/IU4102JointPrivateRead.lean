import IU4102JointAncestry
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

def SlotRead (k b x y : V) : Prop :=
  (∀ n, n ∈ b → (ColumnZero k x n ↔ ColumnZero k y n)) ∧ (lim k → SameWord x y b)

def slotReadF (k b x y : Nat) : F :=
  both (.all (.imp (.mem 0 (b+1)) (iffF (columnZeroF (k+1) (x+1) 0)
    (columnZeroF (k+1) (y+1) 0)))) (.imp (limF k) (internalSameWordF x y b))

theorem slotReadS (ρ : Nat → V) (k b x y : Nat) :
    sat (slotReadF k b x y) ρ ↔ SlotRead (ρ k) (ρ b) (ρ x) (ρ y) := by
  simp only [slotReadF,SlotRead,andS,iffS,sat,columnZeroS,limS,internalSameWordS,push]

def PrivateRead (k i c b S U Y Z : V) : Prop :=
  ∀ m t, row S k m → rel U k m t → t ∈ b → ¬ Incident c t →
    (∀ x y, rel Y k t x → rel Z k t y → SlotRead k b x y) ∧
    ∀ n r, row S i n → rel U i n r → (LinkBit Y i r t ↔ LinkBit Z i r t)

def privateReadF (k i c b S U Y Z : Nat) : F :=
  .all (.all (.imp (rowF (S+2) (k+2) 1) (.imp (relF (U+2) (k+2) 1 0)
    (.imp (.mem 0 (b+2)) (.imp (.imp (incidentF (c+2) 0) .bot)
      (both (.all (.all (.imp (relF (Y+4) (k+4) 2 1) (.imp (relF (Z+4) (k+4) 2 0)
        (slotReadF (k+4) (b+4) 1 0)))))
      (.all (.all (.imp (rowF (S+4) (i+4) 1) (.imp (relF (U+4) (i+4) 1 0)
        (iffF (linkBitF (Y+4) (i+4) 0 2) (linkBitF (Z+4) (i+4) 0 2))))))))))))

theorem privateReadS (ρ : Nat → V) (k i c b S U Y Z : Nat) :
    sat (privateReadF k i c b S U Y Z) ρ ↔
      PrivateRead (ρ k) (ρ i) (ρ c) (ρ b) (ρ S) (ρ U) (ρ Y) (ρ Z) := by
  simp only [privateReadF,PrivateRead,andS,sat,iffS,rowS,relS,Not,incidentS,linkBitS,slotReadS,push]

theorem RawAddressData.matchSlot (H : ZF V) (hw : omega w) (raw : RawAddressData w a Z)
    (tx : rel Z k t x) :
    ∃ h, maps h w w ∧ ∀ b y, b ∈ w → PayloadRequest k b h y → SlotRead k b y x := by
  by_cases lk : lim k
  · obtain ⟨f,kf,fx⟩ := tx
    have gx := (typed (raw.limit _ _ kf lk) fx).2
    refine ⟨x,gx,fun b y bw req => ⟨?_,fun _ n v nb => (req.1 lk n v nb).symm⟩⟩
    intro n nb
    have nz : ¬ ∃ j, succ j k := lk.2
    simp only [ColumnZero,nz,false_and,or_false,lk,or_true,true_and,req.1 lk n _ nb]
  obtain ⟨h,gh,read⟩ := matchingBase H hw k x
  refine ⟨h,gh,fun b y bw req => ⟨?_,fun h => (lk h).elim⟩⟩
  intro n nb
  obtain ⟨v,nv⟩ := total gh ((omegaOrd H hw).1 _ bw _ nb)
  exact (req.2 _ _ nb nv).trans (read _ _ nv).symm

end IU4102.Native
