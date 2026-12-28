import IU4102JointRestoreRow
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

theorem TruncateAt.restore (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (bw : b ∈ w) (dw : d ∈ w)
    (mv : DiagramMove w a L W U D₂ Y) (raw : RawAddressData w a Z)
    (edit : TruncateAt w a k i j h Y Z T)
    (free : ∀ t, MarkedTarget S U k t → t ∈ d)
    (next : ∀ t, MarkedTarget S U i t → t ∈ d) (hd : sub h d)
    (bound : FiniteBlock w I z o N k i j d l) (near : Near w I z o N l Y Z)
    (keep : KeepsCells k d Y Z) (hb : sub h b) (c : V) :
    ∃ Q, RawAddressData w a Q ∧ PrivateRead k i c b S U Y Q ∧ OldUpper i j b S U Y Q ∧
      ∀ M₀, PrivateRectangle k i j c b b M₀ Q → FullWindow k i j c b h M₀ Z := by
  have ka := trees.height.1 _ ia _ (succMem ki)
  have subw := (omegaOrd H trees.nats).1 _ bw
  have ik : i ≠ k := by intro eq; subst k; exact noSelfMem H _ (succMem ki)
  have jk : j ≠ k := by intro eq; subst j; exact asymm H (succMem ki) (succMem ij)
  obtain ⟨low,hi⟩ := edit.boundary (c₀ := c) H trees num bank ki ij ia bw dw mv raw
    free next hd bound near
  obtain ⟨Q,rq,same,rest⟩ := edit.1.restoreRow H ka raw
  refine ⟨Q,rq,?_,?_,?_⟩
  · intro m t sm mt tb tp
    refine ⟨?_,?_⟩
    · intro x y tx ty
      cases rq.cellUnique ((relReplace same _ _).mp (keep _ _ (free _ ⟨m,sm,mt⟩) tx)) ty
      exact ⟨fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
    intro n r sn nr
    exact ((low _ _ sm mt tb tp).2 _ _ sn nr).trans (rest i _ _ ik)
  · exact fun _ _ sn nr _ tb => (hi _ _ sn nr _ tb).trans (rest j _ _ jk)
  intro M₀ rec'
  obtain ⟨_,_,_,links,_,top⟩ := edit
  refine ⟨fun _ tb tp _ _ tx ty => rec'.1 _ tb tp _ _ tx ((relReplace same _ _).mp ty),?_,?_⟩
  · intro t r tb rb rp
    exact ((rec'.2 _ _ tb rb).1 rp).trans
      ((links _ _ (subw _ tb) (subw _ rb)).trans (rest i _ _ ik)).symm
  intro t r tb rh
  exact (rec'.2 _ _ tb (hb _ rh)).2.trans ((top _ _ rh (subw _ tb)).trans (rest j _ _ jk)).symm


end IU4102.Native
