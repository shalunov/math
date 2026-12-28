import IU4102BareFusion
import IU4102MatchOpen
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


/-- A basic neighbourhood in the product of the two permutation spaces.
Only positions whose *column numbers* are below d are locked. -/
def KeepsDigits (N d U T : V) : Prop :=
  ∀ i m n l, rel U i m n → l ∈ d → (rel N i m l ∨ rel N i n l) → rel T i m n

theorem ActionPair.sameDigits (H : ZF V) (hw : omega w)
    (prod : StreamProduct w u v) (old : ActionPair w N u v U b)
    (new' : ActionPair w N u v T c) (dw : d ∈ w)
    (hold : KeepsDigits N d U T) : SameWord b c d := by
  obtain ⟨R,x,y,bx,by',rev,ax,ay⟩ := old
  obtain ⟨R',x',y',cx,cy,rev',ax',ay'⟩ := new'
  have sub := (omegaOrd H hw).1 d dw
  exact (prod.prefixEq _ _ _ _ _ _ _ bx by' cx cy dw).mpr
    ⟨ax.stable ax' sub fun _ _ _ _ mb bd mn => hold _ _ _ _ mn bd (.inl mb),
      ay.stable ay' sub fun _ _ _ _ mb bd mn =>
        (rev' _ _ _).mpr (hold _ _ _ _ ((rev _ _ _).mp mn) bd (.inr mb))⟩

/-- Match a genuinely finite target after freezing the old data through
a sufficient depth. The depth does not depend on the future target. -/
def FiniteOrbit (w a L W I z o N z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ D₀ D₁ : V) : Prop :=
  ∀ U₀ U₁ Y₀ Y₁ d,
    DiagramMove w a L W U₀ D₀ Y₀ → DiagramMove w a L W U₁ D₁ Y₁ →
    JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁ → d ∈ w →
    ∃ l, l ∈ w ∧ ∀ Y Z, RawAddressData w a Y → RawAddressData w a Z →
      TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ Y Z →
      Near w I z o N l Y₀ Y → Near w I z o N l Y₁ Z →
      (∀ m x, m ∈ l → (rel Y z₀ m x ↔ rel Y₀ z₀ m x)) →
      (∀ m x, m ∈ l → (rel Z z₀ m x ↔ rel Y₁ z₀ m x)) →
      ∀ c, c ∈ w → ∃ U₂ U₃ Y₂ Y₃,
        JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₂ U₃ ∧
        KeepsDigits N d U₀ U₂ ∧ KeepsDigits N d U₁ U₃ ∧
        DiagramMove w a L W U₂ D₀ Y₂ ∧ DiagramMove w a L W U₃ D₁ Y₃ ∧
        Near w I z o N c Y Y₂ ∧ Near w I z o N c Z Y₃

variable {P' : V}

theorem JointSpaceCode.packMoves (H : ZF V) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (prod : StreamProduct w u v)
    (spec : CodedWindow w a L W N u v k V₀ V₁ D₀ D₁ P)
    (subspec : JointSpaceCode w N u v k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ a L W P P')
    (mv₀ : DiagramMove w a L W U₀ D₀ Y₀) (mv₁ : DiagramMove w a L W U₁ D₁ Y₁)
    (joint : JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁)
    (gs : maps s w w) (sy : val V₀ s Y₀) (sz : val V₁ s Y₁) :
    ∃ r t b c, r ∈ P' ∧ val u r s ∧ val v r t ∧ val u t b ∧ val v t c ∧
      ActionPair w N u v U₀ b ∧ ActionPair w N u v U₁ c := by
  obtain ⟨b,gb,left⟩ := mv₀.per.pack H num bank prod
  obtain ⟨c,gc,right'⟩ := mv₁.per.pack H num bank prod
  obtain ⟨t,tb,tc⟩ := prod.pair _ _ gb gc
  obtain ⟨r,rs,rt⟩ := prod.pair _ _ gs (typed prod.fst tb).1
  have p := (spec r).mpr ⟨⟨(typed prod.fst rs).1,s,t,b,c,Y₀,Y₁,rs,rt,tb,tc,sy,
    sz,⟨U₀,mv₀.per,left,mv₀.acts⟩,⟨U₁,mv₁.per,right',mv₁.acts⟩⟩,
    t,b,c,U₀,U₁,rt,tb,tc,left,right',joint.prefixBank⟩
  exact ⟨r,t,b,c,(subspec _).mpr ⟨p,t,b,c,_,_,rt,tb,tc,left,right',joint⟩,rs,rt,tb,tc,left,right'⟩

#print axioms ActionPair.sameDigits
#print axioms JointSpaceCode.packMoves
end IU4102.Native
