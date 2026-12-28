import IU4102JointOuterRequests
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

theorem ReserveSource.rebase (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (ad : AD w)
    (ka : k ∈ a) (ki : succ k i) (ia : i ∈ a)
    (gf : maps f₂ w w) (fi : inj f₂) (off : OffRank w I z o N k S)
    (good : ∀ x, maps x w w → Passes w A x → GoodSection w S T x)
    (fit : ∀ x Y, val p x Y → Passes w T x → PartTrials w a L W k i Y (Incident c₂))
    (src : ReserveSource w i c₂ p D₂ A)
    (join : GoodSection w N₀ M b) (gb : maps b w w) :
    ∃ d t Y, FixedHead w b N₀ d t ∧ Passes w M t ∧
      RawAddressData w a Y ∧ LabelRead w I z o k f₂ Y d ∧ PartTrials w a L W k i Y (Incident c₂) ∧
      (∀ n m, n ∈ w → Incident c₂ m → (LinkBit Y i n m ↔ LinkBit D₂ i n m)) := by
  have hw := trees.nats
  obtain ⟨x,Z,gx,xz,links,px⟩ := src
  obtain ⟨U,gu,sat⟩ := good x gx px
  obtain ⟨V',gv,serve⟩ := join
  obtain ⟨C,gc,lift'⟩ := residualWire H hw num bank ad gf fi k gv
  obtain ⟨J,gj,read⟩ := intersectTests H hw gu gc
  obtain ⟨y,gy,py⟩ := passRealTests H hw ad gj
  obtain ⟨d,gd,pd,al⟩ := lift' y gy ((read y).mp py).2
  obtain ⟨t,_,cut⟩ := fixedHead H gb N₀ gd
  have ht := (cut t).mpr rfl
  obtain ⟨l,gl,cut'⟩ := fixedHead H gx S gy
  have hl := (cut' l).mpr rfl
  obtain ⟨Y,ly⟩ := total chart.fn gl
  have yx := (typed chart.fn ly).2
  have eq := chart.offRank H hw num bank off xz ly hl ia (by intro h; subst i; exact noSelfMem H k (succMem ki))
  refine ⟨d,t,Y,ht,serve _ _ gd pd ht,(chart.space _).mp yx,
    (al.insert off hl).onEndpoint H hw num bank chart gf ka gd yx ly (fun _ => Iff.rfl),
    fit _ _ ly (sat y l gy ((read y).mp py).1 hl),?_⟩
  intro n m nw mc
  rw [links _ _ nw mc]
  simp only [LinkBit,rel,eq]

end IU4102.Native
