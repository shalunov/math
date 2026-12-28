import IU4102NativeFixedOrbitLimit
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


theorem RelativeOuterExtension.fuseFixed (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (raw₀ : RawAddressData w a D₀) (raw₁ : RawAddressData w a D₁)
    (ad : AD w) (ka : k ∈ a)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pre : RawBelow D₀ D₁ k)
    (ext' : RelativeOuterExtension w a L W I z o N k p₄ p₅ D D₀ D₁) :
    ∃ s Z₀ Z₁ U₀ U₁, maps s w w ∧ Passes w D s ∧
      val p₄ s Z₀ ∧ val p₅ s Z₁ ∧ DiagramMove w a L W U₀ D₀ Z₀ ∧ DiagramMove w a L W U₁ D₁ Z₁ ∧
      FixesBelow U₀ k ∧ FixesBelow U₁ k := by
  obtain ⟨P,spec⟩ := codedWindow H w a L W N u v k p₄ p₅ D₀ D₁
  obtain ⟨Q,relative⟩ := fixedWindow H w N u v k P
  obtain ⟨A,pull⟩ := pullComponents H w u D
  have prod := pair'.splice.product
  have dense := relative.dense H trees num bank chart prod pair'.graphs ka raw₀ raw₁ spec pull ext'
  obtain ⟨U,act,id'⟩ := identityAction H w a L W
  obtain ⟨d,dw,empty⟩ := trees.nats.1.1
  have cl : ParentsClosed w a L W d := by
    rintro i m _ _ ⟨_,⟨t,td,_⟩,_⟩
    exact (empty t td).elim
  have m₀ := identityActualDiagram H trees act id' raw₀
  have m₁ := identityActualDiagram H trees act id' raw₁
  obtain ⟨s,sd,st⟩ := (pair'.coverage H trees.nats num bank chart mask
    (trees.height.1 _ ka) D₀ D₁).mpr ⟨(chart.space _).mpr raw₀,(chart.space _).mpr raw₁,pre⟩
  have win : PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ d d U U D₀ D₁ s d :=
    ⟨sd,st,m₀,m₁,fun _ _ _ _ => Iff.rfl,cl,cl,dw,
      fun l _ _ _ ld => (empty _ ld).elim,fun l _ _ _ ld => (empty _ ld).elim⟩
  have fix : FixesBelow U k := fun j m n _ => id' j m n
  obtain ⟨x,_,_,_,xp,_⟩ := relative.pack num bank H prod spec win (typed pair'.graphs.1 sd).1 fix fix
  obtain ⟨r,gr,pass,limit⟩ := dense.branch H trees.nats ad
    (fun _ y => ((spec _).mp ((relative _).mp y).1).1.1) ⟨x,xp⟩
  exact relative.close H trees num bank chart pair' raw₀ raw₁ spec pull gr pass limit
#print axioms RelativeOuterExtension.fuseFixed
end IU4102.Native
