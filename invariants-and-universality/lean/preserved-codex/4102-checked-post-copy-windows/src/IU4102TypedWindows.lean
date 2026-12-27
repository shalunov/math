import IU4102MiddleWindows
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



def StartsWith (w a L W I z o N k p₄ p₅ D₀ D₁ : V) (Accept : V → V → V → Prop) : Prop :=
  ∀ b, b ∈ w → ∃ S₀ S₁ U Y₀ Y₁ r, MarkBank w a L W S₀ ∧ MarkBank w a L W S₁ ∧
    PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U U Y₀ Y₁ r b ∧ maps r w w ∧ Accept U Y₀ Y₁

theorem startsWith (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a)
    (below : RawBelow D₀ D₁ k) (rd : RawAddressData w a D₀) (rt : RawAddressData w a D₁)
    (act : TreeAction w a L W U) {Accept : V → V → V → Prop}
    (ready : ∀ Y₀ Y₁, DiagramMove w a L W U D₀ Y₀ → DiagramMove w a L W U D₁ Y₁ → Accept U Y₀ Y₁) :
    StartsWith w a L W I z o N k p₄ p₅ D₀ D₁ Accept := by
  intro b bw
  obtain ⟨Y₀,t₀⟩ := (act.still k k).run H trees rd
  obtain ⟨Y₁,t₁⟩ := (act.still k k).run H trees rt
  have common : BankBelow U U k := fun _ _ _ _ => Iff.rfl
  have same := t₀.below H trees t₁ ka common below
  obtain ⟨r,sy,sz⟩ := (pair'.coverage H trees.nats num bank chart mask (trees.height.1 k ka) Y₀ Y₁).mpr
    ⟨(chart.space _).mpr t₀.target,(chart.space _).mpr t₁.target,same⟩
  obtain ⟨z₀,zw,zz⟩ := trees.nats.1.1
  have empty : ∀ i m, ¬ row z₀ i m := fun _ _ ⟨_,⟨v,vz,_⟩,_⟩ => zz v vz
  have init : MarkBank w a L W z₀ :=
    ⟨fun _ _ _ _ sm => (empty _ _ sm).elim, z₀,zw,fun _ _ sm => (empty _ _ sm).elim⟩
  obtain ⟨S₀,m₀,_,w₀⟩ := init.recordWindow H trees num bank t₀ bw
  obtain ⟨S₁,m₁,_,w₁⟩ := init.recordWindow H trees num bank t₁ bw
  exact ⟨S₀,S₁,U,Y₀,Y₁,r,m₀,m₁,⟨sy,sz,t₀,t₁,common,m₀.1,m₁.1,bw,w₀,w₁⟩,
    (typed pair'.graphs.1 sy).1,ready _ _ t₀ t₁⟩

def TypedWindows (w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ p₁ p₃ q₃ q₁ p₄ p₅ D₀ D₂ : V) : Prop :=
  StartsWith w a L W I z o N k p₄ p₅ D₀ D₂
    (fun U Y₀ Y₁ => JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U U ∧ TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ Y₀ Y₁) ∧ MiddleWindows w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ p₁ p₃ q₃ q₁ p₄ p₅ D₀ D₂

theorem typedWindows (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a)
    (below : RawBelow D₀ D₁ k) (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (out : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (rd : RawAddressData w a D₀) (rt : RawAddressData w a D₁)
    (typed' : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₁) (reach : MiddleExtension w a L W i j c₀ p₀ p₁ p₃ q₃ q₁ D₁) :
    TypedWindows w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ p₁ p₃ q₃ q₁ p₄ p₅ D₀ D₁ := by
  obtain ⟨U,joint⟩ := jointIdentity H w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀
  exact ⟨startsWith H trees num bank chart mask pair' ka below rd rt joint.left
    (fun _ _ u' v' => ⟨joint,joint.transport H trees ka ki ij out mid u' v' typed'⟩),
    middleWindows H trees num bank chart mask pair' ka below ki ij ia out mid typed' reach⟩

end IU4102.Native
