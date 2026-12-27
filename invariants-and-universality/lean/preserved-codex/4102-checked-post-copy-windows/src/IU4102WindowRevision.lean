import IU4102PairCylinder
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



structure Revision (w a L W k S U V' : V) : Prop where
  per : TreeAction w a L W V'
  keep : KeepsAssignments S U V'
  before : BankBelow U V' k

theorem TreeAction.still (act : TreeAction w a L W U) (k S : V) : Revision w a L W k S U U :=
  ⟨act,fun _ _ _ _ mn => mn, fun _ _ _ _ => Iff.rfl⟩

theorem Revision.run (H : ZF V) (trees : AddressTrees w a L W)
    (raw : RawAddressData w a D) (change : Revision w a L W k S U U') :
    ∃ T, DiagramMove w a L W U' D T := by
  obtain ⟨T,rt,read⟩ := change.per.diagram H trees raw
  exact ⟨T,change.per,raw,rt,(read T).mpr rfl⟩

theorem PairWindow.revise (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a)
    (below : RawBelow D₀ D₁ k)
    (old : PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ Y₀ Y₁ r b)
    (a₀ : Revision w a L W k S₀ U₀ U₂) (a₁ : Revision w a L W k S₁ U₁ U₃) :
    ∃ Y₂ Y₃ s, PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₂ U₃ Y₂ Y₃ s b ∧ maps s w w ∧ SameWord r s b := by
  obtain ⟨Y₂,t₀⟩ := a₀.run H trees old.move₀.source
  obtain ⟨Y₃,t₁⟩ := a₁.run H trees old.move₁.source
  have prefixEq : BankBelow U₂ U₃ k := fun i ik m n => (a₀.before i ik m n).symm.trans
    ((old.prefixEq i ik m n).trans (a₁.before i ik m n))
  have same := t₀.below H trees t₁ ka prefixEq below
  obtain ⟨s,gs,rs,sy,sz⟩ := pair'.reopen H trees.nats num bank chart mask
    (trees.height.1 k ka) old.code₀ old.code₁ ((chart.space _).mpr t₀.target)
    ((chart.space _).mpr t₁.target) same old.length (old.win₀.near H old.move₀ t₀ a₀.keep)
    (old.win₁.near H old.move₁ t₁ a₁.keep)
  exact ⟨Y₂,Y₃,s,⟨sy,sz,t₀,t₁,prefixEq,old.closed₀,old.closed₁,old.length,
    old.win₀.more a₀.keep,old.win₁.more a₁.keep⟩,gs,rs⟩

theorem PairWindow.start (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a)
    (below : RawBelow D₀ D₁ k)
    (rd : RawAddressData w a D₀) (rt : RawAddressData w a D₁) :
    ∃ U₀ Y₀ Y₁ r z₀, void z₀ ∧ PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ z₀ z₀ U₀ U₀ Y₀ Y₁ r z₀ := by
  obtain ⟨U₀,per,_⟩ := identityAction H w a L W
  obtain ⟨Y₀,t₀⟩ := (per.still k k).run H trees rd
  obtain ⟨Y₁,t₁⟩ := (per.still k k).run H trees rt
  have common : BankBelow U₀ U₀ k := fun _ _ _ _ => Iff.rfl
  have same := t₀.below H trees t₁ ka common below
  obtain ⟨r,sy,sz⟩ := (pair'.coverage H trees.nats num bank chart mask (trees.height.1 k ka) Y₀ Y₁).mpr
    ⟨(chart.space _).mpr t₀.target,(chart.space _).mpr t₁.target,same⟩
  obtain ⟨z₀,zw,zz⟩ := trees.nats.1.1
  have cl : ParentsClosed w a L W z₀ := by
    rintro i m _ _ ⟨t,⟨_,xt,_⟩,_⟩
    exact (zz _ xt).elim
  exact ⟨U₀,Y₀,Y₁,r,z₀,zz,sy,sz,t₀,t₁,common,cl,cl,zw,
    fun l _ _ _ lb => (zz l lb).elim,fun l _ _ _ lb => (zz l lb).elim⟩


end IU4102.Native
