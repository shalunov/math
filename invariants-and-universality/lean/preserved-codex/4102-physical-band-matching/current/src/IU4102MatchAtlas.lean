import IU4102MatchRegional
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

/-- Continuity in the actual column topology at every index. -/
def ReadsContinuously (w I z o N p₄ p₅ : V) : Prop :=
  ∀ s Z₀ Z₁, val p₄ s Z₀ → val p₅ s Z₁ →
    ∀ d, d ∈ w → ∃ l, l ∈ w ∧
      ∀ s' Y₀ Y₁, val p₄ s' Y₀ → val p₅ s' Y₁ → SameWord s' s l →
        Near w I z o N d Y₀ Z₀ ∧ Near w I z o N d Y₁ Z₁

structure FullTypedChart (w _a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ : V) : Prop where
  graphs : RawChart w X V₀ V₁
  continuous : ReadsContinuously w I z o N V₀ V₁
  exactRange : ∀ x y, (∃ r, val V₀ r x ∧ val V₁ r y) ↔
    x ∈ X ∧ y ∈ X ∧ TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ x y

theorem EscapesSplit.excludes
    (chart : PhysicalChart w a I z o N X p)
    (wing : Y ∈ X) (mid : Z ∈ X) (typed' : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ Y Z)
    (sep : EscapesSplit w a I z o N X k i r D₂ Z)
    (ch : SplitChart w I z o a D₂ k h X V₁) :
    ¬ FullTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ := by
  intro full
  obtain ⟨s,_,sz⟩ := (full.exactRange Y Z).mpr ⟨wing,mid,typed'⟩
  obtain ⟨_,_,_,_,no⟩ := sep
  apply no h V₁ s Z ch sz
  intro _ _ _ _ _ _ _ _ left right'
  cases ((chart.space _).mp mid).cellUnique left right'
  exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩

theorem CodedWindow.continuousLimit (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (graphs : RawChart w X p₄ p₅) (read : ReadsContinuously w I z o N p₄ p₅)
    (raw₀ : RawAddressData w a D₀) (raw₁ : RawAddressData w a D₁)
    (spec : CodedWindow w a L W N u v k p₄ p₅ D₀ D₁ P)
    (rs : val u r s) (sz₀ : val p₄ s Z₀) (sz₁ : val p₅ s Z₁)
    (limit : ∀ d, d ∈ w → ∃ y, y ∈ P ∧ SameWord y r d) :
    Reindexed w a L W D₀ Z₀ ∧ Reindexed w a L W D₁ Z₁ := by
  have hw := trees.nats
  obtain ⟨t,rt⟩ := total prod.snd (typed prod.fst rs).1
  obtain ⟨b,tb⟩ := total prod.fst (typed prod.snd rt).2
  obtain ⟨c,tc⟩ := total prod.snd (typed prod.snd rt).2
  obtain ⟨x₀,bx⟩ := total prod.fst (typed prod.fst tb).2
  obtain ⟨y₀,by'⟩ := total prod.snd (typed prod.fst tb).2
  obtain ⟨x₁,cx⟩ := total prod.fst (typed prod.snd tc).2
  obtain ⟨y₁,cy⟩ := total prod.snd (typed prod.snd tc).2
  have clusters : OrbitCluster w a L W I z o N D₀ Z₀ x₀ y₀ ∧ OrbitCluster w a L W I z o N D₁ Z₁ x₁ y₁ := by
    unfold OrbitCluster
    rw [← forall_and]
    intro d
    rw [← forall_and]
    intro dw
    obtain ⟨l,lw,get⟩ := read s _ _ sz₀ sz₁ d dw
    obtain ⟨h,hw',lh,dh⟩ := jointLength H hw lw dw
    obtain ⟨r',in',word⟩ := limit h hw'
    obtain ⟨s',t',b',c',Y₀,Y₁,rs',rt',tb',tc',sy₀,sy₁,pack₀,pack₁⟩ := ((spec _).mp in').1.2
    obtain ⟨ss,tt⟩ := (prod.prefixEq _ _ _ _ _ _ _ rs' rt' rs rt hw').mp word
    obtain ⟨bb,cc⟩ := (prod.prefixEq _ _ _ _ _ _ _ tb' tc' tb tc dw).mp (tt.cut dh)
    obtain ⟨near₀,near₁⟩ := get _ _ _ sy₀ sy₁ (ss.cut lh)
    exact ⟨pack₀.lift prod raw₀ ((chart.space _).mp (typed graphs.1 sy₀).2) bx by' dw bb near₀,
      pack₁.lift prod raw₁ ((chart.space _).mp (typed graphs.2 sy₁).2) cx cy dw cc near₁⟩
  exact ⟨clusters.1.reindex H trees num bank chart raw₀ (typed graphs.1 sz₀).2
    (typed prod.fst bx).2 (typed prod.snd by').2,clusters.2.reindex H trees num bank chart raw₁
    (typed graphs.2 sz₁).2 (typed prod.fst cx).2 (typed prod.snd cy).2⟩


end IU4102.Native
