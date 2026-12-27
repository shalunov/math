import IU4102LockRepair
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



def OperationalClash (w a L W I z o N k u v M r p₄ p₅ D₀ D₁ T₀ D' s : V) : Prop :=
  ∀ b, b ∈ w → ∃ S₀ S₁ U₀ U₁ l t d,
    PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ D₀ D₁ s b ∧
    MarkBank w a L W S₀ ∧ MarkBank w a L W S₁ ∧
    l ∈ w ∧ maps t w w ∧ Locks u v M r t ∧ SameWord s t b ∧ sub b d ∧
    Passes w D' t ∧ Served w T₀ l t d ∧
    (∀ q U' Y, maps q w w → Locks u v M r q → KeepsAssignments S₀ U₀ U' →
      DiagramMove w a L W U' D₀ Y → val p₄ q Y → ¬ row T₀ l q ∧ ¬ SameWord t q d) ∧
    RepairsTrace w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ T₀ s b

theorem SectionClash.escape (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a)
    (ki : succ k i) (ia : i ∈ a)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j) (zk : void k)
    (tests : TraceTests w I z o i c₃ p₄ T₀) (sh : SharedLabels w a L W k c₃ True)
    (tr : PartTrials w a L W k i D₀ (fun m => ¬ Incident c₃ m)) (clash : SectionClash w a L W I z o N k u v M r p₄ p₅ D₀ D₁ T₀ D' s) :
    OperationalClash w a L W I z o N k u v M r p₄ p₅ D₀ D₁ T₀ D' s ∧ MeetsByIndex w a L W p₄ p₅ T₀ D₀ D₁ := by
  have more : OperationalClash w a L W I z o N k u v M r p₄ p₅ D₀ D₁ T₀ D' s := by
    intro b bw
    obtain ⟨S₀,S₁,U₀,U₁,l,t,d,win,b₀,b₁,lw,gt,lock,word,bd,pass,serve,bad⟩ := clash b bw
    exact ⟨S₀,S₁,U₀,U₁,l,t,d,win,b₀,b₁,lw,gt,lock,word,bd,pass,serve,bad,
      win.serviceTrace H trees num bank chart pair' ka ki ia mask zk tests sh b₀ b₁ tr⟩
  obtain ⟨z,zw,_⟩ := trees.nats.1.1
  obtain ⟨_,_,_,_,l,_,_,_,_,_,lw,_,_,_,_,_,_,_,repair⟩ := more z zw
  obtain ⟨_,_,V',Y,Z,q,_,win,_,_,_,_,_,_,_,gq,_,_,pass,_⟩ :=
    repair k i z z z z l ka ia zw zw zw zw lw
  exact ⟨more,q,Y,Z,gq,pass,win.code₀,win.code₁,⟨V',win.move₀⟩,_,win.move₁⟩


end IU4102.Native
