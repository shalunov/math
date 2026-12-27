import IU4102MatchWing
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

theorem OmissionTest.service (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (ch : RawChart w X V₀ V₁) (zk : void k) (ka : k ∈ a)
    (test : OmissionTest w k V₀ F₀ D)
    (good : AvoidRoster w k F₀ D₀) :
    JointService w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ D D₀ D₂ := by
  intro S₀ S₁ U₀ U₁ Y Z s d win joint m₀ m₁ n nw
  have pass := (test.2 s Y win.code₀).mpr (good.move zk ka win.move₀)
  obtain ⟨c,_,hit⟩ := test.1.serve H trees.nats pass win.length nw
  obtain ⟨T₀,t₀,inc₀,rec₀⟩ := m₀.recordWindow H trees num bank win.move₀ hit.1
  obtain ⟨T₁,t₁,inc₁,rec₁⟩ := m₁.recordWindow H trees num bank win.move₁ hit.1
  exact ⟨T₀,T₁,U₀,U₁,Y,Z,s,c,⟨t₀,joint.left,inc₀,fun _ _ _ _ h => h⟩,
    ⟨t₁,joint.right,inc₁,fun _ _ _ _ h => h⟩,joint,
    ⟨win.code₀,win.code₁,win.move₀,win.move₁,win.prefixEq,t₀.1,t₁.1,hit.1,rec₀,rec₁⟩,
    (typed ch.1 win.code₀).1,fun _ _ _ => Iff.rfl,hit⟩

theorem IndependentChart.strengthenLists (H : ZF V) (hw : omega w) (ha : ord a)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a) (zk : void k)
    (tests : RealTests w D) (left : fam G₀ (el w)) (right' : fam G₁ (el w)) :
    ∃ A, RealTests w A ∧ ∀ r Y Z, val p₄ r Y → val p₅ r Z →
      (Passes w A r ↔ Passes w D r ∧ AvoidRoster w k G₀ Y ∧ AvoidRoster w k G₁ Z) := by
  obtain ⟨first,second⟩ := pair'.bothSlots H hw ha num bank chart mask ka zk
  obtain ⟨L₀,g₀,t₀⟩ := first.enumerate H num pair'.graphs.1 left
  obtain ⟨L₁,g₁,t₁⟩ := second.enumerate H num pair'.graphs.2 right'
  obtain ⟨P,gp,use'⟩ := intersectTests H hw g₀ g₁
  obtain ⟨A,ga,read⟩ := intersectTests H hw tests gp
  refine ⟨A,ga,?_⟩
  intro r Y Z ry rz
  rw [read r,use' r,t₀ _ _ ry,t₁ _ _ rz]

theorem MeetsByIndex.retain (H : ZF V) (trees : AddressTrees w a L W) (ka : k ∈ a)
    (zk : void k) (hit : MeetsByIndex w a L W p₄ p₅ A D₀ D₁)
    (read : ∀ r Y Z, val p₄ r Y → val p₅ r Z →
      (Passes w A r ↔ Passes w D r ∧ AvoidRoster w k G₀ Y ∧ AvoidRoster w k G₁ Z)) :
    MeetsByIndex w a L W p₄ p₅ D D₀ D₁ ∧ AvoidRoster w k G₀ D₀ ∧ AvoidRoster w k G₁ D₁ := by
  obtain ⟨r,Y,Z,gr,pass,ry,rz,first,second⟩ := hit
  obtain ⟨pd,left,right'⟩ := (read _ _ _ ry rz).mp pass
  obtain ⟨_,mv₀⟩ := first.reverse H trees
  obtain ⟨_,mv₁⟩ := second.reverse H trees
  exact ⟨⟨r,Y,Z,gr,pd,ry,rz,first,second⟩,left.move zk ka mv₀,right'.move zk ka mv₁⟩

end IU4102.Native
