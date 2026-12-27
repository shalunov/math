import IU4102MatchRoster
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

theorem IndependentChart.bothSlots (H : ZF V) (hw : omega w) (ha : ord a) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a) (zk : void k) :
    SlotOpenness w k p₄ ∧ SlotOpenness w k p₅ := by
  refine ⟨fun _ _ _ tw read =>
    ⟨slotOpen H hw num bank chart pair' ka tw read,
      slotDense H hw num bank chart pair' ka tw read⟩,?_⟩
  intro t x A tw read
  constructor
  · intro r ra
    obtain ⟨gr,Y,y,ry,ty',n,nw,ne⟩ := (read r).mp ra
    obtain ⟨l,pos⟩ := bank.position H hw num ka tw nw
    obtain ⟨b,bw,lb⟩ := hw.1.2 _ (pos.extent bank).1
    obtain ⟨Z,rz⟩ := total pair'.graphs.1 gr
    refine ⟨b,bw,?_⟩
    intro s gs rs
    obtain ⟨D,sd⟩ := total pair'.graphs.2 gs
    obtain ⟨T,st⟩ := total pair'.graphs.1 gs
    obtain ⟨q,tq⟩ := ((chart.space D).mp (typed pair'.graphs.2 sd).2).cellAt ka tw
    have near := (pair'.nearPair H hw num bank chart rz ry st sd bw rs).2
    have eq := (near _ _ _ _ _ _ (succMem lb) pos ty' tq).1
    exact (read s).mpr ⟨gs,D,q,sd,tq,n,nw,fun h' => ne (eq.trans h')⟩
  intro r b gr bw
  obtain ⟨n,nw,bound⟩ := slotBound H hw num bank bw
  obtain ⟨h,hw',opp⟩ := oppositeNat hw (ColumnZero k x n)
  obtain ⟨D,rd⟩ := total pair'.graphs.1 gr
  obtain ⟨T,rt⟩ := total pair'.graphs.2 gr
  have dx := (typed pair'.graphs.1 rd).2
  have tx := (typed pair'.graphs.2 rt).2
  obtain ⟨Z,zx,near₁,right'⟩ := chart.editBase H hw num bank tx ka hw' nw bound
  have refl : Near w I z o N b D D := by
    intro _ _ _ _ _ _ _ _ l r
    cases ((chart.space _).mp dx).cellUnique l r
    exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩
  obtain ⟨s,gs,eq,_,sz⟩ := pair'.reopen H hw num bank chart mask (ha.1 _ ka) rd rt
    dx zx (fun i ik => (zk i ik).elim) bw refl near₁
  obtain ⟨y,ty'⟩ := right'.edited.cellAt ka tw
  exact ⟨s,gs,eq,(read s).mpr ⟨gs,Z,y,sz,ty',n,nw,
    fun h' => opp ((right'.setBit _ _ ty').symm.trans h')⟩⟩

theorem AvoidRoster.move (zk : void k) (ka : k ∈ a)
    (ok : AvoidRoster w k F₀ D) (mv : DiagramMove w a L W U D Y) :
    AvoidRoster w k F₀ Y := by
  intro t m x tw mx
  obtain ⟨b,bt⟩ := mv.per.ontoAt ka tw
  obtain ⟨y,by',ne⟩ := ok b m x (mv.per.types bt).2.1 mx
  exact ⟨y,mv.bottomFixed zk bt by',ne⟩

end IU4102.Native
