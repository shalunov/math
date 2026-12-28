import IU4102JointRows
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

theorem ThroughRows.link (same : ThroughRows k i j Y Z)
    (r : V) (low : r = k ∨ r = i ∨ r = j) (m n : V) :
    LinkBit Y r m n ↔ LinkBit Z r m n := by
  simp only [LinkBit,rel,same _ low]

theorem ThroughRows.first (zk : void k) (same : ThroughRows k i j Y Z)
    (old : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ Y D₂) : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ Z D₂ := by
  obtain ⟨_,join,down,mid,cross,up,other⟩ := old
  have one := same.link i (.inr (.inl rfl))
  have two := same.link j (.inr (.inr rfl))
  refine ⟨fun _ x => False.elim (zk _ x),?_,?_,mid,?_,?_,other⟩
  · intro m n eq v
    rw [← join _ _ eq]
    simp only [rel,same k (.inl rfl)]
  · exact fun m n l g h => (one m l).symm.trans ((down _ _ _ g h).trans (one n l))
  · exact fun m n r b g h => (one m r).symm.trans (cross _ _ _ _ g h)
  exact fun m n l g h => (two m l).symm.trans ((up _ _ _ g h).trans (two n l))

theorem TailTest.transport (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (zk : void k) (tail' : OutsideRows w I z o N k i j S) (sect : TailTest w u v S h g₀ D A)
    (old : MeetsByIndex w a L W p₄ p₅ A D₀ D₁) :
    ∃ Y₀ Y₁, RawAddressData w a Y₀ ∧ RawAddressData w a Y₁ ∧
      ThroughRows k i j D₀ Y₀ ∧ ThroughRows k i j D₁ Y₁ ∧
      MeetsByIndex w a L W p₄ p₅ D Y₀ Y₁ := by
  have prod := pair'.splice.product
  obtain ⟨r,l,m,gr,pass,rl,rm,fl,fm⟩ := old
  obtain ⟨s,⟨x,y,x',y',rx,ry,sx,sy,hx,hy⟩,ok⟩ := sect.complete H trees.nats prod gr pass
  obtain ⟨_,rx',xl⟩ := (pair'.fst _ _).mp rl
  cases unique prod.fst rx rx'
  have ym := (pair'.emptySplice H mask zk rx ry _).mp rm
  have gs := (typed prod.fst sx).1
  obtain ⟨l',xl'⟩ := total chart.fn hx.1
  obtain ⟨m',ym'⟩ := total chart.fn hy.1
  obtain ⟨Y₀,yl,eq₀,ml⟩ := (tail'.same H trees.nats num bank chart xl xl' hx).pullBack
    H trees fl ((chart.space _).mp (typed chart.fn xl').2)
  obtain ⟨Y₁,yr,eq₁,mr⟩ := (tail'.same H trees.nats num bank chart ym ym' hy).pullBack
    H trees fm ((chart.space _).mp (typed chart.fn ym').2)
  exact ⟨Y₀,Y₁,yl,yr,eq₀,eq₁,s,l',m',gs,ok,(pair'.fst _ _).mpr ⟨_,sx,xl'⟩,
    (pair'.emptySplice H mask zk sx sy _).mpr ym',ml,mr⟩

end IU4102.Native
