import IU4102MatchRung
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


def OrbitCluster (w a L W I z o N D Z x y : V) : Prop :=
  ∀ d, d ∈ w → ∃ U R p q Y, DiagramMove w a L W U D Y ∧ Mirrors U R ∧
    Tape w N U p ∧ Tape w N R q ∧ SameWord p x d ∧ SameWord q y d ∧ Near w I z o N d Y Z

theorem OrbitCluster.reindex (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (raw : RawAddressData w a D) (zx : Z ∈ X)
    (gx : maps x w w) (gy : maps y w w)
    (cl : OrbitCluster w a L W I z o N D Z x y) : Reindexed w a L W D Z := by
  have hw := trees.nats
  have both' : TapeCluster w a L W N x y := by
    intro d dw
    obtain ⟨U,R,p,q,_,mv,rev,fwd,back,px,qy,_⟩ := cl d dw
    exact ⟨U,R,p,q,mv.per,rev,fwd,back,px,qy⟩
  obtain ⟨U,act,law⟩ := both'.action H hw num bank gx gy
  obtain ⟨Y,raw',ev⟩ := act.diagram H trees raw
  have mv : DiagramMove w a L W U D Y := ⟨act,raw,raw',(ev Y).mpr rfl⟩
  have eq : Y = Z := by
    apply chart.extNear H hw num bank ((chart.space _).mpr raw') zx
    intro j i t n v s jw pos tv ts
    obtain ⟨_,ia,tw,nw⟩ := pos.extent bank
    obtain ⟨c,cw,support⟩ := mv.rungSupport H trees bank ia tw nw
    obtain ⟨S,cover⟩ := boundedMarking H bank c
    obtain ⟨j',jw',jj'⟩ := hw.1.2 _ jw
    obtain ⟨d,dw,cd,jd⟩ := jointLength H hw cw jw'
    obtain ⟨U',_,_,_,Y',new',_,fwd,_,px,_,near⟩ := cl d dw
    have keep : KeepsAssignments S U U' := by
      intro r m l sm ml
      obtain ⟨b,mb,bc⟩ := (cover _ _).mp sm
      obtain ⟨b',mb',bl⟩ := (law _ _ _).mp ml
      cases bank.single mb mb'
      exact (fwd.slot num bank mb).mp ((px _ _ (cd _ bc)).mpr bl)
    obtain ⟨v',tv'⟩ := new'.target.cellAt ia tw
    have lhs := (support S cover).preserve H mv new' keep tv tv'
    have rhs := near _ _ _ _ _ _ (jd _ (succMem jj')) pos tv' ts
    exact ⟨lhs.1.trans rhs.1,fun li b => (lhs.2 li b).trans (rhs.2 li b)⟩
  exact ⟨U,eq ▸ mv⟩


end IU4102.Native
