import IU4102MatchReposition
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

set_option maxHeartbeats 1300000 in
theorem BandTests.service (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p) (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (test : MiddleExtension w a L W i j c₀ p₀ p₁ p₃ q₃ q₁ D₂)
    (seed : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₂)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (tests : BandTests w i j c₀ V₁ D) :
    JointService w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ D D₀ D₂ := by
  have hw := trees.nats
  intro S₀ S₁ U₀ U Y₀ Y₂ s d win joint m₀ m₁ n nw
  obtain ⟨b,bw,look⟩ := tests.2 n nw
  obtain ⟨S,marks,inc,up⟩ := m₁.segment H trees joint.right j bw
  obtain ⟨d',dw,free⟩ := marks.freeAfter H trees joint.right ia
  obtain ⟨l,lw,bound⟩ := bandBound H hw num bank i j bw dw
  obtain ⟨A,na⟩ := total tests.1 nw
  have dense := (typed tests.1 na).2.2.2
  have gs := (typed full.graphs.1 win.code₀).1
  obtain ⟨r,gr,sr,hit⟩ := dense s l gs lw
  obtain ⟨Y,ry⟩ := total full.graphs.1 gr
  obtain ⟨Z,rz⟩ := total full.graphs.2 gr
  have raw := (chart.space _).mp (typed full.graphs.2 rz).2
  have near := (full.keep _ _ _ _ _ _ _ win.code₀ win.code₁ ry rz lw sr).2
  have fit : BandFit k i j c₀ b S U D₂ Z :=
    BandFit.initial H hw num bank ki ij bw win.move₁ raw bound free near
  obtain ⟨h,hw',suffices'⟩ := look r Z rz ⟨A,na,hit⟩
  obtain ⟨T,R,Y',q,step,banks,qy,qz,word,mv,read⟩ :=
    fit.reposition H trees chart ki ij ia wing mid test seed full joint win marks inc bw up raw hw'
  have pass := suffices' _ _ qz read
  obtain ⟨A',na',qa⟩ := pass
  obtain ⟨b',bw',stay⟩ := (typed tests.1 na').2.2.1 q qa
  obtain ⟨c,cw,_,bc⟩ := jointLength H hw win.length bw'
  obtain ⟨T₀,t₀,more₀,rec₀⟩ := m₀.recordWindow H trees num bank win.move₀ cw
  obtain ⟨T₁,t₁,more₁,rec₁⟩ := step.1.recordWindow H trees num bank mv cw
  refine ⟨T₀,T₁,U₀,R,Y₀,Y',q,c,⟨t₀,joint.left,more₀,fun _ _ _ _ h => h⟩,
    ⟨t₁,banks.right,step.2.2.1.chain more₁,step.2.2.2⟩,banks,
    ⟨qy,qz,win.move₀,mv,banks.prefixBank,t₀.1,t₁.1,cw,rec₀,rec₁⟩,
    (typed full.graphs.1 qy).1,word,cw,?_⟩
  exact fun v gv qv => ⟨A',na',stay _ gv (qv.cut bc)⟩

end IU4102.Native
