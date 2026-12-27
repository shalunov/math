import IU4102MatchSubset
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

/-- A finite requirement on compatible joint-bank windows. There is no
    limit word, infinite passing witness or orbit surjectivity in this definition. -/
def JointService (w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ p₄ p₅ D D₀ D₁ : V) : Prop :=
  ∀ S₀ S₁ U₀ U₁ Y₀ Y₁ s d,
    PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ Y₀ Y₁ s d →
    JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U₁ → MarkBank w a L W S₀ → MarkBank w a L W S₁ →
    ∀ n, n ∈ w →
    ∃ T₀ T₁ U₂ U₃ Y₂ Y₃ q c,
      Grows w a L W S₀ U₀ T₀ U₂ ∧ Grows w a L W S₁ U₁ T₁ U₃ ∧
      JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₂ U₃ ∧
      PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ T₀ T₁ U₂ U₃ Y₂ Y₃ q c ∧
      maps q w w ∧ SameWord s q d ∧ Served w D n q c

theorem JointSpaceCode.extract (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (prod : StreamProduct w u v)
    (subspec : JointSpaceCode w N u v k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ a L W P P') (rp : r ∈ P') (rt : val v r t) (tb : val u t b) (tc : val v t c)
    (act₀ : TreeAction w a L W U₀) (act₁ : TreeAction w a L W U₁)
    (p : ActionPair w N u v U₀ b) (q : ActionPair w N u v U₁ c) :
    JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U₁ := by
  obtain ⟨_,_,_,_,_,rt',tb',tc',p',q',joint⟩ := ((subspec _).mp rp).2
  cases unique prod.snd rt rt'
  cases unique prod.fst tb tb'
  cases unique prod.snd tc tc'
  cases p.sameGraph H num bank prod act₀ joint.left p'
  cases q.sameGraph H num bank prod act₁ joint.right q'
  exact joint

set_option maxHeartbeats 900000 in
theorem JointSpaceCode.dense (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (pair' : RawChart w X p₄ p₅) (raw₀ : RawAddressData w a D₀) (raw₁ : RawAddressData w a D₁)
    (spec : CodedWindow w a L W N u v k p₄ p₅ D₀ D₁ P)
    (subspec : JointSpaceCode w N u v k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ a L W P P')
    (pull : ∀ n r, n ∈ w → maps r w w → (row A n r ↔ ∃ s, val u r s ∧ row D n s))
    (finite : JointService w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ p₄ p₅ D D₀ D₁) : DenseAt w P' A := by
  intro r d n rp dw nw
  obtain ⟨⟨_,s,t,b,c,Y,Z,rs,rt,tb,tc,sy,sz,⟨U₀,per₀,left,acts₀⟩,⟨U₁,per₁,right',acts₁⟩⟩,_⟩ :=
    (spec _).mp (((subspec _).mp rp).1)
  have joint := subspec.extract H num bank prod rp rt tb tc per₀ per₁ left right'
  have mv₀ : DiagramMove w a L W U₀ D₀ Y :=
    ⟨per₀,raw₀,(chart.space _).mp (typed pair'.1 sy).2,acts₀⟩
  have mv₁ : DiagramMove w a L W U₁ D₁ Z :=
    ⟨per₁,raw₁,(chart.space _).mp (typed pair'.2 sz).2,acts₁⟩
  obtain ⟨S₀,m₀,lock₀,rec₀⟩ := mv₀.lockAll H trees num bank dw
  obtain ⟨S₁,m₁,lock₁,rec₁⟩ := mv₁.lockAll H trees num bank dw
  have win : PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ Y Z s d :=
    ⟨sy,sz,mv₀,mv₁,joint.prefixBank,m₀.1,m₁.1,dw,rec₀,rec₁⟩
  obtain ⟨_,_,_,_,_,_,q,h,gr₀,gr₁,act,out,gq,sq,hit⟩ :=
    finite _ _ _ _ _ _ _ _ win joint m₀ m₁ n nw
  obtain ⟨r',t',b',c',rp',rq,rt',tb',tc',left',right''⟩ := spec.pack num bank H prod out gq
  have bb := left.stable H trees.nats prod left' dw gr₀ lock₀
  have cc := right'.stable H trees.nats prod right'' dw gr₁ lock₁
  have tt := (prod.prefixEq _ _ _ _ _ _ _ tb tc tb' tc' dw).mpr ⟨bb,cc⟩
  exact ⟨r',h,(subspec _).mpr ⟨rp',t',b',c',_,_,rt',tb',tc',left',right'',act⟩,
    (prod.prefixEq _ _ _ _ _ _ _ rs rt rq rt' dw).mpr ⟨sq,tt⟩,hit.project prod pull rq nw⟩


end IU4102.Native
