import IU4102MatchWindow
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


/-- Same certified prefix as an actual passing witness at the full service
    length. Only the *component* is asserted on the moved output. -/
def HitWindow (w a L W I z o N k p₄ p₅ D D₀ D₁ S₀ S₁ U₀ U₁ s d n : V) : Prop :=
  ∃ S₂ S₃ U₂ U₃ Y₂ Y₃ q c r,
    Grows w a L W S₀ U₀ S₂ U₂ ∧ Grows w a L W S₁ U₁ S₃ U₃ ∧
    PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₂ S₃ U₂ U₃ Y₂ Y₃ q c ∧
    maps q w w ∧ SameWord s q d ∧ sub d c ∧ Served w D n q c ∧
    maps r w w ∧ Passes w D r ∧ SameWord r q c ∧
    ∀ A j b, sub b d → Served w A j s b → Served w A j q c

set_option maxHeartbeats 900000 in
theorem MarkedRefinement.realize (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (zk : void k) (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (height : FirstThree a k i j)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (left : PostCopy w a L W k i j l p₂ e₂ D₀) (right' : PostCopy w a L W k i j l p₃ e₃ D₁)
    (m₀ : MarkBank w a L W S₀) (m₁ : MarkBank w a L W S₁)
    (ref' : MarkedRefinement w a L W I z o N e k p₄ p₅ D t f D₀ D₁ S₀ S₁ U₀ U₁ s d)
    (nw : n ∈ w) :
    HitWindow w a L W I z o N k p₄ p₅ D D₀ D₁ S₀ S₁ U₀ U₁ s d n := by
  have hw := trees.nats
  have ka := trees.height.1 _ ia _ (succMem ki)
  obtain ⟨b,bw,ei,ej⟩ := bank.incidenceDepth H hw ia j
  obtain ⟨_,_,r,c,Z₀,Z₁,mv₀,mv₁,gr,sr,dc,_,pass,hit,rz,rt,_,_,_,
    pay₀,pay₁,links₀,links₁,prior⟩ := ref' n b nw bw
  obtain ⟨T₀,U₂,Y₂,g₀,move₀,near₀,rec₀⟩ := left.actualWindow H trees zz tr zk ki ij ia height
    num bank m₀ mv₀.per mv₀.source ((chart.space _).mp (typed pair'.graphs.1 rz).2)
    pay₀ links₀ ei ej hit.1
  obtain ⟨T₁,U₃,Y₃,g₁,move₁,near₁,rec₁⟩ := right'.actualWindow H trees zz tr zk ki ij ia height
    num bank m₁ mv₁.per mv₁.source ((chart.space _).mp (typed pair'.graphs.2 rt).2)
    pay₁ links₁ ei ej hit.1
  obtain ⟨q,gq,rq,qy,qt⟩ := pair'.reopen H hw num bank chart mask (trees.height.1 k ka)
    rz rt ((chart.space _).mpr move₀.target) ((chart.space _).mpr move₁.target)
    (fun _ xk => (zk _ xk).elim) hit.1 near₀ near₁
  have cc : sub c c := fun _ h => h
  exact ⟨T₀,T₁,U₂,U₃,Y₂,Y₃,q,c,r,g₀,g₁,
    ⟨qy,qt,move₀,move₁,fun _ xk => (zk _ xk).elim,g₀.1.1,g₁.1.1,hit.1,rec₀,rec₁⟩,
    gq,sr.trans (rq.cut dc),dc,hit.prolong rq cc cc hit.1,gr,pass,rq,
    fun A j b bd old => (prior A j b bd old).prolong rq cc cc hit.1⟩


end IU4102.Native
