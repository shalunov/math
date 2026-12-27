import IU4102MatchService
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


def OuterExtension (w a L W I z o N k p₄ p₅ D D₀ D₁ : V) : Prop :=
  ∀ S₀ S₁ U₀ U₁ Y₀ Y₁ s d,
    PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ Y₀ Y₁ s d →
    MarkBank w a L W S₀ → MarkBank w a L W S₁ →
    ∀ n j₀ j₁ x₀ x₁ y₀ y₁ b, n ∈ w → j₀ ∈ a → j₁ ∈ a → x₀ ∈ w → x₁ ∈ w →
      y₀ ∈ w → y₁ ∈ w → b ∈ w →
    ∃ T₀ T₁ U₂ U₃ Y₂ Y₃ q c,
      Grows w a L W S₀ U₀ T₀ U₂ ∧ Grows w a L W S₁ U₁ T₁ U₃ ∧
      BothWays T₀ U₂ j₀ x₀ y₀ ∧ BothWays T₁ U₃ j₁ x₁ y₁ ∧
      PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ T₀ T₁ U₂ U₃ Y₂ Y₃ q c ∧
      maps q w w ∧ SameWord s q d ∧ sub d c ∧ sub b c ∧ Served w D n q c ∧
      ∀ A j l, sub l d → Served w A j s l → Served w A j q c

theorem FiniteSelection.cofinal (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (zk : void k) (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (height : FirstThree a k i j)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (left : PostCopy w a L W k i j l p₂ e₂ D₀) (right' : PostCopy w a L W k i j l p₃ e₃ D₁)
    (tests : PatchTests w u v D A)
    (selection : FiniteSelection w a L W I z o N e k u v p₄ p₅ A t f D₀ D₁ r) :
    OuterExtension w a L W I z o N k p₄ p₅ D D₀ D₁ := by
  intro S₀ S₁ U₀ U₁ Y₀ Y₁ s d win m₀ m₁ n j₀ j₁ x₀ x₁ y₀ y₁ b nw ja jb xw xv yw yv bw
  obtain ⟨h,hw,dh,bh⟩ := jointLength H trees.nats win.length bw
  obtain ⟨B₀,B₁,o₀,o₁,i₀,i₁,win'⟩ := win.grow H trees num bank m₀ m₁ hw
  obtain ⟨T₀,T₁,U₂,U₃,Y₂,Y₃,q,c,gr₀,gr₁,ways₀,ways₁,out,gq,sq,hc,hit,prior⟩ :=
    selection.service H trees zz tr zk ki ij ia height num bank chart mask pair' left right' tests
      win' o₀ o₁ nw ja jb xw xv yw yv
  have a₀ : Grows w a L W S₀ U₀ B₀ U₀ := ⟨o₀,win.move₀.per,i₀,fun _ _ _ _ a' => a'⟩
  have a₁ : Grows w a L W S₁ U₁ B₁ U₁ := ⟨o₁,win.move₁.per,i₁,fun _ _ _ _ a' => a'⟩
  exact ⟨T₀,T₁,U₂,U₃,Y₂,Y₃,q,c,a₀.chain gr₀,a₁.chain gr₁,ways₀,ways₁,out,gq,
    sq.cut dh,fun _ xd => hc _ (dh _ xd),fun _ xb => hc _ (bh _ xb),hit,
    fun _ _ _ ld => prior _ _ _ (fun _ xl => dh _ (ld _ xl))⟩

set_option maxHeartbeats 1200000 in
theorem PassingSupply.realized (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (zk : void k) (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (height : FirstThree a k i j)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (ad : AD w)
    (supply : PassingSupply w a L W X O R B E I z o N θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D p priv₀ priv₁)
    (tests : RealTests w D) (miss : MissesThroughout w t f p₄ p₅ D) :
    ∃ l D₀ D₁ D₂, TripleWindows w a L W X B E I z o N k i j l c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ ∧
      OuterExtension w a L W I z o N k p₄ p₅ D D₀ D₁ := by
  have prod := pair'.splice.product
  obtain ⟨A,ga,patch⟩ := prod.patchTests H trees.nats ad num tests
  have miss' : MissesThroughout w t f p₄ p₅ A :=
    fun x gx pass => miss x gx (patch.passes H trees.nats prod gx pass)
  obtain ⟨r,l,D₀,D₁,D₂,_,_,tri,_,_,start,choices,_⟩ :=
    supply.finitePayloads H trees num bank chart mask pair' ki ia zk ad ij ga miss'
  have ka := trees.height.1 _ ia _ (succMem ki)
  have selection := choices.select H trees num bank chart mask pair' ka zk start
  exact ⟨l,D₀,D₁,D₂,tri,selection.cofinal H trees zz tr zk ki ij ia height num bank chart
    mask pair' tri.first tri.second patch⟩


end IU4102.Native
