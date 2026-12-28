import IU4102JointCylinderBoundary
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

def WindowRead (k i j c b h Y Z : V) : Prop :=
  (∀ t, t ∈ b → ¬ Incident c t → ∀ x y, rel Y k t x → rel Z k t y → SlotRead k h x y) ∧
  (∀ t r, t ∈ b → r ∈ b → ¬ Incident c r → (LinkBit Y i t r ↔ LinkBit Z i t r)) ∧
  (∀ t r, t ∈ b → r ∈ h → (LinkBit Y j r t ↔ LinkBit Z j r t))

theorem PrivateRectangle.truncated (H : ZF V) (trees : AddressTrees w a L W)
    (ki : succ k i) (ia : i ∈ a) (bw : b ∈ w) (hb : sub h b)
    (edit : TruncateAt w a k i j h Y Z T)
    (rect : PrivateRectangle k i j c₀ b b Y₂ T) :
    WindowRead k i j c₀ b h Y₂ Z := by
  have ka := trees.height.1 _ ia _ (succMem ki)
  have subw := (omegaOrd H trees.nats).1 b bw
  obtain ⟨rt,_,low,links,_,top⟩ := edit
  refine ⟨?_,?_,?_⟩
  · intro t tb priv x y tx ty
    obtain ⟨u,tu⟩ := rt.cellAt ka (subw _ tb)
    have yes := rect.1 _ tb priv _ _ tx tu
    exact ⟨fun n nh => (yes.1 n (hb _ nh)).trans (low _ _ _ _ (subw _ tb) nh ty tu).1.symm,
      fun lk n v nh => (yes.2 lk n v (hb _ nh)).trans
        ((low _ _ _ _ (subw _ tb) nh ty tu).2 lk v).symm⟩
  · exact fun t r tb rb p => ((rect.2 t r tb rb).1 p).trans
      (links _ _ (subw _ tb) (subw _ rb)).symm
  exact fun t r tb rh => (rect.2 _ _ tb (hb _ rh)).2.trans (top _ _ rh (subw _ tb)).symm

theorem PrivateRead.reposition (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (chart : PhysicalChart w a I z o N X p)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (test : MiddleExtension w a L W i j c₀ p₀ p₁ p₃ q₃ q₁ D₂)
    (seed : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₂)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) (away : ApartRows c₀ c₂) (trial : PartTrials w a L W k i D₂ (Incident c₂))
    (joint : JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U)
    (win : PairWindow w a L W I z o N k V₀ V₁ D₀ D₂ S₀ S U₀ U Y₀ Y s d)
    (marks : MarkBank w a L W S) (bw : b ∈ w) (hb : sub h b)
    (edit : TruncateAt w a k i j h Y Z T)
    (fit : PrivateRead k i c₀ b S U Y T) (upper : OldUpper i j b S U Y T) :
    ∃ A R Y₃ q, Grows w a L W S U A R ∧ JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ R ∧
      val V₀ q Y₀ ∧ val V₁ q Y₃ ∧ SameWord s q d ∧ DiagramMove w a L W R D₂ Y₃ ∧
      WindowRead k i j c₀ b h Y₃ Z := by
  have ka := trees.height.1 _ ia _ (succMem ki)
  obtain ⟨A,R,Y₃,step,banks,new',rect,_⟩ :=
    fit.rectangle H trees zz tr ki ij ia mid test joint away trial marks win.move₁
      edit.1 bw bw upper
  have same := banks.transport H trees ka ki ij wing mid win.move₀ new' seed
  have near := win.win₁.near H win.move₁ new' step.2.2.2
  have refl : Near w I z o N d Y₀ Y₀ := by
    intro _ _ _ _ _ _ _ _ l r
    cases win.move₀.target.cellUnique l r
    exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩
  obtain ⟨q,_,word,qy,qz⟩ := full.reopen _ _ _ _ _ _ win.code₀ win.code₁
    (typed full.graphs.1 win.code₀).2 ((chart.space _).mpr new'.target) same win.length refl near
  exact ⟨A,R,Y₃,q,step,banks,qy,qz,word,new',rect.truncated H trees ki ia bw hb edit⟩

end IU4102.Native
