import IU4102CopiedTrials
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



def OuterPayload (w a L W k i D : V) : Prop :=
  PartTrials w a L W k i D (fun _ => True)

theorem PreparedSide.outerPayload (H : ZF V) (trees : AddressTrees w a L W)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (side : PairSide w a L W k i j c p q e priv₀ local₀)
    (prep : PreparedSide w a L W k i j l c p q e D U Y)
    (common : PartTrials w a L W k i D (Incident c))
    (private' : priv₀ → PartTrials w a L W k i Y (fun m => ¬ Incident c m)) :
    OuterPayload w a L W k i Y := by
  by_cases act : priv₀
  · intro s b d h g sw bw dw gh gg
    obtain ⟨m,v,mw,mb,sm,_,mv,read,up⟩ := private' act s b d h g sw bw dw gh gg
    exact ⟨m,v,mw,mb,sm,trivial,mv,read,up⟩
  obtain ⟨r,_,_,rp,_,_,cu,cy⟩ := prep.copies
  have nk : k ≠ i := by intro eq; subst i; exact noSelfMem H k (succMem ki)
  have nj : k ≠ j := by
    intro eq
    subst j
    exact noSelfMem H i ((ordMember trees.height ia).1 k (succMem ki) i (succMem ij))
  have keep (m v : V) (_ : m ∈ w) (_ : Incident c m) (mv : rel D k m v) : rel Y k m v := by
    obtain ⟨f,kf,mv'⟩ := mv
    exact ⟨f,(cy.2.1 k nj f).mp ((cu.2.1 k nk f).mp kf),mv'⟩
  have agree (n m : V) (nw : n ∈ w) (mw : m ∈ w) (_ : Incident c m) :
      LinkBit D i n m ↔ LinkBit Y i n m :=
    (cu.injectiveRow side.classes act rp nw mw).trans (prep.lower n m)
  intro s b d h g sw bw dw gh gg
  obtain ⟨m,v,mw,mb,sm,_,mv,read,up⟩ :=
    common.transfer keep agree H trees.nats s b d h g sw bw dw gh gg
  exact ⟨m,v,mw,mb,sm,trivial,mv,read,up⟩

structure PostCopy (w a L W k i j l p e Y : V) : Prop where
  first : OuterPayload w a L W k i Y
  next : OuterTrials w a L W i j Y p
  last : j ∈ a → OuterTrials w a L W j l Y e

theorem PairSide.postCopyTests (H : ZF V) (ad : AD w) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (ka : k ∈ a) (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (side : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀) :
    ∃ T, RealTests w T ∧ ∀ x D Z U Y l, val p x D → Passes w T x → RawAfter a D Z k →
      PreparedSide w a L W k i j l c₃ p₂ q₂ e₂ Z U Y →
      (priv₀ → PartTrials w a L W k i Y (fun m => ¬ Incident c₃ m)) →
      PostCopy w a L W k i j l p₂ e₂ Y := by
  have hw := trees.nats
  obtain ⟨A,ga,get⟩ := side.localTests H ad trees num bank chart ki ij ia
  obtain ⟨B,gb,read⟩ := partTests H hw ad num bank chart ka ki ia (Incident c₃)
    (both (siblingsF 3 4 5 6 7 2 0) (incidentF 8 0))
    (push a (push L (push W (push k fun _ => c₃))))
    (by intros; simp only [andS,siblingsS,incidentS,push]) side.common.common
  obtain ⟨T,gt,both'⟩ := intersectTests H hw ga gb
  refine ⟨T,gt,?_⟩
  intro x D Z U Y l xd pass post prep priv
  obtain ⟨pa,pb⟩ := (both' x).mp pass
  exact ⟨prep.outerPayload H trees ki ij ia side
    ((read x D xd pb).after H hw trees.height ka ki ia post) priv,
    prep.firstTrials H hw ij side (get x D Z xd pa post),prep.extraTrials H hw⟩

end IU4102.Native
