import IU4102PrivatePathTests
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



theorem PartTrials.transfer {Part : V → Prop}
    (tr : PartTrials w a L W k i D Part)
    (cell : ∀ m v, m ∈ w → Part m → rel D k m v → rel Y k m v)
    (bits : ∀ n m, n ∈ w → m ∈ w → Part m → (LinkBit D i n m ↔ LinkBit Y i n m))
    (H : ZF V) (hw : omega w) : PartTrials w a L W k i Y Part := by
  intro s b d h g sw bw dw gh gg
  obtain ⟨m,v,mw,mb,sib,mp,mv,req,up⟩ := tr s b d h g sw bw dw gh gg
  exact ⟨m,v,mw,mb,sib,mp,cell m v mw mp mv,req,fun n t nd nt =>
    (bits n m ((omegaOrd H hw).1 d dw n nd) mw mp).symm.trans (up n t nd nt)⟩

theorem PartTrials.after {Part : V → Prop}
    (H : ZF V) (hw : omega w) (ha : ord a) (ka : k ∈ a) (ki : succ k i) (ia : i ∈ a)
    (tr : PartTrials w a L W k i D Part) (post : RawAfter a D Y k) :
    PartTrials w a L W k i Y Part := by
  have ik : i ∉ k := fun ik => noSelfMem H i ((ordMember ha ia).1 k (succMem ki) i ik)
  refine tr.transfer (fun _ _ _ _ => (post.cell ka (noSelfMem H k)).mp) ?_ H hw
  intro n m _ _ _
  exact ⟨fun ⟨v,nv,mv⟩ => ⟨v,(post.cell ia ik).mp nv,mv⟩,
    fun ⟨v,nv,mv⟩ => ⟨v,(post.cell ia ik).mpr nv,mv⟩⟩

theorem MiddleRealization.reserveTrials (H : ZF V) (hw : omega w)
    (mid : MiddleRealization w a k c₂ D₀ D₁ Z i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D₂)
    (tr : PartTrials w a L W k i Z (Incident c₂)) :
    PartTrials w a L W k i D₂ (Incident c₂) :=
  tr.transfer (fun m v mw mp => (mid.reserve m mw mp v).mp)
    (fun n m nw _ mp => (mid.reserveBits n m nw mp).symm) H hw

theorem PreparedSide.privateTrials (H : ZF V) (hw : omega w)
    (ha : ord a) (ia : i ∈ a) (ki : succ k i) (ij : succ i j)
    (prep : PreparedSide w a L W k i j l c p q e D U Y)
    (tr : PartTrials w a L W k i D (fun m => ¬ Incident c m)) :
    PartTrials w a L W k i Y (fun m => ¬ Incident c m) := by
  obtain ⟨_,_,_,_,_,_,cu,cy⟩ := prep.copies
  have ne : k ≠ i := by intro eq; subst i; exact noSelfMem H k (succMem ki)
  have nj : k ≠ j := by
    intro eq
    subst j
    exact noSelfMem H i ((ordMember ha ia).1 k (succMem ki) i (succMem ij))
  refine tr.transfer ?_ (fun n m nw mw mp => (cu.privateBit nw mw mp).trans (prep.lower n m)) H hw
  rintro m v _ _ ⟨f,kf,mv⟩
  exact ⟨f,(cy.2.1 k nj f).mp ((cu.2.1 k ne f).mp kf),mv⟩

theorem SharedLabels.privateTests (H : ZF V) (hw : omega w) (ad : AD w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (ka : k ∈ a) (ki : succ k i) (ia : i ∈ a)
    (sh : SharedLabels w a L W k c priv₀) (tests : RealTests w S) :
    ∃ T, RealTests w T ∧ ∀ x D, val p x D → Passes w T x → priv₀ →
      PartTrials w a L W k i D (fun m => ¬ Incident c m) := by
  by_cases h' : priv₀
  · obtain ⟨T,gt,run⟩ := partTests H hw ad num bank chart ka ki ia (fun m => ¬ Incident c m)
      (both (siblingsF 3 4 5 6 7 2 0) (.imp (incidentF 8 0) .bot))
      (push a (push L (push W (push k fun _ => c))))
      (by intros; simp only [andS,siblingsS,incidentS,sat,Not,push]) (sh.other h')
    exact ⟨T,gt,fun _ _ xd px _ => run _ _ xd px⟩
  exact ⟨S,tests,fun _ _ _ _ h'' => (h' h'').elim⟩

end IU4102.Native
