import IU4102JointPrivateGrow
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

theorem PrivateRead.step (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (joint : JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U) (away : ApartRows c₀ c₂) (trial : PartTrials w a L W k i D₂ (Incident c₂)) (ki : succ k i) (ia : i ∈ a) (bw : b ∈ w) (marks : MarkBank w a L W S)
    (mv : DiagramMove w a L W U D₂ Y) (fit : PrivateRead k i c₀ b S U Y Z)
    (raw : RawAddressData w a Z) (tw : t ∈ w) (free : ¬ MarkedTarget S U k t) :
    ∃ T R Y₃, Grows w a L W S U T R ∧ JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ R ∧
      DiagramMove w a L W R D₂ Y₃ ∧ PrivateRead k i c₀ b T R Y₃ Z ∧
      MarkedTarget T R k t ∧ (∀ n, row T i n → row S i n) ∧ BankBelow U R k := by
  have hw := trees.nats
  have ka := trees.height.1 _ ia _ (succMem ki)
  have add : ∀ m R, Revision w a L W k S U R → rel R k m t →
      JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ R →
      (∀ Y₃, DiagramMove w a L W R D₂ Y₃ → t ∈ b → ¬ Incident c₀ t →
        (∀ x y, rel Y₃ k t x → rel Z k t y → SlotRead k b x y) ∧
        ∀ n r, row S i n → rel R i n r → (LinkBit Y₃ i r t ↔ LinkBit Z i r t)) →
      ∃ T R Y₃, Grows w a L W S U T R ∧ JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ R ∧
        DiagramMove w a L W R D₂ Y₃ ∧ PrivateRead k i c₀ b T R Y₃ Z ∧
        MarkedTarget T R k t ∧ (∀ n, row T i n → row S i n) ∧ BankBelow U R k := by
    intro m R rev mt banks hit
    obtain ⟨Y₃,next⟩ := rev.run H trees mv.source
    obtain ⟨T,gr,target,old⟩ := rev.attachAt H trees marks ka (fun _ _ h =>
      (trees.parentType h).1) mt
    refine ⟨T,R,Y₃,gr,banks,next,fit.grow H trees ki ia mv next rev old mt (hit _ next),
      target,?_,rev.before⟩
    intro n tn
    rcases old i n tn with h|bad|⟨eq,_⟩
    · exact h
    · exact (asymm H (succMem ki) bad).elim
    subst i
    exact (noSelfMem H k (succMem ki)).elim
  by_cases pt : Incident c₀ t
  · obtain ⟨m,mt⟩ := mv.per.ontoAt ka tw
    exact add m U (mv.per.still _ _) mt joint (fun _ _ _ no => (no pt).elim)
  obtain ⟨x,tx⟩ := raw.cellAt ka tw
  obtain ⟨h,gh,read⟩ := raw.matchSlot H hw tx
  obtain ⟨g,gg,link⟩ := matchingUp H hw Z i t
  obtain ⟨c,cw,large⟩ := marks.freeAfter H trees mv.per ia
  obtain ⟨d,dw,bd,cd⟩ := jointLength H hw bw cw
  obtain ⟨R,m,rev,mt,_,_,banks,eq,good⟩ :=
    trial.privateMove H trees zz tr ka ki mid joint marks away tw pt free bw dw gh gg
  apply add m R rev mt banks
  intro Y₃ next _ _
  obtain ⟨⟨y,ty,hit⟩,up⟩ := good _ next
  constructor
  · intro r s tr' ts
    cases next.target.cellUnique ty tr'
    cases raw.cellUnique tx ts
    exact read b y bw (hit.trim bd (fun _ _ _ => Iff.rfl))
  intro n r sn nr
  have edge := eq _ _ nr
  have mark : MarkedTarget S U i r := ⟨n,sn,edge⟩
  have rc := Classical.byContradiction (fun no => large r no mark)
  obtain ⟨v,rv⟩ := total gg (rev.per.types nr).2.2
  exact (up _ _ (cd _ rc) rv mark).trans (link _ _ rv).symm

end IU4102.Native
