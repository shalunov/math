import IU4102MatchStrip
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


/-- Realize *all* required digits simultaneously on new inverse slots.
    In particular new payloads respect every already locked upper incidence. -/
theorem OuterPayload.fillBottom (H : ZF V) (trees : AddressTrees w a L W)
    (zk : void k) (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (trial : OuterPayload w a L W k i D)
    (bw : b ∈ w) (marks : MarkBank w a L W S) (per : TreeAction w a L W U)
    (raw : RawAddressData w a D) (raw' : RawAddressData w a Z)
    (fit : StripFit k i j b S U D Z) :
    ∃ T R, Grows w a L W S U T R ∧ StripFit k i j b T R D Z ∧ MarksThrough T R k b := by
  have hw := trees.nats
  obtain ⟨ne,neq,_⟩ := zeroStripNe zk ki ij
  have ka := trees.height.1 i ia k (succMem ki)
  apply fit.fill H hw bw marks per k
  intro T R t bank act ok tw free
  obtain ⟨p,tp⟩ := raw'.cellAt ka tw
  obtain ⟨h,gh,read⟩ := matchingBase H hw k p
  obtain ⟨g,gg,read'⟩ := matchingUp H hw Z i t
  obtain ⟨U',m,rev,mt,_,hit⟩ := trial.change H trees ka ki act bank t b b h g tw free bw bw gh gg
  obtain ⟨Y,mv⟩ := rev.run H trees raw
  obtain ⟨⟨y,ty,req⟩,up⟩ := hit Y mv
  obtain ⟨T',att⟩ := rev.attachSlot H trees bank act mt
    (fun _ _ par => (zk _ (trees.parentType par).1).elim)
  refine ⟨T',U',att.grows,⟨ok.1.extend att ?_,ok.2.1.extend H ki att mv
    (fun bad => (ne bad.symm).elim) (fun _ => up.matching H hw bw gg read'),
    ok.2.2.extend H ij att mv (fun bad => (neq bad.symm).elim)
      (fun bad => (ne bad.symm).elim)⟩,att.target⟩
  intro _ v q n mv' tq nb
  have vy := mv.target.cellUnique (mv.bottomFixed zk mt mv') ty
  have qp := raw'.cellUnique tq tp
  subst v q
  obtain ⟨s,ns⟩ := total gh ((omegaOrd H hw).1 _ bw n nb)
  exact (req.2 n s nb ns).trans (read n s ns).symm

theorem AddressTrees.lowUnparented (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z) (tr : ∀ r n x, rel L r n x → TripleRank w a z x)
    (zk : void k) (ki : succ k i) (ij : succ i j) (lo : r = i ∨ r = j) :
    ¬ PhysicalParent w a L W r m x n := by
  intro par
  obtain ⟨xr,_,_,_,l,_,_,_,_,_,lx⟩ := trees.parentType par
  have tri := tr _ _ _ lx
  have xi : x ∈ i := by
    rcases lo with rfl|rfl
    · exact xr
    rcases (ij _).mp xr with xi|rfl
    · exact xi
    obtain ⟨c,ck⟩ := triplePredecessor H trees.nats zz tri ki
    exact (zk c (succMem ck)).elim
  rcases (ki _).mp xi with xk|rfl
  · exact zk x xk
  exact tripleRankPositive H trees.nats zz tri zk


end IU4102.Native
