import IU4102NativeFillPayload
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


theorem OuterTrials.fillFirstAtFixedLower (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (trial : OuterTrials w a L W i j D p)
    (bw : b ∈ w) (marks : MarkBank w a L W S) (per : TreeAction w a L W U)
    (raw : RawAddressData w a D) (fit : RelativeStripFit k i j b S U D Z) :
    ∃ T R, Grows w a L W S U T R ∧ RelativeStripFit k i j b T R D Z ∧ MarksThrough T R i b := by
  have hw := trees.nats
  have ka := trees.height.1 _ ia _ (succMem ki)
  have ne : k ≠ i := by intro eq; subst i; exact noSelfMem H k (succMem ki)
  have ne' : i ≠ j := by intro eq; subst j; exact noSelfMem H i (succMem ij)
  apply fit.fill H hw bw marks per i
  intro T R t bank act ok tw free
  obtain ⟨h,gh,read⟩ := matchingDown H hw Z i t
  obtain ⟨g,gg,read'⟩ := matchingUp H hw Z j t
  obtain ⟨U',m,_,rev,mt,_,_,_,hit⟩ := trial.change H trees ki ij ia act bank t b b h g tw free bw bw gh gg
  obtain ⟨Y,mv⟩ := rev.run H trees raw
  obtain ⟨down,up⟩ := hit Y mv
  have kr : sub k i := fun x xk => (ki x).mpr (.inl xk)
  obtain ⟨T₀,T',inc,same,att⟩ := rev.prepareActiveAttachment H trees (ordMember trees.height ka)
    (trees.height.1 _ ka) bank act kr mt
    (fun _ _ par => trees.activeParentBelow H zz tr ki ij ia (.inr (.inl rfl)) par)
  have old := ok.changeParents H (ordMember trees.height ka) ki ij same
  have fix : FixesBelow U' k := fun j m n jk mn => old.2.2 _ _ _ jk ((rev.before _ (kr _ jk) _ _).mpr mn)
  have grow : Grows w a L W T R T' U' := ⟨att.grows.1,rev.per,inc.chain att.grows.2.2.1,rev.keep⟩
  refine ⟨T',U',grow,⟨⟨old.1.1.extend att (fun bad => (ne bad).elim),
    old.1.2.1.extend H ki att mv (fun _ y yb _ => down.matching H hw bw gh read y yb)
      (fun bad => (ne bad).elim),
    old.1.2.2.extend H ij att mv (fun bad => (ne' bad.symm).elim) ?_⟩,
    old.2.1.extend att (fun bad => (ne bad.symm).elim),fix⟩,att.target⟩
  intro _ x xb marked
  obtain ⟨m',tm,mx⟩ := marked
  have jk : j ∉ k := fun jh => noSelfMem H i ((ordMember trees.height ia).1
    k (succMem ki) i ((ordMember trees.height ka).1 j jh i (succMem ij)))
  exact (up (act.types mx).1).matching H hw bw gg read' x xb ⟨m',(same _ _ jk).mpr tm,mx⟩

/-- The third level only supplies lower incidences here. No identification
    of the index l with a particular successor of j is needed. -/
theorem OuterTrials.fillSecondAtFixedLower (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (ja : j ∈ a)
    (trial : OuterTrials w a L W j l D p)
    (bw : b ∈ w) (marks : MarkBank w a L W S) (per : TreeAction w a L W U)
    (raw : RawAddressData w a D) (fit : RelativeStripFit k i j b S U D Z) :
    ∃ T R, Grows w a L W S U T R ∧ RelativeStripFit k i j b T R D Z ∧ MarksThrough T R j b := by
  have hw := trees.nats
  have ka := trees.height.1 _ ia _ (succMem ki)
  have ne : k ≠ j := by
    intro e'
    subst j
    exact (noSelfMem H i) ((ordMember trees.height ia).1 k (succMem ki) i (succMem ij))
  have ne' : i ≠ j := by intro eq; subst j; exact noSelfMem H i (succMem ij)
  apply fit.fill H hw bw marks per j
  intro T R t bank act ok tw free
  obtain ⟨h,gh,read⟩ := matchingDown H hw Z j t
  obtain ⟨d,g,dw,gg,pull⟩ := act.pullBits H hw i bw gh
  obtain ⟨u,pre⟩ := pastExists H g d
  have gu := pastMaps gg ((omegaOrd H hw).1 _ dw) pre
  obtain ⟨n,nt⟩ := act.ontoAt ja tw
  obtain ⟨c,cw,bd⟩ := bank.2
  obtain ⟨m,_,mw,mc,sib,_,_,down,_⟩ := trial n c d u u (act.types nt).2.1 cw dw gu gu
  obtain ⟨U',per',mt,keep,before⟩ := act.reassign H trees bank.1 nt mw sib.symm
    (fun tm => mc (bd j m tm)) (fun tn => free ⟨n,tn,nt⟩)
  have rev : Revision w a L W j T R U' := ⟨per',keep,before⟩
  obtain ⟨Y,mv⟩ := rev.run H trees raw
  have req : PulledBits R i b h d u := by
    intro r s v rs sb sv
    obtain ⟨rd,rv⟩ := pull _ _ _ rs sb sv
    exact ⟨rd,(valPast pre).mpr ⟨rd,rv⟩⟩
  have out := req.lower H hw act mv down ij mt before bw ia
  have kr : sub k j := fun x xk => (ij x).mpr (.inl ((ki x).mpr (.inl xk)))
  obtain ⟨T₀,T',inc,same,att⟩ := rev.prepareActiveAttachment H trees (ordMember trees.height ka)
    (trees.height.1 _ ka) bank act kr mt
    (fun _ _ par => trees.activeParentBelow H zz tr ki ij ja (.inr (.inr rfl)) par)
  have old := ok.changeParents H (ordMember trees.height ka) ki ij same
  have fix : FixesBelow U' k := fun j m n jk mn => old.2.2 _ _ _ jk ((rev.before _ (kr _ jk) _ _).mpr mn)
  have grow : Grows w a L W T R T' U' := ⟨att.grows.1,rev.per,inc.chain att.grows.2.2.1,rev.keep⟩
  exact ⟨T',U',grow,⟨⟨old.1.1.extend att (fun bad => (ne bad).elim),
    old.1.2.1.extend H ki att mv (fun bad => (ne' bad).elim) (fun bad => (ne bad).elim),
    old.1.2.2.extend H ij att mv (fun _ y yb _ => out.matching H hw bw gh read y yb)
      (fun bad => (ne' bad).elim)⟩,old.2.1.extend att (fun bad => (ne bad.symm).elim),fix⟩,att.target⟩


#print axioms OuterTrials.fillFirstAtFixedLower
#print axioms OuterTrials.fillSecondAtFixedLower
end IU4102.Native
