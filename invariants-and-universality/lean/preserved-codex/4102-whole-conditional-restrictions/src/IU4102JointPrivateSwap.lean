import IU4102JointNextRank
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

theorem JointBanks.privateSwap (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (ki : succ k i) (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (joint : JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U)
    (closed : ParentsClosed w a L W S)
    (nt : rel U k n t) (mw : m ∈ w) (sib : Siblings w a L W k m n)
    (pm : ¬ Incident c₀ m) (pn : ¬ Incident c₀ n)
    (fm : ¬ row S k m) (fn : ¬ row S k n) :
    ∃ R, Revision w a L W k S U R ∧ rel R k m t ∧
      JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ R ∧ ∀ x y, rel R i x y → rel U i x y := by
  obtain ⟨ka,nw,_⟩ := joint.right.types nt
  obtain ⟨F,act⟩ := exchangeAction H trees ka mw nw sib
  obtain ⟨R,per,read⟩ := act.act.thenAction H joint.right
  have mn : rel F k m n := by
    obtain ⟨b,mb⟩ := act.act.defined ka mw
    have eq : b = n := by
      rcases act.swap m b mb with ⟨_,eq⟩|⟨mn,bm⟩|⟨bad,_⟩
      · exact eq
      · exact bm.trans mn
      exact (bad rfl).elim
    exact eq ▸ mb
  have keep : KeepsAssignments S U R := by
    intro j r d jr rd
    obtain ⟨b,rb⟩ := act.act.defined (joint.right.types rd).1 (joint.right.types rd).2.1
    cases act.fixedMarked H trees closed fm fn jr rb
    exact (read j r d).mpr ⟨r,rb,rd⟩
  have stable : BankBelow U R k := by
    intro j jk r d
    constructor
    · intro rd
      obtain ⟨b,rb⟩ := act.act.defined (joint.right.types rd).1 (joint.right.types rd).2.1
      cases act.before j r b jk rb
      exact (read j r d).mpr ⟨r,rb,rd⟩
    intro rd
    obtain ⟨b,rb,bd⟩ := (read j r d).mp rd
    cases act.before j r b jk rb
    exact bd
  have later : ∀ x y, rel R i x y → rel U i x y := by
    intro x y xy
    obtain ⟨b,xb,by'⟩ := (read _ _ _).mp xy
    cases act.nextRank H trees zz tr ki xb
    exact by'
  have earlier : ∀ x y, rel R k x y →
      ∃ b, rel U k b y ∧ ∀ l, val c₀ l x ↔ val c₀ l b := by
    intro x y xy
    obtain ⟨b,xb,by'⟩ := (read _ _ _).mp xy
    refine ⟨b,by',fun l => ?_⟩
    rcases act.swap _ _ xb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,_,rfl⟩
    · exact iff_of_false (fun h => pm ⟨_,h⟩) (fun h => pn ⟨_,h⟩)
    · exact iff_of_false (fun h => pn ⟨_,h⟩) (fun h => pm ⟨_,h⟩)
    exact Iff.rfl
  refine ⟨R,⟨per,keep,stable⟩,(read k m t).mpr ⟨n,mn,nt⟩,?_,later⟩
  refine ⟨joint.left,per,fun l lk x y => (joint.prefixBank l lk x y).trans (stable l lk x y),
    ?_,joint.common₀,?_,joint.group₀,fun _ _ _ _ e f => joint.group₁ _ _ _ _ (later _ _ e) (later _ _ f),
    fun _ _ _ _ e f => joint.members _ _ _ _ e (later _ _ f),joint.members₀,
    fun _ _ _ _ e f => joint.members₁ _ _ _ _ (later _ _ e) (later _ _ f),
    joint.extra₀,per.injectiveGroups mid.extra.labels (mid.extra.unique (fun h => h.1 trivial)) j⟩
  · intro x y b d xy bd
    obtain ⟨l,ld,eq⟩ := earlier _ _ bd
    rw [← joint.common _ _ _ _ xy ld]
    simp only [SharedIndex,eq]
  intro x y b d xy bd
  obtain ⟨l,ly,eq⟩ := earlier _ _ xy
  obtain ⟨r,rd,er⟩ := earlier _ _ bd
  rw [← joint.common₁ _ _ _ _ ly rd]
  simp only [SharedIndex,eq,er]

end IU4102.Native
