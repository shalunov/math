import IU4102ComposeActions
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



/-- Extract the bank-only consequence of the original prefix extension.
The entry clause is vacuous on the empty relation. Only the parent
law and the actual slot bank are used in this consequence. -/
theorem extendSlotBank (H : ZF V) (trees : AddressTrees w a L W)
    (ou : ord u) (ua : sub u a) (bank : SlotBank w u U)
    (law : BankParentLaw w a L W U) :
    ∃ V', TreeAction w a L W V' ∧ BankBelow U V' u ∧
      ∀ j m n d, j ∉ u → rel V' j m n → FreeSlot a L W j m d → FreeSlot a L W j n d := by
  obtain ⟨z',_,empty⟩ := trees.nats.1.1
  have prefix' : CoherentPrefix w a L W u U z' z' := by
    refine ⟨bank,law,?_⟩
    rintro _ _ _ _ _ _ _ _ ⟨p',pz,_⟩
    exact (empty p' pz).elim
  exact prefix'.extend H trees ou ua

theorem exchangeAction (H : ZF V) (trees : AddressTrees w a L W)
    (ia : i ∈ a) (mw : m ∈ w) (nw : n ∈ w) (sib : Siblings w a L W i m n) :
    ∃ U, ExchangeAction w a L W i m n U := by
  obtain ⟨u,iu⟩ := adjunction H i i
  have ua : sub u a := fun j ju => ((iu j).mp ju).elim (trees.height.1 i ia j) (fun eq => eq.symm ▸ ia)
  obtain ⟨U,base,id'⟩ := identityAction H w u L W
  obtain ⟨g,perm,read⟩ := exchange H mw nw
  obtain ⟨T,spec⟩ := changeAtExists H (graphWiden base.family (D := fun _ => True) (fun _ _ => trivial)) i g
  have ch := (spec T).mpr rfl
  have bank : SlotBank w u T := by
    refine ⟨retype ch.1 ?_⟩
    intro j f jf
    rcases ((ch.2 j f).mp jf).2 with ⟨_,rfl⟩|⟨_,uf⟩
    · exact perm
    exact (typed base.family uf).2
  have same {j r t : V} (ne : j ≠ i) (rt : rel T j r t) : r = t := by
    obtain ⟨f,jf,rf⟩ := rt
    have uf := (((ch.2 j f).mp jf).2.resolve_left (fun h' => ne h'.1)).2
    exact id' j r t ⟨f,uf,rf⟩
  have swap {r t : V} (rt : rel T i r t) : Exchange m n r t := by
    have ig := (ch.2 i g).mpr ⟨succMem iu,.inl ⟨rfl,rfl⟩⟩
    exact ((read r t).mp ((bank.readAt ig).mp rt)).2
  have law : BankParentLaw w a L W T := by
    intro j k r t b d rt bd
    by_cases kj : k ∈ j
    · have ki : k ∈ i := by
        rcases (iu j).mp (bank.types rt).1 with ji|rfl
        · exact (ordMember trees.height ia).1 j ji k kj
        exact kj
      have ne : k ≠ i := by intro eq; subst k; exact noSelfMem H i ki
      cases same ne bd
      by_cases ji : j = i
      · subst j
        rcases swap rt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,_,eq⟩
        · exact sib k b
        · exact (sib k b).symm
        subst t
        exact Iff.rfl
      cases same ji rt
      exact Iff.rfl
    exact iff_of_false (fun p' => kj (trees.parentType p').1) (fun p' => kj (trees.parentType p').1)
  obtain ⟨V',act,keep,above⟩ :=
    extendSlotBank H trees (succOrd (ordMember trees.height ia) iu) ua bank law
  refine ⟨V',act,?_,fun r t rt => swap ((keep i (succMem iu) r t).mpr rt),?_⟩
  · intro j r t ji rt
    have ne : j ≠ i := by intro eq; subst j; exact noSelfMem H i ji
    exact same ne ((keep j ((iu j).mpr (.inl ji)) r t).mpr rt)
  intro j r t d ji ne
  exact above j r t d (fun ju => ne (((iu j).mp ju).resolve_left ji))

end IU4102.Native
