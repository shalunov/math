import IU4102JointPrivateRead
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

theorem PrivateRead.grow (H : ZF V) (trees : AddressTrees w a L W) (ki : succ k i) (ia : i ∈ a) (mv : DiagramMove w a L W U D₂ Y) (fit : PrivateRead k i c₀ b S U Y Z)
    (new' : DiagramMove w a L W R D₂ Y₃) (rev : Revision w a L W k S U R)
    (attached : ∀ r n, row T r n → row S r n ∨ r ∈ k ∨ (r = k ∧ n = m))
    (mt : rel R k m t)
    (hit : t ∈ b → ¬ Incident c₀ t →
      (∀ x y, rel Y₃ k t x → rel Z k t y → SlotRead k b x y) ∧
      ∀ n r, row S i n → rel R i n r → (LinkBit Y₃ i r t ↔ LinkBit Z i r t)) :
    PrivateRead k i c₀ b T R Y₃ Z := by
  have no : i ≠ k := by intro e; subst i; exact noSelfMem H k (succMem ki)
  have side : ∀ n, row T i n → row S i n := fun n tn =>
    ((attached _ _ tn).resolve_right (fun bad =>
      bad.elim (asymm H (succMem ki)) (fun h => no h.1)))
  intro m' t' marked edge tb priv
  rcases attached _ _ marked with old|bad|eq
  · have kt := (rev.per.types edge).1
    obtain ⟨u,mu⟩ := mv.per.defined kt (rev.per.types edge).2.1
    cases rev.per.single edge (rev.keep _ _ _ old mu)
    have ok := fit _ _ old mu tb priv
    constructor
    · intro x y tx ty
      obtain ⟨z,mz⟩ := mv.source.cellAt kt (rev.per.types edge).2.1
      obtain ⟨p,tp⟩ := mv.target.cellAt kt (rev.per.types edge).2.2
      cases mv.coincide H trees new' rev.before mu edge mz mz tp tx
      exact ok.1 _ _ tp ty
    intro n r tn nr
    have sn := side _ tn
    obtain ⟨s,ns⟩ := mv.per.defined ia (rev.per.types nr).2.1
    cases rev.per.single nr (rev.keep _ _ _ sn ns)
    exact (new'.link H ki nr edge).symm.trans
      ((mv.link H ki ns mu).trans (ok.2 _ _ sn ns))
  · exact (noSelfMem H k bad).elim
  cases eq.2
  cases rev.per.single mt edge
  exact ⟨(hit tb priv).1,fun n r tn => (hit tb priv).2 n r (side _ tn)⟩

end IU4102.Native
