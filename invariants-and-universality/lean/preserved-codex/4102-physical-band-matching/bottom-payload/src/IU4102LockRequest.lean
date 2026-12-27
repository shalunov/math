import IU4102LockCandidate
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



def ServicedWindow (w a L W I z o N k u v p₄ p₅ D t f D₀ D₁ r : V) : Prop :=
  ∀ S₀ S₁ U₀ U₁ Y₀ Y₁ s d, PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ Y₀ Y₁ s d → MarkBank w a L W S₀ → MarkBank w a L W S₁ → CitesBottom w I z o N k u v r s U₀ U₁ d →
  ∀ j₀ j₁ x₀ x₁ y₀ y₁ n, j₀ ∈ a → j₁ ∈ a → x₀ ∈ w → x₁ ∈ w → y₀ ∈ w → y₁ ∈ w → n ∈ w →
  ∃ G₀ G₁, MarkBank w a L W G₀ ∧ MarkBank w a L W G₁ ∧
    IncludesMarks S₀ G₀ ∧ IncludesMarks S₁ G₁ ∧ BothWays G₀ U₀ j₀ x₀ y₀ ∧ BothWays G₁ U₁ j₁ x₁ y₁ ∧
  ∀ U₂ U₃, Revision w a L W k G₀ U₀ U₂ → Revision w a L W k G₁ U₁ U₃ →
    ∃ r' l Z₀ Z₁, maps r' w w ∧ SameWord s r' d ∧ sub d l ∧
      Passes w D r' ∧ Served w D n r' l ∧ val p₄ r' Z₀ ∧ val p₅ r' Z₁ ∧
      MarkedPayloads G₀ U₂ D₀ k Z₀ ∧ MarkedPayloads G₁ U₃ D₁ k Z₁ ∧ ¬ Observed t f Z₀ Z₁ ∧
      ∀ A j b, sub b d → Served w A j s b → Served w A j r' l

theorem Candidates.request (H : ZF V) (trees : AddressTrees w a L W)
    (pair' : RawChart w X p₄ p₅) (ka : k ∈ a) (zk : void k)
    (supply : Candidates w a L W I z o N k u v p₄ p₅ D t f D₀ D₁ r) : ServicedWindow w a L W I z o N k u v p₄ p₅ D t f D₀ D₁ r := by
  intro S₀ S₁ U₀ U₁ Y₀ Y₁ s d win m₀ m₁ cites
  intro j₀ j₁ x₀ x₁ y₀ y₁ n ja jb xw xv yw yv nw
  obtain ⟨G₀,g₀,inc₀,track₀⟩ := m₀.track H trees win.move₀.per ja xw yw
  obtain ⟨G₁,g₁,inc₁,track₁⟩ := m₁.track H trees win.move₁.per jb xv yv
  refine ⟨G₀,G₁,g₀,g₁,inc₀,inc₁,track₀,track₁,?_⟩
  intro U₂ U₃ left right'
  have l₀ : Revision w a L W k S₀ U₀ U₂ :=
    ⟨left.per,fun _ _ _ h => left.keep _ _ _ (inc₀ _ _ h),left.before⟩
  have l₁ : Revision w a L W k S₁ U₁ U₃ :=
    ⟨right'.per,fun _ _ _ h => right'.keep _ _ _ (inc₁ _ _ h),right'.before⟩
  have fixed := cites.preserve win.win₀ win.win₁ l₀ l₁
  obtain ⟨b₀,bw,free₀⟩ := g₀.freeAfter H trees left.per ka
  obtain ⟨b₁,cw,free₁⟩ := g₁.freeAfter H trees right'.per ka
  obtain ⟨b,dw,bd,cd⟩ := jointLength H trees.nats bw cw
  obtain ⟨V₀,mv₀⟩ := left.run H trees win.move₀.source
  obtain ⟨V₁,mv₁⟩ := right'.run H trees win.move₁.source
  obtain ⟨r',l,Z₀,Z₁,gr',word,dl,pass,served,code₀,code₁,keep₀,keep₁,no⟩ :=
    supply _ _ _ _ s d n b mv₀ mv₁ (typed pair'.1 win.code₀).1 win.length nw dw fixed
  exact ⟨r',l,Z₀,Z₁,gr',word,dl,pass,served,code₀,code₁,
    keep₀.marked zk mv₀ (fun x h => bd x (Classical.byContradiction fun xb => free₀ x xb h)),
    keep₁.marked zk mv₁ (fun x h => cd x (Classical.byContradiction fun xb => free₁ x xb h)),no,
    fun _ _ _ le' old => old.prolong word le' dl served.1⟩


end IU4102.Native
