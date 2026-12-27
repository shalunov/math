import IU4102MatchRelative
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


/-- Relative category fusion on a possibly nonclosed set. The limit lies
    in its closure, and every individual test is forced by a finite move. -/
theorem DenseAt.branch (H : ZF V) (hw : omega w) (ad : AD w)
    (space : ∀ x, x ∈ X → maps x w w) (nonempty : ∃ x, x ∈ X)
    (dense : DenseAt w X D) :
    ∃ x, maps x w w ∧ Passes w D x ∧ ∀ i, i ∈ w → ∃ y, y ∈ X ∧ SameWord y x i := by
  obtain ⟨J,gJ,ij⟩ := historyIndex H hw ad
  have index : MoveIndex w J := ⟨gJ,ij⟩
  have ow := omegaOrd H hw
  obtain ⟨r,gr,run⟩ := play H ow (FirstCommit w J X D) (firstCommitF 3 4 5 6 2 1 0)
    (push w (push J (push X (fun _ => D)))) (by intros; simp only [firstCommitS,push])
    (index.relativeStep H hw space dense)
  have all' : ∀ i, i ∈ w → ∀ h, past r i h → CanTrace J X h := by
    refine stepInduction H hw (fun i => ∀ h, past r i h → CanTrace J X h)
      (.all (.imp (pastF 2 1 0) (canTraceF 3 4 0)))
      (push r (push J (fun _ => X))) (by intro; simp only [sat,pastS,canTraceS,push]) ?_ ?_
    · intro i iw zi h ph
      obtain ⟨x,xx⟩ := nonempty
      refine ⟨x,xx,?_⟩
      rintro n v ⟨k,⟨m,km,_⟩,_⟩
      exact (zi k ((valPast ph).mp km).1).elim
    intro i j iw _ ij ih p pp
    obtain ⟨h,ph⟩ := pastExists H r i
    obtain ⟨m,im⟩ := total gr iw
    obtain ⟨x,xx,tr,_⟩ := (run i iw h ph m im).1.2 (ih _ ph) p (extendPastMove H gr ph iw hw im ij pp)
    exact ⟨x,xx,tr⟩
  obtain ⟨x,gx,tr⟩ := index.traceExists H hw gr (fun _ a => a)
  have atStep : ∀ i, i ∈ w → row D i x ∧ ∃ y, y ∈ X ∧ SameWord y x i := by
    intro i iw
    obtain ⟨j,jw,ij⟩ := hw.1.2 i iw
    obtain ⟨h,ph⟩ := pastExists H r i
    obtain ⟨p,pp⟩ := pastExists H r j
    obtain ⟨m,im⟩ := total gr iw
    obtain ⟨y,yy,_,force⟩ := (run i iw h ph m im).1.2 (all' i iw h ph) p
      (extendPastMove H gr ph iw hw im ij pp)
    obtain ⟨same,hit⟩ := force x gx (tr.restrict (ordMember ow jw) pp)
    exact ⟨hit,y,yy,same⟩
  exact ⟨x,gx,fun i iw => (atStep i iw).1,fun i iw => (atStep i iw).2⟩


end IU4102.Native
