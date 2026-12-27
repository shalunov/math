import IU4102LockCondition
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



def SwapEdge (c b x y : V) : Prop :=
  ¬ Incident c x ∧ x ∉ b ∧ y ∉ b ∧ val c x y

def swapEdgeF (c b x y : Nat) : F :=
  both (.imp (incidentF c x) .bot) (both (.imp (.mem x b) .bot)
    (both (.imp (.mem y b) .bot) (valF c x y)))

theorem swapEdgeS (env : Nat → V) (c b x y : Nat) :
    sat (swapEdgeF c b x y) env ↔ SwapEdge (env c) (env b) (env x) (env y) := by
  simp only [swapEdgeF,SwapEdge,andS,incidentS,sat,valS,Not]

def Flip (c b x y : V) : Prop :=
  SwapEdge c b x y ∨ SwapEdge c b y x ∨
    (¬ ∃ t, SwapEdge c b x t) ∧ (¬ ∃ t, SwapEdge c b t x) ∧ x = y

theorem Flip.symm (h : Flip c b x y) : Flip c b y x := by
  rcases h with h|h|⟨l,r,rfl⟩
  · exact .inr (.inl h)
  · exact .inl h
  exact .inr (.inr ⟨l,r,rfl⟩)

theorem Flip.uniqueAt (sh : SharedLabels w a L W k c priv₀)
    (h : Flip c b x y) (h' : Flip c b x z) : y = z := by
  rcases h with h|h|⟨l,r,rfl⟩ <;> rcases h' with g|g|⟨l',r',rfl⟩
  · exact unique sh.labels h.2.2.2 g.2.2.2
  · exact (h.1 ⟨_,g.2.2.2⟩).elim
  · exact (l' ⟨_,h⟩).elim
  · exact (g.1 ⟨_,h.2.2.2⟩).elim
  · exact sh.single _ _ _ h.2.2.2 g.2.2.2
  · exact (r' ⟨_,h⟩).elim
  · exact (l ⟨_,g⟩).elim
  · exact (r ⟨_,g⟩).elim
  · rfl

theorem SharedLabels.flip (H : ZF V) (hw : omega w) (sh : SharedLabels w a L W k c priv₀)
    (bw : b ∈ w) :
    ∃ σ d, SlotPermutation w σ ∧ d ∈ w ∧
      (∀ x y, val σ x y → x ∈ b → x = y) ∧
      ∀ x y, val σ x y → x ∉ d → ¬ Incident c x → Incident c y := by
  obtain ⟨σ,gσ,read⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (Flip c b)
    (alt (swapEdgeF 2 3 1 0) (alt (swapEdgeF 2 3 0 1)
      (both (.imp (ex (swapEdgeF 3 4 2 0)) .bot)
        (both (.imp (ex (swapEdgeF 3 4 0 2)) .bot) (.eq 1 0)))))
    (push c fun _ => b) (by intros; simp only [orS,andS,swapEdgeS,sat,exS,Flip,Not,push])
    (by
      intro x xw
      have exists' : ∃ y, y ∈ w ∧ Flip c b x y := by
        by_cases h : ∃ y, SwapEdge c b x y
        · obtain ⟨y,xy⟩ := h
          exact ⟨y,(typed sh.labels xy.2.2.2).2,.inl xy⟩
        by_cases g : ∃ y, SwapEdge c b y x
        · obtain ⟨y,yx⟩ := g
          exact ⟨y,(typed sh.labels yx.2.2.2).1,.inr (.inl yx)⟩
        exact ⟨x,xw,.inr (.inr ⟨h,g,rfl⟩)⟩
      obtain ⟨y,yw,xy⟩ := exists'
      exact ⟨y,yw,fun z => ⟨fun xz => xz.uniqueAt sh xy,fun eq => eq.symm ▸ xy⟩⟩)
  obtain ⟨t,tw,back⟩ := reverseBound H hw sh.labels sh.single bw
  obtain ⟨d,dw,bd,td⟩ := jointLength H hw bw tw
  refine ⟨σ,d,⟨gσ,?_,?_⟩,dw,?_,?_⟩
  · intro x y z xz yz
    exact ((read x z).mp xz).2.symm.uniqueAt sh ((read y z).mp yz).2.symm
  · intro x xw
    obtain ⟨y,xy⟩ := total gσ xw
    exact ⟨y,(read y x).mpr ⟨(typed gσ xy).2,((read x y).mp xy).2.symm⟩⟩
  · intro x y xy xb
    rcases ((read _ _).mp xy).2 with h|h|h
    · exact (h.2.1 xb).elim
    · exact (h.2.2.1 xb).elim
    exact h.2.2
  intro x y xy xd priv
  obtain ⟨z,xz⟩ := total sh.labels (typed gσ xy).1
  have fz : Flip c b x z :=
    .inl ⟨priv,fun xb => xd (bd _ xb),fun zb => xd (td _ (back _ _ xz zb)),xz⟩
  exact fz.uniqueAt sh ((read _ _).mp xy).2 ▸ (show Incident c z from ⟨x,xz⟩)


end IU4102.Native
