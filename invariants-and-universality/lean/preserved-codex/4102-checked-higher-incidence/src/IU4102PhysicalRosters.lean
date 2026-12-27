import IU4102IncidentRoster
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



/-- Incidence extension in the original physical diagrams, including
all demands to the adjacent upper rank if it is present. -/
def FibreTrials (w a L W i j f D : V) : Prop :=
  ∀ s b d h g, s ∈ w → b ∈ w → d ∈ w → maps h d w → maps g d w →
    ∃ m t, m ∈ w ∧ m ∉ b ∧ Siblings w a L W i s m ∧ val f t m ∧
      ReadsDown D i m d h ∧ (j ∈ a → ReadsUp D j m d g)

theorem fibreTrials (H : ZF V) (ad : AD w) (num : PairNumbering w I z o)
    (trees : AddressTrees w a L W) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (fi : FibreInjection w a L W i f) :
    ∃ T, RealTests w T ∧ ∀ x D Y, val p x D → Passes w T x → RawAfter a D Y k →
      FibreTrials w a L W i j f Y := by
  have hw := trees.nats
  obtain ⟨T,gt,run⟩ := rosterTests H hw ad num bank chart ki ij ia
    (fun s m => Siblings w a L W i s m ∧ Incident f m)
    (both (siblingsF 3 4 5 6 7 2 0) (incidentF 8 0))
    (push a (push L (push W (push i (fun _ => f))))) (by intros; simp only [andS,siblingsS,incidentS,push])
  have ik : i ∉ k := fun ik => noSelfMem H i
    ((ordMember trees.height ia).1 k (succMem ki) i ik)
  have jk : j ∉ k := by
    intro jk
    have ji := (ordMember trees.height ia).1 k (succMem ki) j jk
    exact noSelfMem H i ((ordMember trees.height ia).1 j ji i (succMem ij))
  refine ⟨T,gt,?_⟩
  intro x D Y xd pass tail' s b d h g sw bw dw gh gg
  obtain ⟨r,gr,ir⟩ := fi.abundant H trees ad sw
  obtain ⟨m,mw,⟨sm,t,tm⟩,mb,down,up⟩ := (run x D xd pass).after tail' ia ik jk s sw
    ⟨r,graphWiden gr (fun _ hm => ⟨hm.1.1,hm.1.2,hm.2⟩),ir⟩ b d h g bw dw gh gg
  exact ⟨m,t,mw,mb,sm,tm,down,up⟩

def GridTrials (w a L W i j p₀ p₁ D : V) : Prop :=
  ∀ s t b d h g, s ∈ w → t ∈ w → Siblings w a L W i s t →
    b ∈ w → d ∈ w → maps h d w → maps g d w →
    ∃ m, m ∈ w ∧ m ∉ b ∧ val p₀ m s ∧ val p₁ m t ∧
      ReadsDown D i m d h ∧ (j ∈ a → ReadsUp D j m d g)

theorem gridTrials (H : ZF V) (ad : AD w) (num : PairNumbering w I z o)
    (trees : AddressTrees w a L W) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (grid : CrossProjections w a L W i p₀ p₁) :
    ∃ T, RealTests w T ∧ ∀ x D, val p x D → Passes w T x → GridTrials w a L W i j p₀ p₁ D := by
  obtain ⟨T,gt,run⟩ := rosterTests H trees.nats ad num bank chart ki ij ia
    (fun r m => ∃ s t, PairNumber I z o r s t ∧ val p₀ m s ∧ val p₁ m t)
    (ex (ex (both (rosterNumberF 6 7 8 4 1 0) (both (valF 9 2 1) (valF 10 2 0)))))
    (push I (push z (push o (push p₀ (fun _ => p₁))))) (by intros; simp only [exS,andS,rosterNumberS,valS,push])
  refine ⟨T,gt,?_⟩
  intro x D xd pass s t b d h g sw tw sib bw dw gh gg
  obtain ⟨r,rw,st⟩ := num.encode s t sw tw
  obtain ⟨f,gf,fi⟩ := grid.grid s t sw tw sib
  obtain ⟨m,mw,⟨_,_,st',ms,mt⟩,mb,down,up⟩ := run x D xd pass r rw
    ⟨f,graphWiden gf (fun _ h' => ⟨(typed grid.left.labels h'.1).1,s,t,st,h'⟩),fi⟩ b d h g bw dw gh gg
  obtain ⟨rfl,rfl⟩ := num.unique _ _ _ _ _ st st'
  exact ⟨m,mw,mb,ms,mt,down,up⟩

end IU4102.Native
