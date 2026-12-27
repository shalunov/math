import IU4102RecordPrefixWindow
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



/-- Translate a bounded demand in target coordinates to the existing
source action. A row outside the height contributes no constraints. -/
def PulledBits (U i d h b g : V) : Prop :=
  ∀ m t v, rel U i m t → t ∈ d → val h t v → m ∈ b ∧ val g m v

theorem TreeAction.pullBits (H : ZF V) (hw : omega w) (per : TreeAction w a L W U)
    (i : V) (dw : d ∈ w) (gh : maps h w w) :
    ∃ b g, b ∈ w ∧ maps g w w ∧ PulledBits U i d h b g := by
  by_cases ia : i ∈ a
  · obtain ⟨f,if'⟩ := total per.family ia
    have pf := (typed per.family if').2
    obtain ⟨b,bw,bound⟩ := reverseBound H hw pf.1 pf.2.1 dw
    obtain ⟨g,gg,read⟩ := chain H pf.1 gh
    refine ⟨b,g,bw,gg,?_⟩
    intro m t v mt td tv
    have ft := (per.readAt if').mp mt
    exact ⟨bound _ _ ft td,(read m v).mpr ⟨t,ft,tv⟩⟩
  exact ⟨d,h,dw,gh,fun _ _ _ mt => (ia (per.types mt).1).elim⟩

theorem TreeAction.neighbors (H : ZF V) (hw : omega w) (per : TreeAction w a L W U)
    (k j : V) (dw : d ∈ w) (gh : maps h w w) (gg : maps g w w) :
    ∃ b u v, b ∈ w ∧ maps u b w ∧ maps v b w ∧
      PulledBits U k d h b u ∧ PulledBits U j d g b v := by
  obtain ⟨l,f,lw,gf,left⟩ := per.pullBits H hw k dw gh
  obtain ⟨r,t,rw,gt,right'⟩ := per.pullBits H hw j dw gg
  obtain ⟨b,bw,lb,rb⟩ := jointLength H hw lw rw
  obtain ⟨u,fu⟩ := pastExists H f b
  obtain ⟨v,tv⟩ := pastExists H t b
  have sub' := (omegaOrd H hw).1 b bw
  refine ⟨b,u,v,bw,pastMaps gf sub' fu,pastMaps gt sub' tv,?_,?_⟩
  · intro m x y mx xd xy
    obtain ⟨ml,my'⟩ := left _ _ _ mx xd xy
    exact ⟨lb _ ml,(valPast fu).mpr ⟨lb _ ml,my'⟩⟩
  intro m x y mx xd xy
  obtain ⟨mr,my'⟩ := right' _ _ _ mx xd xy
  exact ⟨rb _ mr,(valPast tv).mpr ⟨rb _ mr,my'⟩⟩

def MarkedUp (Y j t S U d g : V) : Prop :=
  ∀ n v, n ∈ d → val g n v → MarkedTarget S U j n → (LinkBit Y j n t ↔ void v)

theorem PulledBits.upper (H : ZF V) (move : DiagramMove w a L W U' D Y)
    (pull : PulledBits U j d g b v) (up : ReadsUp D j m b v)
    (ij : succ i j) (mt : rel U' i m t) (keep : KeepsAssignments S U U') :
    MarkedUp Y j t S U d g := by
  rintro n x nd nx ⟨l,sl,ln⟩
  obtain ⟨lb,lx⟩ := pull l n x ln nd nx
  exact (move.link H ij (keep _ _ _ sl ln) mt).symm.trans (up l x lb lx)

end IU4102.Native
