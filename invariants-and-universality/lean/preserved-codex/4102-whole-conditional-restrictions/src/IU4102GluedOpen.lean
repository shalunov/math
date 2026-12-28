import IU4102GluedNear
import IU4102BottomRefresh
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

theorem GluedChart.openStrips (H : ZF V) (hw : omega w) (ha : ord a)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (raw : PhysicalChart w a I z o N X h)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j) (zz : void z₀) (za : z₀ ∈ a)
    (lay : BottomLayout w k c₀ c₁ f g)
    (full : OpenTypedChart w a I z o N X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁)
    (chart : GluedChart w z₀ f g V₀ V₁ p) (dw : d ∈ w) :
    ∃ b, b ∈ w ∧ ∀ r B T, val p r B → RealRoster w T → SameStrips w b B T →
      ∃ s, val p s T ∧ SameWord r s d := by
  obtain ⟨b,bw,bound⟩ := slotBound H hw num bank dw
  refine ⟨b,bw,?_⟩
  intro r B T rb gt same
  obtain ⟨gr,gb⟩ := typed chart.fn rb
  obtain ⟨Y,ry⟩ := total full.graphs.1 gr
  obtain ⟨Z,rz⟩ := total full.graphs.2 gr
  obtain ⟨by',bz⟩ := chart.lines _ _ _ _ ry rz rb
  obtain ⟨yx,zx,tp⟩ := (full.exactRange _ _).mp ⟨r,ry,rz⟩
  have y := (raw.space _).mp yx
  have z' := (raw.space _).mp zx
  obtain ⟨Y',Z',y',z'',oy,oz,new',ty,tz⟩ := lay.refresh H ha ka zz za ki ij y z' tp gt
  obtain ⟨s,gs,rs,sy,sz⟩ := full.reopen _ _ _ _ _ _ ry rz ((raw.space _).mpr y') ((raw.space _).mpr z'') new' dw
    (by'.near bank zz bound lay.left gb gt ty oy y same)
    (bz.near bank zz bound lay.right gb gt tz oz z' same)
  obtain ⟨T',st⟩ := total chart.fn gs
  obtain ⟨ty',tz'⟩ := chart.lines _ _ _ _ sy sz st
  exact ⟨s,lay.uniqueRoster H (typed chart.fn st).2 gt ty' tz' ty tz ▸ st,rs⟩

#print axioms GluedChart.openStrips
end IU4102.Native
