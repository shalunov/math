import IU4102JointExtend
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

def ThroughRows (k i j D Y : V) : Prop :=
  ∀ r, r = k ∨ r = i ∨ r = j → ∀ f, val D r f ↔ val Y r f

theorem OutsideRows.same (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (tail' : OutsideRows w I z o N k i j S)
    (chart : PhysicalChart w a I z o N X p)
    (old : val p x Y) (fresh : val p y Z) (cut : FixedHead w h S x y) :
    ThroughRows k i j Y Z := by
  intro r low
  by_cases ra : r ∈ a
  · exact chart.retain H hw num bank old fresh ra
      (fun _ _ _ val' pos => (cut.tail ((tail'.ground num bank pos).mpr low) val').symm)
  have out := (chart.space _).mp (typed chart.fn old).2
  have out' := (chart.space _).mp (typed chart.fn fresh).2
  exact fun _ => iff_of_false (fun eq => ra (typed out.family eq).1)
    (fun eq => ra (typed out'.family eq).1)

theorem ThroughRows.pullBack (H : ZF V) (trees : AddressTrees w a L W)
    (move : Reindexed w a L W D Y) (raw : RawAddressData w a Z)
    (same : ThroughRows k i j Y Z) :
    ∃ D', RawAddressData w a D' ∧ ThroughRows k i j D D' ∧ Reindexed w a L W D' Z := by
  obtain ⟨U,mv⟩ := move
  obtain ⟨U',inv,rev⟩ := mv.per.inverse H
  have act := mv.per.diagramReverse H inv rev trees mv.source mv.target mv.acts
  have back : DiagramMove w a L W U' Y D := ⟨inv,mv.target,mv.source,act⟩
  obtain ⟨D',new,code⟩ := inv.diagram H trees raw
  have out := (code D').mpr rfl
  refine ⟨D',new,?_,Reindexed.reverse H trees ⟨U',inv,raw,new,out⟩⟩
  exact fun r low f => (back.rankTransfer (same _ low) (fun _ => Iff.rfl) f).trans
    (out.2 r f).symm

end IU4102.Native
