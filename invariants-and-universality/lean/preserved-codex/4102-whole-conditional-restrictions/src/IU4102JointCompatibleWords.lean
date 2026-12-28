import IU4102JointTripleReserve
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

def SameSplit (k D Y : V) : Prop := ∀ f, val D k f ↔ val Y k f

def DenseOverSplit (w k V₀ V₁ D D₀ D₂ : V) : Prop :=
  ∀ r Y Z d, val V₀ r Y → val V₁ r Z → SameSplit k D₀ Y → SameSplit k D₂ Z → d ∈ w →
    ∃ s Y' Z', maps s w w ∧ SameWord r s d ∧ Passes w D s ∧ val V₀ s Y' ∧ val V₁ s Z' ∧
      SameSplit k D₀ Y' ∧ SameSplit k D₂ Z'

theorem LabelRead.transfer (read : LabelRead w I z o k h D x) (eq : SameSplit k D T) :
    LabelRead w I z o k h T x := by
  rintro m b v mb ⟨g,kg,gv⟩
  exact read _ _ _ mb ⟨g,(eq _).mpr kg,gv⟩

theorem FullSection.dense (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (chart : PhysicalChart w a I z o N X p) (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) (ka : k ∈ a) (zk : void k) (gh : maps h w w) (gf : maps f w w)
    (rd : D₀ ∈ X) (rm : D₂ ∈ X) (gx : maps x w w)
    (one : LabelRead w I z o k h D₀ x) (two : LabelRead w I z o k f D₂ x)
    (sec' : FullSection w I z o k h f V₀ V₁ D x) :
    DenseOverSplit w k V₀ V₁ D D₀ D₂ := by
  intro r Y Z d ry rz eq₀ eq₁ dw
  obtain ⟨s,Y',Z',gs,rs,ps,sy,sz,yh,zf⟩ :=
    sec' r Y Z d ry rz (one.transfer eq₀) (two.transfer eq₁) dw
  exact ⟨s,Y',Z',gs,rs,ps,sy,sz,
    one.equalRow H hw num ka zk gh gx ((chart.space _).mp rd)
      ((chart.space _).mp (typed full.graphs.1 sy).2) yh,
    two.equalRow H hw num ka zk gf gx ((chart.space _).mp rm)
      ((chart.space _).mp (typed full.graphs.2 sz).2) zf⟩

theorem DenseOverSplit.obtainMatch (hw : omega w)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (rx : D₀ ∈ X) (rz : D₂ ∈ X) (pair' : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₂)
    (dense : DenseOverSplit w k V₀ V₁ D D₀ D₂) :
    ∃ r Y Z, maps r w w ∧ Passes w D r ∧ val V₀ r Y ∧ val V₁ r Z ∧
      SameSplit k D₀ Y ∧ SameSplit k D₂ Z := by
  obtain ⟨d,dw,_⟩ := hw.1.1
  obtain ⟨s,sy,sz⟩ := (full.exactRange D₀ D₂).mpr ⟨rx,rz,pair'⟩
  obtain ⟨r,Y,Z,gr,_,hit⟩ := dense _ _ _ _ sy sz (fun _ => Iff.rfl) (fun _ => Iff.rfl) dw
  exact ⟨r,Y,Z,gr,hit⟩

end IU4102.Native
