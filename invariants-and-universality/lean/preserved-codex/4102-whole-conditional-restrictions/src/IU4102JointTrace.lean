import IU4102JointTieRight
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

def TraceAt (w I z o k h₀ h₁ f₂ V₀ V₁ V₂ V₃ U₀ U₁ x : V) : Prop :=
  ∃ r s Y₀ Y₁ Y₂ Y₃,
    maps r w w ∧ maps s w w ∧ Passes w U₀ r ∧ Passes w U₁ s ∧
    val V₀ r Y₀ ∧ val V₁ r Y₂ ∧ val V₂ s Y₁ ∧ val V₃ s Y₃ ∧
    LabelRead w I z o k h₀ Y₀ x ∧ LabelRead w I z o k h₁ Y₁ x ∧
    LabelRead w I z o k f₂ Y₂ x ∧ LabelRead w I z o k f₂ Y₃ x

theorem TripleLabels.traceTests (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (ad : AD w) (prod : StreamProduct w u v) (ka : k ∈ a)
    (zk : void k) (ki : succ k i) (ij : succ i j)
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃) (labels : TripleLabels w c₀ c₁ c₃ c₄ f₂ g₀ g₁ h₀ h₁) (left : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (right' : OpenTypedChart w a I z o N X k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃) (tests₀ : RealTests w U₀) (tests₁ : RealTests w U₁) :
    ∃ A, RealTests w A ∧ ∀ x, maps x w w → Passes w A x → TraceAt w I z o k h₀ h₁ f₂ V₀ V₁ V₂ V₃ U₀ U₁ x := by
  have col := labels.colours
  obtain ⟨B,gb,lift₀⟩ := left.labelTests H trees.nats num bank ad chart ka zk prod ki ij
    pat.mid₀.common labels.left col.first col.i₀ col.sep₀₁ tests₀
  obtain ⟨C,gc,lift₁⟩ := right'.labelTests H trees.nats num bank ad chart ka zk prod ki ij
    pat.mid₁.common labels.right col.first col.i₀ col.sep₀₂ tests₁
  obtain ⟨A,ga,read⟩ := intersectTests H trees.nats gb gc
  refine ⟨A,ga,?_⟩
  intro x gx px
  obtain ⟨r,Y₀,Y₂,gr,pr,ry,rz,wing,mid⟩ := lift₀ x gx ((read _).mp px).1
  obtain ⟨s,Y₁,Y₃,gs,ps,sy,sz,wing',mid'⟩ := lift₁ x gx ((read _).mp px).2
  exact ⟨r,s,Y₀,Y₁,Y₂,Y₃,gr,gs,pr,ps,ry,rz,sy,sz,wing,wing',mid,mid'⟩

theorem AlignedDigits.onEndpoint (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (gh : maps h w w) (ka : k ∈ a) (gb : maps b w w)
    (dx : D ∈ X) (xy : val p x Y) (same : ∀ g, val Y k g ↔ val D k g)
    (align : AlignedDigits w I z o N k h x b) :
    LabelRead w I z o k h D b := by
  obtain ⟨u,ch⟩ := splitChart H hw num chart.space dx k gh
  obtain ⟨D',bd⟩ := total ch.chart gb
  have eq := align.atRank H hw num bank chart ch ka xy bd
  intro m l v ml mv
  obtain ⟨g,kg,gv⟩ := mv
  exact ch.produces ka bd _ _ _ ml ⟨g,(eq g).mp ((same g).mpr kg),gv⟩

end IU4102.Native
