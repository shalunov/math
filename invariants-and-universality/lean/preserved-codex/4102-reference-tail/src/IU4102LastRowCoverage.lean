import IU4102LastRowTransfer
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


def EndpointLift (w D p₄ p₅ u₀ u₁ b : V) : Prop :=
  ∃ r x₀ x₁, maps r w w ∧ Passes w D r ∧ val u₀ b x₀ ∧ val u₁ b x₁ ∧ val p₄ r x₀ ∧ val p₅ r x₁

def endpointLiftF (w D p₄ p₅ u₀ u₁ b : Nat) : F :=
  ex (ex (ex (both (mapsF 2 (w+3) (w+3)) (both (internalPassesF (w+3) (D+3) 2)
    (both (valF (u₀+3) (b+3) 1) (both (valF (u₁+3) (b+3) 0)
      (both (valF (p₄+3) 2 1) (valF (p₅+3) 2 0))))))))

theorem endpointLiftS (s : Nat → V) (w D p₄ p₅ u₀ u₁ b : Nat) :
    sat (endpointLiftF w D p₄ p₅ u₀ u₁ b) s ↔
      EndpointLift (s w) (s D) (s p₄) (s p₅) (s u₀) (s u₁) (s b) := by
  simp only [endpointLiftF,EndpointLift,exS,andS,mapsS,internalPassesS,valS,push]

def DirectCoverage (w D p₄ p₅ u₀ u₁ : V) : Prop :=
  ∃ T, RealTests w T ∧ ∀ b, maps b w w → Passes w T b → EndpointLift w D p₄ p₅ u₀ u₁ b

theorem IndependentChart.lastCoverage (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j) (ha : ord a) (top : succ k a) (ad : AD w)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ch : ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂)
    (xd : val p x Y₀) (pre₀ : RawBelow Y₀ D₀ k) (pre₁ : RawBelow Y₀ D₁ k)
    (rich : RichOver w u v S' D x) :
    DirectCoverage w D p₄ p₅ u₀ u₁ := by
  obtain ⟨R',hr⟩ := graphSpace H w w
  obtain ⟨Z',hz⟩ := sep H R' (fun b => ¬ EndpointLift w D p₄ p₅ u₀ u₁ b)
    (.imp (endpointLiftF 1 2 3 4 5 6 0) .bot) (push w (push D (push p₄ (push p₅ (push u₀ (fun _ => u₁))))))
    (by intro; simp only [sat,Not,endpointLiftS,push])
  rcases windowOrResidual H hw ad Z' with ⟨r₀,d₀,gr₀,dw,T,tests,no⟩|⟨T,tests,miss⟩
  · obtain ⟨r,l,y,b,rl,ry,eq,pass,gb,pb,word,al,ar⟩ := rich.simultaneous H hw num bank ad
      pair'.splice.product ch.labels.left.labels ch.labels.left.inject ch.labels.right.labels
      ch.labels.right.inject ch.labels.disjoint tests gr₀ dw mask
    obtain ⟨x₀,bx₀⟩ := total ch.left.chart gb
    obtain ⟨x₁,bx₁⟩ := total ch.right.chart gb
    have hit := pair'.lastTransfer H hw num bank chart mask ha top ch xd pre₀ pre₁ rl ry eq al ar bx₀ bx₁
    exact (((hz b).mp (no b gb word pb)).2 ⟨r,x₀,x₁,(typed pair'.splice.product.fst rl).1,
      pass,bx₀,bx₁,hit⟩).elim
  exact ⟨T,tests,fun b gb pb => Classical.byContradiction fun bad =>
    miss b gb pb ((hz b).mpr ⟨(hr b).mpr gb,bad⟩)⟩

theorem DirectCoverage.transfer (ch : RawChart w X u₀ u₁)
    (cov : DirectCoverage w D p₄ p₅ u₀ u₁) (miss : MissesThroughout w t f p₄ p₅ D) :
    ResidualMiss w t f u₀ u₁ := by
  obtain ⟨A,ga,read⟩ := cov
  refine ⟨A,ga,?_⟩
  intro b gb pb hit
  obtain ⟨r,x₀,x₁,gr,pr,bx₀,bx₁,rx₀,rx₁⟩ := read b gb pb
  exact miss r gr pr ⟨x₀,x₁,rx₀,rx₁,hit.read ch bx₀ bx₁⟩

end IU4102.Native
