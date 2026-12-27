import IU4102SnapLift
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


def GenericAgreement (w I z o N X R t f k : V) : Prop :=
  ∃ T, DiagramTests w I z o N X T ∧ ∀ D D', D ∈ X → D' ∈ X → Passes w T D → Passes w T D' →
    meet R k D D' → Observed t f D D'

def genericAgreementF (w I z o N X R t f k : Nat) : F :=
  ex (both (diagramTestsF (w+1) (I+1) (z+1) (o+1) (N+1) (X+1) 0)
    (.all (.all (.imp (.mem 1 (X+3)) (.imp (.mem 0 (X+3))
      (.imp (internalPassesF (w+3) 2 1) (.imp (internalPassesF (w+3) 2 0)
        (.imp (meetF (R+3) (k+3) 1 0) (observedF (t+3) (f+3) 1 0)))))))))

theorem genericAgreementS (s : Nat → V) (w I z o N X R t f k : Nat) :
    sat (genericAgreementF w I z o N X R t f k) s ↔
      GenericAgreement (s w) (s I) (s z) (s o) (s N) (s X) (s R) (s t) (s f) (s k) := by
  simp only [genericAgreementF,GenericAgreement,exS,andS,diagramTestsS,sat,internalPassesS,meetS,observedS,push]

def ComeagerCut (w I z o N X R t a f j : V) : Prop :=
  le j a ∧ GenericAgreement w I z o N X R t f j ∧
    ∀ k, k ∈ j → ¬ GenericAgreement w I z o N X R t f k

def comeagerCutF (w I z o N X R t a f j : Nat) : F :=
  both (alt (.mem j a) (.eq j a)) (both (genericAgreementF w I z o N X R t f j)
    (.all (.imp (.mem 0 (j+1)) (.imp (genericAgreementF (w+1) (I+1) (z+1) (o+1) (N+1)
      (X+1) (R+1) (t+1) (f+1) 0) .bot))))

theorem comeagerCutS (s : Nat → V) (w I z o N X R t a f j : Nat) :
    sat (comeagerCutF w I z o N X R t a f j) s ↔
      ComeagerCut (s w) (s I) (s z) (s o) (s N) (s X) (s R) (s t) (s a) (s f) (s j) := by
  simp only [comeagerCutF,ComeagerCut,le,andS,orS,sat,genericAgreementS,Not,push]

theorem PhysicalChart.fullTests (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) :
    ∃ T, DiagramTests w I z o N X T ∧ ∀ D, D ∈ X → Passes w T D := by
  have ok : sub X X ∧ DiagramOpen w I z o N X X ∧ DiagramDense w I z o N X X := by
    obtain ⟨b,bw,_⟩ := hw.1.1
    refine ⟨fun _ e' => e',fun _ _ => ⟨b,bw,fun _ tx _ => tx⟩,?_⟩
    intro D k dx _
    obtain ⟨x,xd⟩ := chart.onto H hw num bank D dx
    exact ⟨D,dx,(chart.openCylinder H hw num bank xd dx k).mpr ⟨x,xd,.refl _ _⟩,dx⟩
  obtain ⟨T,gT,rT⟩ := constantGraph (A := el w)
    (B := fun U => sub U X ∧ DiagramOpen w I z o N X U ∧ DiagramDense w I z o N X U)
    H ⟨w,fun _ => Iff.rfl⟩ ok
  exact ⟨T,gT,fun _ dx i iw => ⟨X,(rT i X).mpr ⟨iw,rfl⟩,dx⟩⟩

theorem FixedDiagram.comeagerCut (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D) (gf : fam f (cls (el X) (meet R a))) :
    ∃ j, ComeagerCut w I z o N X R t a f j ∧
      ∀ d, ComeagerCut w I z o N X R t a f d ↔ d = j := by
  obtain ⟨T,tests,_⟩ := chart.fullTests H hw num bank
  have top : GenericAgreement w I z o N X R t f a :=
    ⟨T,tests,fun _ _ dx dy _ _ => observedTop H data gt rt gf dx dy⟩
  obtain ⟨b,ab⟩ := adjunction H a a
  obtain ⟨j,jb,ok,least⟩ := firstExists H (succOrd ha ab) (GenericAgreement w I z o N X R t f)
    (genericAgreementF 1 2 3 4 5 6 7 8 9 0) (push w (push I (push z (push o (push N (push X (push R (push t (fun _ => f)))))))))
    (by intro; simp only [genericAgreementS,push]) ⟨a,(ab a).mpr (.inr rfl),top⟩
  have cut : ComeagerCut w I z o N X R t a f j := ⟨(ab j).mp jb,ok,least⟩
  refine ⟨j,cut,fun d => ⟨?_,fun eq => eq.symm ▸ cut⟩⟩
  intro other
  rcases compareOrd H (leOrd ha other.1) (leOrd ha cut.1) with (dj|eq)|jd
  · exact (least d dj other.2.1).elim
  · exact eq
  exact (other.2.2 j jd ok).elim

end IU4102.Native
