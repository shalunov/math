import IU4102FusionSection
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



/-- Schedule a residual section on the original pair stream before
choosing the physical witnesses and installing the class copies. -/
theorem PassingSupply.conditioned (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a)
    (ad : AD w)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (split : SplitTests w a L W X O R B E I z o θ F₀ t T S k p₄ p₅ f D) (supply : PassingSupply w a L W X O R B E I z o N θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D p priv₀ priv₁) :
    ∃ r M l D₀ D₁ D₂, maps r w w ∧ Passes w D r ∧ TripleWindows w a L W X B E I z o N k i j l c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ ∧
      SafeSection w u v M D r ∧
      (∀ s Z₀ Z₁, Locks u v M r s → val p₄ s Z₀ → val p₅ s Z₁ →
        RawBelow D₀ Z₀ i ∧ RawBelow D₁ Z₁ i) ∧
      (void k → ∀ m, m ∈ w → ∃ T' D', RealTests w T' ∧ Passes w T' r ∧
        SplitTests w a L W X O R B E I z o θ F₀ t T S k p₄ p₅ f D' ∧ Passes w D' r ∧
        (∀ s, Passes w D' s ↔ Passes w D s ∧ Passes w T' s) ∧
        BlockedAt w a L W I z o N k p₄ p₅ D₀ D₁ T' m) :=
  (pair'.sectionSchedule H trees ad num bank chart ia ij split.tests).elim fun M ms =>
  ms.elim fun A test =>
  (supply A A test.1 test.1).elim fun r ex₀ =>
  ex₀.elim fun _ ex₁ => ex₁.elim fun Y₀ ex₂ => ex₂.elim fun Y₁ ex₃ =>
  ex₃.elim fun _ ex₄ => ex₄.elim fun l ex₅ => ex₅.elim fun U₀ ex₆ =>
  ex₆.elim fun U₁ ex₇ => ex₇.elim fun D₀ ex₈ => ex₈.elim fun D₁ ex₉ =>
  ex₉.elim fun D₂ supply' =>
  let choose := test.2.2 r supply'.1 supply'.2.2.1
  let raw := supply'.2.2.2.2
  let sides := raw.2.2.2.2.2
  let tri := sides.2.2.2.2.2.2.2.2.1
  ⟨r,M,l,D₀,D₁,D₂,supply'.1,raw.1,tri,choose.1,
    choose.2 k l c₃ c₄ p₂ p₃ q₂ q₃ e₂ e₃ D₀ D₁ Y₀ Y₁ U₀ U₁
      raw.2.1 raw.2.2.1 sides.1 sides.2.1,
    fun zk _ mw =>
      (tri.first.blocked H trees num bank chart mask pair' ka
        (tri.seed.left.1.trans tri.seed.right.1.symm) zk ki ij ia sides.1 sides.2.1.raw raw.2.1 mw).elim
        fun T' bad =>
      (intersectTests H trees.nats split.tests bad.1).elim fun D' ord' =>
      ⟨T',D',bad.1,bad.2.1,split.strengthen H ki ia ord'.1 (fun s h' => ((ord'.2 s).mp h').1),
        (ord'.2 r).mpr ⟨raw.1,bad.2.1⟩,ord'.2,bad.2.2⟩⟩

end IU4102.Native

set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#check IU4102.Native.avoidSet
#print axioms IU4102.Native.avoidSet
#check IU4102.Native.oppositeNat
#print axioms IU4102.Native.oppositeNat
#check IU4102.Native.slotOpen
#print axioms IU4102.Native.slotOpen
#check IU4102.Native.slotDense
#print axioms IU4102.Native.slotDense
#check IU4102.Native.IndependentChart.excludeSlot
#print axioms IU4102.Native.IndependentChart.excludeSlot
#check IU4102.Native.ThreeTestObstruction.strengthen
#print axioms IU4102.Native.ThreeTestObstruction.strengthen
#check IU4102.Native.SplitTests.strengthen
#print axioms IU4102.Native.SplitTests.strengthen
#check IU4102.Native.OuterPayload.different
#print axioms IU4102.Native.OuterPayload.different
#check IU4102.Native.PreparedSide.originalSplit
#print axioms IU4102.Native.PreparedSide.originalSplit
#check IU4102.Native.DiagramMove.bottomFixed
#print axioms IU4102.Native.DiagramMove.bottomFixed
#check IU4102.Native.AvoidsSlot.excludes
#print axioms IU4102.Native.AvoidsSlot.excludes
#check IU4102.Native.blockedWindow
#print axioms IU4102.Native.blockedWindow
#check IU4102.Native.PostCopy.blocked
#print axioms IU4102.Native.PostCopy.blocked
#check IU4102.Native.Locks.refl
#print axioms IU4102.Native.Locks.refl
#check IU4102.Native.RealTests.serve
#print axioms IU4102.Native.RealTests.serve
#check IU4102.Native.PairedSection.safe
#print axioms IU4102.Native.PairedSection.safe
#check IU4102.Native.StreamProduct.safeSections
#print axioms IU4102.Native.StreamProduct.safeSections
#check IU4102.Native.IndependentChart.lockedRows
#print axioms IU4102.Native.IndependentChart.lockedRows
#check IU4102.Native.PreparedSide.throughSplit
#print axioms IU4102.Native.PreparedSide.throughSplit
#check IU4102.Native.IndependentChart.sectionSchedule
#print axioms IU4102.Native.IndependentChart.sectionSchedule
#check IU4102.Native.PassingSupply.conditioned
#print axioms IU4102.Native.PassingSupply.conditioned
#print IU4102.Native.SafeSection
#print IU4102.Native.Served
#print IU4102.Native.Locks
#print IU4102.Native.BlockedAt
#print IU4102.Native.AvoidsSlot
#print IU4102.Native.DiffersAt
#print IU4102.Native.ReachesThree
