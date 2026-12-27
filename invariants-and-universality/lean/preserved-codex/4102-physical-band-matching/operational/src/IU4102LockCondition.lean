import IU4102LockClash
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



set_option maxHeartbeats 1500000 in
theorem PassingSupply.traceClash (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a)
    (ki : succ k i) (ia : i ∈ a)
    (zk : void k) (ij : succ i j) (ad : AD w)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (testsS : RealTests w S) (character : ∀ x, maps x w w → (Passes w S x ↔ FreeColumns w I z o x))
    (side : PairSide w a L W k i j c₃ p₂ q₂ e₂ True local₂)
    (split : SplitTests w a L W X O R B E I z o θ F₀ t T S k p₄ p₅ f D) (supply : PassingSupply w a L W X O R B E I z o N θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D p True priv₁) :
    ∃ T₀ D' M r l D₀ D₁ D₂ s, TraceTests w I z o i c₃ p₄ T₀ ∧ SplitTests w a L W X O R B E I z o θ F₀ t T S k p₄ p₅ f D' ∧
      (∀ x, Passes w D' x ↔ Passes w D x ∧ Passes w T₀ x) ∧
      maps r w w ∧ Passes w D' r ∧ SafeSection w u v M D' r ∧ TripleWindows w a L W X B E I z o N k i j l c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ ∧
      PartTrials w a L W k i D₀ (fun m => ¬ Incident c₃ m) ∧ maps s w w ∧ Locks u v M r s ∧ val p₄ s D₀ ∧ val p₅ s D₁ ∧
      SectionClash w a L W I z o N k u v M r p₄ p₅ D₀ D₁ T₀ D' s := by
  have hw := trees.nats
  obtain ⟨T₀,tests,read⟩ := traceTests H trees num bank chart pair' ka ki ia ad side.common
  obtain ⟨D',gd,join⟩ := intersectTests H hw split.tests tests
  obtain ⟨M,A,ga,head',choose⟩ := pair'.sectionSchedule H trees ad num bank chart ia ij gd
  have prod := pair'.splice.product
  obtain ⟨R',gr',cols⟩ := doubleTests H hw testsS prod.openProjection prod.swap.openProjection
  obtain ⟨J,gj,jread⟩ := threeTests H hw ga gd gr'
  refine (supply J A gj ga).elim fun r ex₀ =>
    ex₀.elim fun _ ex₁ => ex₁.elim fun Y₀ ex₂ => ex₂.elim fun Y₁ ex₃ =>
    ex₃.elim fun _ ex₄ => ex₄.elim fun l ex₅ => ex₅.elim fun U₀ ex₆ =>
    ex₆.elim fun U₁ ex₇ => ex₇.elim fun D₀ ex₈ => ex₈.elim fun D₁ ex₉ =>
    ex₉.elim fun D₂ supplied => ?_
  let raw := supplied.2.2.2.2
  let sides := raw.2.2.2.2.2
  let tri := sides.2.2.2.2.2.2.2.2.1
  have left := sides.1.throughSplit H trees.height ij ia
  have right' := sides.2.1.throughSplit H trees.height ij ia
  obtain ⟨pa,pd,pt⟩ := (jread r).mp supplied.2.2.1
  obtain ⟨safe,below⟩ := choose r supplied.1 pa
  obtain ⟨x,rx,xd⟩ := (pair'.fst _ _).mp raw.2.1
  obtain ⟨y,ryt⟩ := total prod.snd supplied.1
  have free := (character _ (typed prod.fst rx).2).mp (cols r x y rx ryt pt).1
  have rigid := (chart.rigid H hw num bank ka xd free zk).agree left ki
  obtain ⟨s,gs,locks,sd,st⟩ := pair'.startLocked H trees num bank chart mask head' zk ia
    raw.2.1 raw.2.2.1 ((chart.space _).mpr sides.1.raw) ((chart.space _).mpr sides.2.1.raw)
    left right'
  have tests' : TraceTests w I z o i c₃ p₄ T₀ := ⟨tests,read⟩
  have blocked := tests'.obstruction H trees num bank chart pair' ka ki ia zk side.classes rigid sides.1.bits locks sd st
    (by
      intro t Y lock ty'
      obtain ⟨Z,tz⟩ := total pair'.graphs.2 (typed pair'.graphs.1 ty').1
      exact (below k l c₃ c₄ p₂ p₃ q₂ q₃ e₂ e₃ D₀ D₁ Y₀ Y₁ U₀ U₁
        raw.2.1 raw.2.2.1 sides.1 sides.2.1 t Y Z lock ty' tz).1)
  exact ⟨T₀,D',M,r,l,D₀,D₁,D₂,s,tests',split.strengthen H ki ia gd
    (fun s h' => ((join s).mp h').1),join,supplied.1,pd,safe,tri,sides.2.2.2.2.2.2.1 trivial,
    gs,locks,sd,st,blocked.clash H hw gs safe tests (fun s h' => ((join s).mp h').2)⟩


end IU4102.Native
