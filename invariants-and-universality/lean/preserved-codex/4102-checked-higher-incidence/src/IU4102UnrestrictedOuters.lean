import IU4102SectionCoverage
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



/-- On a singleton side the extra incidence restriction is empty if
the extra rank is absent, even when local classes occur. -/
theorem PairSide.freeBits
    (side : PairSide w a L W k i j c p q e False local₀)
    (raw : RawAddressData w a D) (noExtra : local₀ → j ∉ a) :
    ClassBits D i c p ∧ ExtraBits D j p q e := by
  constructor
  · rintro m n b ⟨u,mu,nu⟩ _
    rw [side.classes.unique id m n u mu nu]
  rintro m n b ⟨u,mu,nu⟩ _
  by_cases loc : local₀
  · exact iff_of_false (missingLink raw (noExtra loc) m b) (missingLink raw (noExtra loc) n b)
  rw [side.extra.unique (fun h' => loc h'.2) m n u mu nu]

/-- The middle background can be chosen after the two endpoints.
Only agreement of the prefix is required of it. -/
theorem FixedDiagram.freeMiddle (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ka : k ∈ a) (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      False False local₀ local₁ local₂ local₃)
    (left : local₀ → j ∉ a) (right' : local₁ → j ∉ a)
    (dx : D₀ ∈ X) (tx : D₁ ∈ X) (zx : Z ∈ X) (pre : RawBelow D₀ D₁ k)
    (head : RawBelow D₀ Z k) (dj : val B D₀ J) (sp : SimplePrefix E J k) :
    OuterSeed X B E k i j c₃ c₄ p₂ p₃ q₂ q₃ e₂ e₃ D₀ D₁ Z := by
  obtain ⟨J',zj⟩ := total data.family zx
  have read : ReadDiagrams w a L W P A G K M C E Q X B D₀ Z J J' :=
    ⟨data.toFixedBank,hw,ha,lad,tw,dj,zj⟩
  have simple : SimplePrefix E J' k := fun b bk r br =>
    sp b bk r ((read.commonRead H ka head b bk r).mpr br)
  have l := pat.out₀.freeBits ((data.raw D₀).mp dx) left
  have r := pat.out₁.freeBits ((data.raw D₁).mp tx) right'
  exact ⟨dx,tx,zx,head,pre.symm.trans head,l.1,r.1,l.2,r.2,J',zj,simple⟩

/-- The actual endpoint test, as well as an arbitrary additional
test per side, may already be met on the background streams. -/
theorem FixedDiagram.genericBackground (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ad : AD w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (ka : k ∈ a) (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (tests : RealTests w D) (left : RealTests w U₀) (right' : RealTests w U₁)
    (joint : RealTests w U₂) :
    ∃ r x y D₀ D₁ J, val u r x ∧ val v r y ∧ val p₄ r D₀ ∧ val p₅ r D₁ ∧
      Passes w U₀ x ∧ Passes w U₁ y ∧ Passes w U₂ r ∧ Passes w D r ∧
      D₀ ∈ X ∧ D₁ ∈ X ∧ RawBelow D₀ D₁ k ∧ val B D₀ J ∧ SimplePrefix E J k ∧
      CoversBackground w a I z o X k p₄ p₅ D r := by
  obtain ⟨S,off⟩ := offRank H num bank k
  obtain ⟨A,ga,both'⟩ := intersectTests H hw joint tests
  obtain ⟨T,gt,free⟩ := trialTests H hw num
  obtain ⟨P',gp,first⟩ := intersectTests H hw left gt
  have prod := pair'.splice.product
  obtain ⟨r,x,y,rx,ry,px,py,pr,sec⟩ := prod.sectionsWithTests H hw ad S tests gp right' ga
  have gx := (typed prod.fst rx).2
  obtain ⟨D₀,xd⟩ := total chart.fn gx
  have dx := (typed chart.fn xd).2
  obtain ⟨J,dj⟩ := total data.family dx
  obtain ⟨D₁,rt⟩ := total pair'.graphs.2 (typed prod.fst rx).1
  have rd := (pair'.fst r D₀).mpr ⟨x,rx,xd⟩
  have pre := ((pair'.coverage H hw num bank chart mask (ha.1 k ka) D₀ D₁).mp ⟨r,rd,rt⟩).2.2
  obtain ⟨lx,fx⟩ := (first x).mp px
  obtain ⟨pj,pd⟩ := (both' r).mp pr
  have sp := chart.simple H data hw ha lad tw num bank xd ((free x gx).mp fx) dj
  refine ⟨r,x,y,D₀,D₁,J,rx,ry,rd,rt,lx,py,pj,pd,dx,(typed pair'.graphs.2 rt).2,pre,dj,
    fun i ik => sp i (ha.1 k ka i ik),?_⟩
  intro _ _ r₀ r₁ _ _ _ _ _ _ _ _ _ _ _ _ _ ch
  exact pair'.sectionCoverage H hw ad num bank chart off mask ha ka ch rx ry r₀ r₁ sec

end IU4102.Native
