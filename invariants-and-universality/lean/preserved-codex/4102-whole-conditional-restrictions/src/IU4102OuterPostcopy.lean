import IU4102JointOuterRequests
import IU4102NativeFuseFixed
import IU4102NativeCenterPrefix
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W C E Q P A G K M X B F' R Y q O I z o z₀ e N p k i j S' u v g
  c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ p₄ p₅ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ t f D : V}
variable {priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop}

/-- The outer test is chosen before the triple. A passing tape can be
used with any triple of windows whose two outer diagrams agree with its
outputs through the split rank. -/
theorem IndependentChart.outerPostcopy (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ad : AD w)
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (tests : RealTests w D) (miss : MissesThroughout w t f p₄ p₅ D) :
    ∃ G, RealTests w G ∧ ∀ r Y₀ Y₁ D₀ D₁ D₂, maps r w w → Passes w G r →
      val p₄ r Y₀ → val p₅ r Y₁ → RawBelow Y₀ D₀ i → RawBelow Y₁ D₁ i →
      ∀ {l}, TripleWindows w a L W X B E I z o N k i j l c₀ c₁ c₃ c₄
        p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ →
      ∃ D₀' D₁' D₂', TripleCore w a L W X B E I z o N k i j c₀ c₁ c₃ c₄
        p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀' D₁' D₂' ∧
        MeetsByIndex w a L W p₄ p₅ D D₀' D₁' ∧
        ThroughRows k i j D₀ D₀' ∧ ThroughRows k i j D₁ D₁' ∧ RawAfter a D₂ D₂' k := by
  have hw := trees.nats
  have ka := trees.height.1 _ ia _ (succMem ki)
  have prod := pair'.splice.product
  obtain ⟨R',tail'⟩ := outsideRows H w I z o N k i j
  obtain ⟨_,gfree,freeChar⟩ := trialTests H hw num
  obtain ⟨_,fFree,fRead⟩ := doubleTests H hw gfree prod.openProjection prod.swap.openProjection
  obtain ⟨_,tf,dRead⟩ := intersectTests H hw tests fFree
  obtain ⟨_,_,_,sect⟩ := prod.tailTest H hw ad tf R'
  obtain ⟨_,gp,patch⟩ := prod.patchTests H hw ad num sect.tests
  obtain ⟨T,gm,read⟩ := intersectTests H hw tests gp
  have miss' : MissesThroughout w t f p₄ p₅ T := fun x gx px => miss x gx ((read _).mp px).1
  obtain ⟨G',gG,choose⟩ := prod.payloadSectionsAtFixedLower H trees num bank ka ad gm
  refine ⟨G',gG,?_⟩
  intro r Y₀ Y₁ D₀ D₁ D₂ gr pg ry rz left right l tri
  have start := pair'.physicalStartAtSplit H trees num bank chart mask ki ia ry rz left right
  have choices := (choose r gr pg).candidates H trees num bank chart mask pair' ki ia ad
    gm miss' ry rz left right
  have pre : RawBelow D₀ D₁ k := fun h hk v =>
    (tri.seed.left.1 h hk v).trans (tri.seed.right.1 h hk v).symm
  have step := RelativeCandidates.relativeSections H trees zz tr ki ij ia num bank chart mask pair'
    tail' tri.first tri.second sect patch gp (fun x px => ((read x).mp px).2) choices start pre
  obtain ⟨_,_,_,_,_,gr',pass,rl,rm,fl,fm,fix₀,fix₁⟩ := step.fuseFixed H trees num bank chart pair'
    ((chart.space _).mp tri.seed.in₀) ((chart.space _).mp tri.seed.in₁) ad ka mask pre
  obtain ⟨D₀',D₁',s,_,_,rd,rt,common,one,two,outer,sx,xx,sf,fresh⟩ :=
    sect.transportToCommonPrefix H trees num bank chart mask pair' ka ki ij tail'
      gr' pass rl rm fl fm fix₀ fix₁
  obtain ⟨_,sy⟩ := total prod.snd (typed prod.fst sx).1
  have free := (freeChar _ (typed prod.fst sx).2).mp ((fRead _ _ _ sx sy ((dRead s).mp sf).2).1)
  have core : TripleCore w a L W X B E I z o N k i j c₀ c₁ c₃ c₄
      p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ :=
    ⟨tri.seed,tri.bothSides,tri.firstMiddle,tri.secondMiddle⟩
  obtain ⟨D₂',out,after⟩ :=
    core.moveCenterToCommonPrefix H trees data lad tw num bank chart mask pair' ki ij ia pat
      rd rt one two common xx free fresh
  obtain ⟨s',u',v',sg,sp,su,sv,s₀,s₁⟩ := outer
  exact ⟨D₀',D₁',D₂',out,⟨s',u',v',sg,((dRead _).mp sp).1,su,sv,s₀,s₁⟩,one,two,after⟩

#print axioms IndependentChart.outerPostcopy
end IU4102.Native
