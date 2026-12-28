import IU4102OuterSections
import IU4102ResidualLower
import IU4102NativeDenseSplit
import IU4102FinalSplit
import IU4102OrbitWindows
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W P A G K M C E Q X B F' R Y O I z o e N q p k i j u v S' g D
  c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ p₄ p₅ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
  V₀ V₁ V₂ V₃ U₀ U₁ : V}
variable {priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop}

set_option maxHeartbeats 1600000 in
/-- At the last split the three tests can be passed on the very same
three diagrams. Choose the split labels first, then choose a single
generic lower prefix for the two typed sections and the outer section. -/
theorem IndependentChart.lastReachDirect (H : ZF V) (trees : AddressTrees w a L W)
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ad : AD w)
    (ki : succ k i) (ij : succ i j) (top : succ k a)
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (left : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (right' : OpenTypedChart w a I z o N X k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃)
    (tzero : RealTests w U₀) (tone : RealTests w U₁) (tests : RealTests w D) :
    ∃ D₀ D₁ D₂,
      TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂ ∧
      JointSplit X R B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂ priv₀ priv₁ ∧
      ∃ r s t, Passes w U₀ r ∧ Passes w U₁ s ∧ Passes w D t ∧
        val V₀ r D₀ ∧ val V₁ r D₂ ∧ val V₂ s D₁ ∧ val V₃ s D₂ ∧ val p₄ t D₀ ∧ val p₅ t D₁ := by
  have hw := trees.nats
  have ha := trees.height
  have ka := succMem top
  have prod := pair'.splice.product
  obtain ⟨B₀,seed⟩ := data.initialTriple H hw ha lad tw ka ki ij pat
  obtain ⟨f,g₀,g₁,h₀,h₁,u₀,u₁,u₂,ch⟩ := pat.charts H data hw num ad seed
  have labels := ch.labels
  have col := labels.colours
  obtain ⟨L',gl,lift₀⟩ := left.fullSectionsAtSplit H hw num bank ad chart ka prod ki ij
    pat.mid₀.common labels.left col.first col.i₀ col.sep₀₁ tzero
  obtain ⟨R',gr,lift₁⟩ := right'.fullSectionsAtSplit H hw num bank ad chart ka prod ki ij
    pat.mid₁.common labels.right col.first col.i₀ col.sep₀₂ tone
  obtain ⟨F,tf,trial⟩ := trialTests H hw num
  obtain ⟨T,tt,passT⟩ := threeTests H hw gl gr tf
  obtain ⟨A',ta,get⟩ := pair'.outerSections H hw ha ad num bank chart mask ka tests
  obtain ⟨C',tc,rich⟩ := pair'.splice.richOver H hw ad ta
  obtain ⟨x,gx,px⟩ := passRealTests H hw ad tc
  obtain ⟨d,dw,_⟩ := hw.1.1
  obtain ⟨r,l,y,b,rl,ry,_,pa,gb,pb,_,al,ar⟩ :=
    (rich x gx px).simultaneous H hw num bank ad prod labels.left.labels labels.left.inject
      labels.right.labels labels.right.inject labels.disjoint tt gx dw mask
  obtain ⟨bl,br,bf⟩ := (passT b).mp pb
  obtain ⟨X₀,b₀⟩ := total ch.left.chart gb
  obtain ⟨X₁,b₁⟩ := total ch.right.chart gb
  obtain ⟨X₂,b₂⟩ := total ch.mid.chart gb
  have read₀ := ch.left.produces ka b₀
  have read₁ := ch.right.produces ka b₁
  have read₂ := ch.mid.produces ka b₂
  have in₀ := (typed ch.left.chart b₀).2
  have in₁ := (typed ch.right.chart b₁).2
  have in₂ := (typed ch.mid.chart b₂).2
  have first := (lift₀ b gb bl).denseAtSplit H hw num chart left ka
    labels.left.labels col.first in₀ in₂ gb read₀ read₂
  have second := (lift₁ b gb br).denseAtSplit H hw num chart right' ka
    labels.right.labels col.first in₁ in₂ gb read₁ read₂
  have lp := ch.left.typedPair H ka ki ij ch.mid pat.parts.left labels.left seed.left b₀ b₂
  have rp := ch.right.typedPair H ka ki ij ch.mid pat.parts.right labels.right seed.right b₁ b₂
  obtain ⟨H₀,ta₀,lo₀⟩ := first.residualLower H hw ha ad num bank prod chart left ka ki ij
    in₀ in₂ lp tzero
  obtain ⟨H₁,ta₁,lo₁⟩ := second.residualLower H hw ha ad num bank prod chart right' ka ki ij
    in₁ in₂ rp tone
  obtain ⟨D₀,ld⟩ := total chart.fn (typed prod.fst rl).2
  obtain ⟨D₁,yt⟩ := total chart.fn (typed prod.snd ry).2
  obtain ⟨rd,ev⟩ := pair'.evaluate H hw num bank chart mask (ha.1 k ka) rl ry ld yt
  obtain ⟨D₁',rt⟩ := total pair'.graphs.2 (typed prod.fst rl).1
  have oldtail := (ev D₁' rt).2 k ka (noSelfMem H k)
  have dx₀ := al.atRank H hw num bank chart ch.left ka ld b₀
  have dx₁ := ar.atRank H hw num bank chart ch.right ka yt b₁
  obtain ⟨_,S,ts,replace⟩ := get _ _ _ pa rd rt
  obtain ⟨G',tg,combine⟩ := threeTests H hw ta₀ ta₁ ts
  obtain ⟨P',tp,both'⟩ := intersectTests H hw tg tf
  obtain ⟨a',ga,ok⟩ := passRealTests H hw ad tp
  obtain ⟨pg,pf⟩ := (both' _).mp ok
  obtain ⟨p₀',p₁',ps⟩ := (combine _).mp pg
  obtain ⟨Z,az⟩ := total chart.fn ga
  obtain ⟨s₀,Y₀,Y₂,_,ps₀,y₀,y₂,l₀,l₂,d₀,d₂⟩ := lo₀ _ _ az p₀'
  obtain ⟨s₁,Y₁,Y₃,_,ps₁,y₁,y₃,l₁,l₃,d₁,d₃⟩ := lo₁ _ _ az p₁'
  obtain ⟨s,T₀,T₁,pass,st₀,st₁,lt₀,lt₁,out₀,out₁⟩ := replace _ _ az ps
  obtain ⟨yx₀,yx₂,one⟩ := (left.exactRange Y₀ Y₂).mp ⟨s₀,y₀,y₂⟩
  obtain ⟨yx₁,yx₃,two⟩ := (right'.exactRange Y₁ Y₃).mp ⟨s₁,y₁,y₃⟩
  have eq₂ := lastRankEq H top ((chart.space _).mp yx₂) ((chart.space _).mp yx₃)
    (l₂.symm.trans l₃) (fun h => (d₂ h).symm.trans (d₃ h))
  subst Y₃
  have eq₀ := lastRankEq H top ((chart.space _).mp yx₀)
    ((chart.space _).mp (typed pair'.graphs.1 st₀).2) (l₀.symm.trans lt₀)
    (fun h => ((dx₀ h).trans (d₀ h)).symm.trans (out₀ _ ka (noSelfMem H k) h))
  have eq₁ := lastRankEq H top ((chart.space _).mp yx₁)
    ((chart.space _).mp (typed pair'.graphs.2 st₁).2) (l₁.symm.trans lt₁)
    (fun h => ((dx₁ h).trans (d₁ h)).symm.trans ((oldtail h).trans (out₁ _ ka (noSelfMem H k) h)))
  subst T₀ T₁
  obtain ⟨J,azj⟩ := total data.family (typed chart.fn az).2
  obtain ⟨J₂,yj⟩ := total data.family yx₂
  have simple := chart.simple H data hw ha lad tw num bank az ((trial _ ga).mp pf) azj
  have dgm : ReadDiagrams w a L W P A G K M C E Q X B Z Y₂ J J₂ :=
    ⟨data.toFixedBank,hw,ha,lad,tw,azj,yj⟩
  have new : TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ Y₀ Y₁ Y₂ :=
    ⟨yx₀,yx₁,yx₂,one,two,J₂,yj,fun n nk h nh =>
      simple n (ha.1 _ ka _ nk) h ((dgm.commonRead H ka l₂ n nk h).mpr nh)⟩
  obtain ⟨v₀,cx⟩ := splitChart H hw num data.raw yx₀ k labels.left.labels
  obtain ⟨v₁,cy⟩ := splitChart H hw num data.raw yx₁ k labels.right.labels
  obtain ⟨v₂,cz⟩ := splitChart H hw num data.raw yx₂ k col.first
  have ch' : ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ Y₀ Y₁ Y₂ f g₀ g₁ h₀ h₁ v₀ v₁ v₂ :=
    ⟨labels,cx,cy,cz⟩
  have by₀ := cx.capture H ka data.raw gb (fun _ _ _ ⟨m,mb,mv⟩ => read₀.transfer d₀ m _ _ mb mv)
  have by₁ := cy.capture H ka data.raw gb (fun _ _ _ ⟨m,mb,mv⟩ => read₁.transfer d₁ m _ _ mb mv)
  have by₂ := cz.capture H ka data.raw gb (fun _ _ _ ⟨m,mb,mv⟩ => read₂.transfer d₂ m _ _ mb mv)
  exact ⟨Y₀,Y₁,Y₂,new,ch'.compare H data hw ha lad tw num ka ki ij pat new by₀ by₁ by₂
    ((trial b gb).mp bf),s₀,s₁,s,ps₀,ps₁,pass,y₀,y₂,y₁,y₃,st₀,st₁⟩

#print axioms IndependentChart.lastReachDirect

theorem IndependentChart.lastReach (H : ZF V) (trees : AddressTrees w a L W)
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ad : AD w)
    (ki : succ k i) (ij : succ i j) (top : succ k a)
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (left : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (right' : OpenTypedChart w a I z o N X k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃)
    (tzero : RealTests w U₀) (tone : RealTests w U₁) (tests : RealTests w D) :
    ∃ D₀ D₁ D₂, ReachesThree w a L W V₀ V₁ V₂ V₃ p₄ p₅ U₀ U₁ D D₀ D₁ D₂ := by
  obtain ⟨D₀,D₁,D₂,seed,_,r,s,t,pr,ps,pt,rx,rz,sy,sz,tx,ty⟩ :=
    pair'.lastReachDirect H trees data lad tw num bank chart mask ad ki ij top pat left right'
      tzero tone tests
  have a₀ := Reindexed.refl H trees ((data.raw _).mp seed.in₀)
  have a₁ := Reindexed.refl H trees ((data.raw _).mp seed.in₁)
  have a₂ := Reindexed.refl H trees ((data.raw _).mp seed.in₂)
  exact ⟨D₀,D₁,D₂,
    ⟨r,D₀,D₂,(typed left.graphs.1 rx).1,pr,rx,rz,a₀,a₂⟩,
    ⟨s,D₁,D₂,(typed right'.graphs.1 sy).1,ps,sy,sz,a₁,a₂⟩,
    t,D₀,D₁,(typed pair'.graphs.1 tx).1,pt,tx,ty,a₀,a₁⟩

#print axioms IndependentChart.lastReach
end IU4102.Native
