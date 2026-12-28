import IU4102WiredCore
import IU4102MobileTriple
import IU4102TwoTriangleTails
import IU4102LastReach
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

set_option maxHeartbeats 4400000 in
theorem DualPattern.reachBeforeLast (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (ki : succ k i) (ij : succ i j) (jl : succ j l) (ia : i ∈ a)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ad : AD w)
    (pat : DualPattern w a L W k i j
      c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ priv₀ priv₁ local₀ local₁ local₂ local₃)
    (left : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (right' : OpenTypedChart w a I z o N X k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃)
    (tests : RealTests w D) (miss : MissesThroughout w t f p₄ p₅ D)
    (tzero : RealTests w U₀) (tone : RealTests w U₁) (extra : RealTests w U₂) :
    ∃ D₀ D₁ D₂, ReachesThree w a L W V₀ V₁ V₂ V₃ p₄ p₅ U₀ U₁ U₂ D₀ D₁ D₂ := by
  have hw := trees.nats
  have ha := trees.height
  have ka := ha.1 _ ia _ (succMem ki)
  have prod := pair'.splice.product
  obtain ⟨G₀,G₁,G₂,gg₀,gg₁,gg₂,finish⟩ := twoPrepareTriangle H trees num bank chart ad mask pair'
    ka ki ij jl left right' (pat.mid₀.extra.unique (fun e => e.1 trivial))
    (pat.mid₁.extra.unique (fun e => e.1 trivial)) tzero tone extra
  obtain ⟨E',te,mobile⟩ := pair'.mobileTriple H trees data lad tw num bank chart mask ad ki ij ia pat gg₂
  obtain ⟨Dplus,tp,step⟩ := intersectTests H hw tests te
  have mm : MissesThroughout w t f p₄ p₅ Dplus :=
    fun r gr pr => miss r gr ((step r).mp pr).1
  obtain ⟨f₂,g₀,g₁,h₀,h₁,labels⟩ := pat.tripleLabels H hw ad
  have col := labels.colours
  obtain ⟨r₀,rp₀⟩ := pat.out₀.classes.representatives H ad trees
  obtain ⟨r₁,rp₁⟩ := pat.out₁.classes.representatives H ad trees
  obtain ⟨t₀,tp₀⟩ := pat.out₀.extra.representatives H ad trees
  obtain ⟨t₁,tp₁⟩ := pat.out₁.extra.representatives H ad trees
  obtain ⟨f₀,fi₀,desc₀⟩ := rp₀.shared H pat.out₀.sharedClasses
  obtain ⟨f₁,fi₁,desc₁⟩ := rp₁.shared H pat.out₁.sharedClasses
  obtain ⟨P₀,pp₀,go₀⟩ := left.freeTests H trees zz tr num bank chart prod ad ki ij jl ia
    pat.out₀ pat.mid₀ col.first col.i₀ labels.left col.sep₀₁ rp₀ tp₀ fi₀ desc₀ gg₀
  obtain ⟨P₁,pp₁,go₁⟩ := right'.freeTests H trees zz tr num bank chart prod ad ki ij jl ia
    pat.out₁ pat.mid₁ col.first col.i₀ labels.right col.sep₀₂ rp₁ tp₁ fi₁ desc₁ gg₁
  obtain ⟨x,y₀,y₁,y₂,Z₀,Z₁,Z₂,s₀,s₁,b₀,b₁,D₀,D₁,D₂,yz₀,yz₁,yz₂,sx₀,sb₀,by₀,bt₀,ps₀,
    sx₁,sb₁,by₁,bt₁,ps₁,core,outer,keep,read,face₀,face₁⟩ :=
    pat.wiredCore H trees zz tr data lad tw ki ij jl ia num bank chart mask pair' ad
      labels rp₀ tp₀ fi₀ desc₀ rp₁ tp₁ fi₁ desc₁ tp mm pp₀ pp₁
  obtain ⟨H₀,th₀,match₀⟩ := go₀ _ _ _ _ _ _ _ sx₀ sb₀ by₀ bt₀ yz₀ yz₂ ps₀
  obtain ⟨H₁,th₁,match₁⟩ := go₁ _ _ _ _ _ _ _ sx₁ sb₁ by₁ bt₁ yz₁ yz₂ ps₁
  obtain ⟨A',ta,both⟩ := intersectTests H hw th₀ th₁
  obtain ⟨r,Y₀,Y₁,gg,ok,ry,rz,my,mz⟩ := outer
  obtain ⟨d,Z,X₀,X₁,X₂,pl,lz,new,moved,pre₀,pre₁,_,post₀,post₁,post₂⟩ :=
    mobile _ _ _ core ⟨r,Y₀,Y₁,gg,((step _).mp ok).2,ry,rz,my,mz⟩ _ ta
  have same₀ := post₀.throughRows H ki ij ((data.raw _).mp core.seed.in₀) ((data.raw _).mp new.seed.in₀)
  have same₁ := post₁.throughRows H ki ij ((data.raw _).mp core.seed.in₁) ((data.raw _).mp new.seed.in₁)
  have one := face₀.move H ki ia same₀ post₂
  have two := face₁.move H ki ia same₁ post₂
  have keep' := keep.after H hw ha ka ki ia post₂
  have mid := read.after H ka post₂
  have hit₀ := match₀ _ _ _ _ lz ((both _).mp pl).1 pre₀ one.free one.mask one.read mid
    new.seed.in₀ new.seed.in₂ new.seed.left _ _ _ _ _ pat.parts.away₀ keep' new.bothSides.1
  have hit₁ := match₁ _ _ _ _ lz ((both _).mp pl).2 pre₁ two.free two.mask two.read mid
    new.seed.in₁ new.seed.in₂ new.seed.right _ _ _ _ _ pat.parts.away₁ keep' new.bothSides.2
  obtain ⟨s,U,V',_,ps,su,sv,a₀,a₁⟩ := moved
  obtain ⟨B₀,B₁,B₂,_,_,_,reach⟩ := finish X₀ X₁ X₂ hit₀ hit₁
    ⟨s,U,V',U,V',ps,su,sv,a₀,a₁,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  exact ⟨B₀,B₁,B₂,reach⟩

#print axioms DualPattern.reachBeforeLast
end IU4102.Native
