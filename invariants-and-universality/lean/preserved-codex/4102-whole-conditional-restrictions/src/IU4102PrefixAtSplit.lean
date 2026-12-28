import IU4102PrefixBase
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
set_option maxHeartbeats 1800000 in
theorem PassingSupply.prefixBaseAtSplit (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O) (lad : ladder w a L) (tw : tower w a L C E Q) (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ad : AD w)
    (supply : PassingSupply w a L W X O R B E I z o N θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D p priv₀ priv₁) (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃) (left : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (right' : OpenTypedChart w a I z o N X k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃)
    (tests : RealTests w D) (miss : MissesThroughout w t f p₄ p₅ D)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x Z, val t x Z → rawClass X R a x Z)
    (ls : MapList X R a θ F₀)
    (all' : UniformSplices w a I z o N p u v t F₀ J U D')
    (A' : V) (ta : RealTests w A') :
    ∃ D'', RealTests w D'' ∧
      (∀ r, Passes w D'' r ↔ Passes w D r ∧ Passes w D' r ∧ Passes w A' r) ∧
      PrefixVectorBase w a L W I z o N X B E k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ V₀ V₁ V₂ V₃ D'' F₀ t J U := by
  obtain ⟨D'',td,read⟩ := threeTests H trees.nats tests all'.1 ta
  have hw := trees.nats
  have ha := trees.height
  have ka := ha.1 i ia k (succMem ki)
  have prod := pair'.splice.product
  obtain ⟨E',te,mobile⟩ := pair'.mobileTriple H trees data lad tw num bank chart mask ad ki ij ia pat td
  obtain ⟨Dplus,tp,step⟩ := intersectTests H hw td te
  have strengthen : ∀ r, Passes w Dplus r → Passes w D r :=
    fun r pr => ((read r).mp ((step r).mp pr).1).1
  have mm : MissesThroughout w t f p₄ p₅ Dplus :=
    fun r gr pr => miss r gr (strengthen _ pr)
  have allSupply := supply.strengthened H trees num bank chart pair' ad ki ij ia tp mm strengthen
  refine ⟨D'',td,read,?_⟩
  intro U₀ U₁ tzero tone
  obtain ⟨f₂,g₀,g₁,h₀,h₁,labels⟩ := pat.tripleLabels H hw ad
  have col := labels.colours
  obtain ⟨L',gl,lift₀⟩ := left.fullSectionsAtSplit H hw num bank ad chart ka prod ki ij
    pat.mid₀.common labels.left col.first col.i₀ col.sep₀₁ tzero
  obtain ⟨R',gr,lift₁⟩ := right'.fullSectionsAtSplit H hw num bank ad chart ka prod ki ij
    pat.mid₁.common labels.right col.first col.i₀ col.sep₀₂ tone
  obtain ⟨A,ga,readA⟩ := intersectTests H hw gl gr
  obtain ⟨D₀,D₁,D₂,x,core,outer,reserve,gx,pa,hd,ht,hm⟩ :=
    allSupply.jointBaseAtSplit H trees zz tr data lad tw ki ij ia num bank chart mask pair' ad pat labels
      tp mm ga
  have seed := core.seed
  have first := (lift₀ x gx ((readA _).mp pa).1).denseAtSplit H hw num chart left ka
    labels.left.labels col.first seed.in₀ seed.in₂ gx hd hm
  have second := (lift₁ x gx ((readA _).mp pa).2).denseAtSplit H hw num chart right' ka
    labels.right.labels col.first seed.in₁ seed.in₂ gx ht hm
  obtain ⟨H₀,ta₀,lo₀⟩ := first.residualLower H hw ha ad num bank prod chart left ka ki ij
    seed.in₀ seed.in₂ seed.left tzero
  obtain ⟨H₁,ta₁,lo₁⟩ := second.residualLower H hw ha ad num bank prod chart right' ka ki ij
    seed.in₁ seed.in₂ seed.right tone
  obtain ⟨A'',ta'',passes⟩ := intersectTests H hw ta₀ ta₁
  obtain ⟨r,Y₀,Y₁,gg,ok,ry,rz,my,mz⟩ := outer
  obtain ⟨l,Z,X₀,X₁,X₂,pl,lz,new,moved,b₀,b₁,b₂,s₀,s₁,s₂⟩ :=
    mobile _ _ _ core ⟨r,Y₀,Y₁,gg,((step _).mp ok).2,ry,rz,my,mz⟩ _ ta''
  obtain ⟨q,R₀,R₂,gq,pq,q₀,q₂,l₀,l₂,d₀,d₂⟩ := lo₀ _ _ lz ((passes _).mp pl).1
  obtain ⟨s,T₁,T₃,gs,ps,v₁,v₃,l₁,l₃,d₁,d₃⟩ := lo₁ _ _ lz ((passes _).mp pl).2
  have keep := reserve.after H hw ha ka ki ia s₂
  have mat := new.matrices H trees zz tr num bank chart prod ad ki ij ia pat left right' keep
  refine ⟨X₀,X₁,X₂,new,moved,?_,first.shift H ka s₀ s₂,second.shift H ka s₁ s₂,keep,
    ⟨q,s,R₀,T₁,R₂,T₃,gq,gs,pq,ps,q₀,q₂,v₁,v₃,
      extendAtSplit H ka ki b₀ l₀ s₀ d₀,extendAtSplit H ka ki b₁ l₁ s₁ d₁,
      extendAtSplit H ka ki b₂ l₂ s₂ d₂,extendAtSplit H ka ki b₂ l₃ s₂ d₃⟩,
    mat,fun _ _ l' r' => ⟨(mat _ _ l' r').2.2.1,(mat _ _ l' r').2.2.2,moved⟩⟩
  apply all'.onTriple H trees data lad tw gt rt ls ka mask pair'
  obtain ⟨t',Y',Z',g',ok',ty,tz,my',mz'⟩ := moved
  exact ⟨t',Y',Z',g',((read _).mp ok').2.1,ty,tz,my',mz'⟩

#print axioms PassingSupply.prefixBaseAtSplit
end IU4102.Native
