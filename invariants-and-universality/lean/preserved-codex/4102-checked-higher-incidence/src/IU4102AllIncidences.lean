import IU4102ExtraClasses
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



theorem StreamProduct.openProjection (prod : StreamProduct w u v) : OpenParam w u := by
  refine ⟨prod.fst,?_,?_⟩
  · intro r x k rx kw
    obtain ⟨y,ry⟩ := total prod.snd (typed prod.fst rx).1
    refine ⟨k,kw,?_⟩
    intro s l sl eq
    obtain ⟨m,sm⟩ := total prod.snd (typed prod.fst sl).1
    exact ((prod.prefixEq r s x y l m k rx ry sl sm kw).mp eq).1
  intro r x k rx kw
  obtain ⟨y,ry⟩ := total prod.snd (typed prod.fst rx).1
  refine ⟨k,kw,?_⟩
  intro l gl eq
  obtain ⟨s,sl,sy⟩ := prod.pair l y gl (typed prod.snd ry).2
  exact ⟨s,sl,(prod.prefixEq r s x y l y k rx ry sl sy kw).mpr ⟨eq,SameWord.refl y k⟩⟩

/-- D is met before installing endpoint class constraints. This result
does not identify the new endpoints with those old endpoint orbits. -/
def AllIncidences (w a L W X O R B E I z o θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
    p₄ p₅ f D p : V) (priv₀ priv₁ : Prop) : Prop :=
  ∀ U₀ U₁, RealTests w U₀ → RealTests w U₁ →
    ∃ r b Y₀ Y₁ Z l A G D₀ D₁ D₂, maps r w w ∧ maps b w w ∧ Passes w U₀ r ∧ Passes w U₁ b ∧
      Passes w D r ∧ val p₄ r Y₀ ∧ val p₅ r Y₁ ∧ (∃ Y, val p b Y ∧ RawAfter a Y Z k) ∧
      succ j l ∧ PreparedSide w a L W k i j l c₃ p₂ q₂ e₂ Y₀ A D₀ ∧
      PreparedSide w a L W k i j l c₄ p₃ q₃ e₃ Y₁ G D₁ ∧
      MiddleRealization w a k c₂ D₀ D₁ Z i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D₂ ∧
      TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂ ∧
      BothExtensions w a L W i j c₀ c₁ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D₂ ∧
      ∃ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂ m₀ m₁ m₂,
      ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂ ∧
      ThreeTestObstruction w a L W X O R B E I z o k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      D₀ D₁ D₂ θ F₀ t T u₀ u₁ u₂ S p₄ p₅ m₀ m₁ m₂ f D priv₀ priv₁ ∧
      ∀ x y, val u₂ x y → BothExtensions w a L W i j c₀ c₁ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ y

theorem FixedDiagram.allIncidences (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ad : AD w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (comp : PatternComparison w a L W X O R B E I z o θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (split : SplitTests w a L W X O R B E I z o θ F₀ t T S k p₄ p₅ f D) :
    AllIncidences w a L W X O R B E I z o θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D p priv₀ priv₁ := by
  intro U₀ U₁ joint back
  have pat := comp.pattern
  have trees : AddressTrees w a L W := ⟨hw,ha,lad,data.spaced,data.words⟩
  obtain ⟨l,jl⟩ := adjunction H j j
  obtain ⟨L',gl,run₀⟩ := pat.out₀.prepared H ad num trees bank chart ki ij jl ia
  obtain ⟨R',gr,run₁⟩ := pat.out₁.prepared H ad num trees bank chart ki ij jl ia
  obtain ⟨T',gt,get⟩ := intersectTests H hw gl gr
  have prod := pair'.splice.product
  obtain ⟨P',gp,passes⟩ := doubleTests H hw gt prod.openProjection prod.swap.openProjection
  obtain ⟨J',gj,read⟩ := intersectTests H hw joint gp
  obtain ⟨r,x,y,Y₀,Y₁,J,b,Z,rx,ry,rd,rr,pr,pd,gb,pb,dx,tx,zx,pre,head,dj,sp,_,_,grid,_,tail'⟩ :=
    data.incidentBackground H hw ha lad tw ad num bank chart mask pair' ka ki ij ia pat split.tests gj back
  obtain ⟨pu,pt⟩ := (read r).mp pr
  obtain ⟨px,py⟩ := passes r x y rx ry pt
  obtain ⟨x',rx',xd⟩ := (pair'.fst r Y₀).mp rd
  cases unique prod.fst rx rx'
  obtain ⟨Y,yy⟩ := total chart.fn (typed prod.snd ry).2
  have post := ((pair'.evaluate H hw num bank chart mask (ha.1 k ka) rx ry xd yy).2 Y₁ rr).2
  obtain ⟨A',D₀,left⟩ := run₀ x Y₀ Y₀ xd ((get x).mp px).1 dx (fun _ _ _ _ => Iff.rfl)
  obtain ⟨G',D₁,right'⟩ := run₁ y Y Y₁ yy ((get y).mp py).2 tx post
  obtain ⟨K',zk⟩ := total data.family zx
  have pairRead : ReadDiagrams w a L W P A G K M C E Q X B Y₀ Z J K' :=
    ⟨data.toFixedBank,hw,ha,lad,tw,dj,zk⟩
  have simple : SimplePrefix E K' k := fun r rk t' rt =>
    sp r rk t' ((pairRead.commonRead H ka head r rk t').mpr rt)
  have ends : OuterSeed X B E k i j c₃ c₄ p₂ p₃ q₂ q₃ e₂ e₃ D₀ D₁ Z :=
    ⟨(data.raw D₀).mpr left.raw,(data.raw D₁).mpr right'.raw,zx,left.pre.symm.trans head,
      right'.pre.symm.trans (pre.symm.trans head),left.bits,right'.bits,left.extra,right'.extra,K',zk,simple⟩
  obtain ⟨D₂,mid,seed⟩ := comp.extend D₀ D₁ Z ends
  have ext' := mid.extensionsFrom H hw ha ia ki ij pat seed left.trials right'.trials left.lower right'.lower grid
  obtain ⟨f₀,g₀,g₁,h₀,h₁,u₀,u₁,u₂,m₀,m₁,m₂,ch,obs⟩ :=
    split.everySeed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ comp D₀ D₁ D₂ seed
  exact ⟨r,b,Y₀,Y₁,Z,l,A',G',D₀,D₁,D₂,(typed prod.fst rx).1,gb,pu,pb,pd,rd,rr,tail',jl,left,right',
    mid,seed,ext',f₀,g₀,g₁,h₀,h₁,u₀,u₁,u₂,m₀,m₁,m₂,ch,obs,fun _ _ xy =>
    ext'.install H ha ia ki ij ch.mid xy⟩

end IU4102.Native
