import IU4102PhysicalTriple
import IU4102WiredFace
import IU4102WiredBackground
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

set_option maxHeartbeats 4200000 in
theorem DualPattern.wiredCore (H : ZF V) (trees : AddressTrees w a L W)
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
    (labels : TripleLabels w c₀ c₁ c₃ c₄ f₂ g₀ g₁ h₀ h₁)
    (rp₀ : Representatives w a L W i p₂ r₀) (tp₀ : Representatives w a L W j e₂ t₀)
    (fi₀ : FibreInjection w a L W i f₀)
    (desc₀ : ∀ u m, val f₀ u m ↔ ∃ b, val q₂ u b ∧ val r₀ b m)
    (rp₁ : Representatives w a L W i p₃ r₁) (tp₁ : Representatives w a L W j e₃ t₁)
    (fi₁ : FibreInjection w a L W i f₁)
    (desc₁ : ∀ u m, val f₁ u m ↔ ∃ b, val q₃ u b ∧ val r₁ b m)
    (tests : RealTests w D) (miss : MissesThroughout w t f p₄ p₅ D)
    (left : RealTests w U₀) (right' : RealTests w U₁) :
    ∃ x y₀ y₁ y₂ Z₀ Z₁ Z₂ s₀ s₁ b₀ b₁ D₀ D₁ D₂,
      val p y₀ Z₀ ∧ val p y₁ Z₁ ∧ val p y₂ Z₂ ∧
      val u s₀ x ∧ val v s₀ b₀ ∧ val u b₀ y₀ ∧ val v b₀ y₂ ∧ Passes w U₀ s₀ ∧
      val u s₁ x ∧ val v s₁ b₁ ∧ val u b₁ y₁ ∧ val v b₁ y₂ ∧ Passes w U₁ s₁ ∧
      TripleCore w a L W X B E I z o N k i j c₀ c₁ c₃ c₄
        p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ ∧
      MeetsByIndex w a L W p₄ p₅ D D₀ D₁ ∧ PartTrials w a L W k i D₂ (Incident c₂) ∧
      LabelRead w I z o k f₂ D₂ x ∧
      WiredFace w I z o k i j c₃ c₀ p₂ p₀ q₂ q₀ r₀ f₀ t₀ h₀ x Z₀ Z₂ D₀ D₂ ∧
      WiredFace w I z o k i j c₄ c₁ p₃ p₁ q₃ q₁ r₁ f₁ t₁ h₁ x Z₁ Z₂ D₁ D₂ := by
  have hw := trees.nats
  have ha := trees.height
  have ka := ha.1 _ ia _ (succMem ki)
  have prod := pair'.splice.product
  obtain ⟨D',td,out⟩ := pair'.outerPostcopy H trees zz tr data lad tw ki ij ia num bank chart
    mask ad pat tests miss
  obtain ⟨G₀,gg₀,get₀⟩ := pat.out₀.wiredTests H trees num bank chart ki ij jl ia ad rp₀ tp₀ fi₀ desc₀
  obtain ⟨G₁,gg₁,get₁⟩ := pat.out₁.wiredTests H trees num bank chart ki ij jl ia ad rp₁ tp₁ fi₁ desc₁
  obtain ⟨G₂,gg₂,get₂⟩ := pat.wiredBackground H trees num bank chart ki ij ia ad
  obtain ⟨F,gf,trial⟩ := trialTests H hw num
  obtain ⟨G',gg,both⟩ := threeTests H hw gg₀ gg₁ gf
  obtain ⟨T',tt,pass⟩ := doubleTests H hw gg prod.openProjection prod.swap.openProjection
  obtain ⟨P',pp,split⟩ := intersectTests H hw td tt
  obtain ⟨_,_,_,_,_,_,_,_,rows⟩ := labels.jointWiredRows H hw ad num bank prod k
  obtain ⟨t',_,x,y₀,y₁,y₂,l',r',b',tx,ty₀,ty₁,ty₂,tl,tr',tb,⟨r,rl,rr,pr⟩,pb,
      ⟨s₀,b₀,sx₀,sb₀,by₀,bt₀,ps₀⟩,s₁,b₁,sx₁,sb₁,by₁,bt₁,ps₁⟩ :=
    rows.realize H hw ad pp gg₂ left right'
  have gx := (typed prod.fst sx₀).2
  have gr := (typed prod.fst rl).1
  have gl := (typed prod.fst rl).2
  obtain ⟨Z₀,yz₀⟩ := total chart.fn (typed prod.fst by₀).2
  obtain ⟨Z₁,yz₁⟩ := total chart.fn (typed prod.fst by₁).2
  obtain ⟨Z₂,yz₂⟩ := total chart.fn (typed prod.snd bt₀).2
  obtain ⟨Y₀,ly⟩ := total chart.fn gl
  obtain ⟨V',rv⟩ := total chart.fn (typed prod.snd rr).2
  obtain ⟨U',bu⟩ := total chart.fn (typed rows.opMid.1 tb).2
  have dx := (typed chart.fn ly).2
  have rd := (pair'.fst r Y₀).mpr ⟨l',rl,ly⟩
  obtain ⟨Y₁,rt⟩ := total pair'.graphs.2 gr
  obtain ⟨pre,post⟩ := (pair'.evaluate H hw num bank chart mask (ha.1 k ka) rl rr ly rv).2 Y₁ rt
  obtain ⟨po,pt⟩ := (split _).mp pr
  obtain ⟨pl,pr'⟩ := pass r l' r' rl rr pt
  obtain ⟨a₀,D₀,side₀,free₀,post₀⟩ := get₀ _ _ _ ly ((both _).mp pl).1 dx (fun _ _ _ _ => Iff.rfl)
  obtain ⟨a₁,D₁,side₁,free₁,post₁⟩ := get₁ _ _ _ rv ((both _).mp pr').2.1
    (typed pair'.graphs.2 rt).2 post
  obtain ⟨Z,zx,head,uz,grid,reserve⟩ := get₂ _ _ _ _ ly bu pb
  obtain ⟨J,dj⟩ := total data.family dx
  have sp := chart.simple H data hw ha lad tw num bank ly ((trial _ gl).mp ((both _).mp pl).2.2) dj
  obtain ⟨D₂,mid,tri,keep⟩ := pat.wiredMiddle H trees data tw num bank chart mask pair'
    ki ij jl ia side₀ side₁ post₀ post₁ dj (fun r rk => sp _ (ha.1 _ ka r rk)) pre zx head grid reserve
  have left' := side₀.throughSplit H ha ij ia
  have right := side₁.throughSplit H ha ij ia
  obtain ⟨off₀,read₀⟩ := rows.left.physical H hw num bank chart rows.off ka labels.left.labels
    gx ty₀ tx tl yz₀ ly
  obtain ⟨off₁,read₁⟩ := rows.right.physical H hw num bank chart rows.off ka labels.right.labels
    gx ty₁ tx tr' yz₁ rv
  obtain ⟨off₂,read₂⟩ := rows.mid.physical H hw num bank chart rows.off ka labels.colours.first
    gx ty₂ tx tb yz₂ bu
  have ik : i ≠ k := by intro eq; subst i; exact noSelfMem H k (succMem ki)
  have same : SameSplit i Z Z₂ := fun f =>
    (uz _ ia (asymm H (succMem ki)) f).symm.trans (off₂ _ ik f).symm
  obtain ⟨mask₀,mask₁⟩ := mid.wingBits pat ia same
  have face₀ : WiredFace w I z o k i j c₃ c₀ p₂ p₀ q₂ q₀ r₀ f₀ t₀ h₀ x Z₀ Z₂ D₀ D₂ :=
    ⟨free₀.offSplit H ki ij off₀,mask₀,read₀.transfer (left' k (succMem ki))⟩
  have face₁ : WiredFace w I z o k i j c₄ c₁ p₃ p₁ q₃ q₁ r₁ f₁ t₁ h₁ x Z₁ Z₂ D₁ D₂ :=
    ⟨free₁.offSplit H ki ij off₁,mask₁,(read₁.after H ka post).transfer (right k (succMem ki))⟩
  have read₂' := mid.wiredCentre pat labels face₀.read face₁.read (read₂.after H ka uz)
  obtain ⟨A₀,A₁,A₂,core,outer,one,two,after⟩ := out r Y₀ Y₁ D₀ D₁ D₂ gr po rd rt left' right tri
  exact ⟨x,y₀,y₁,y₂,Z₀,Z₁,Z₂,s₀,s₁,b₀,b₁,A₀,A₁,A₂,yz₀,yz₁,yz₂,sx₀,sb₀,by₀,bt₀,ps₀,
    sx₁,sb₁,by₁,bt₁,ps₁,core,outer,keep.after H hw ha ka ki ia after,read₂'.after H ka after,
    face₀.move H ki ia one after,face₁.move H ki ia two after⟩

#print axioms DualPattern.wiredCore
end IU4102.Native
