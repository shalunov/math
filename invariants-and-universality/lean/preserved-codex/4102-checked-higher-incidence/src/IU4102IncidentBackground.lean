import IU4102BothExtensions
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



/-- Genuine upper data for the two endpoint streams and the middle.
The independent test can inspect every physical rank. -/
theorem FixedDiagram.incidentBackground (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ad : AD w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (tests : RealTests w D) (joint : RealTests w U₀) (back : RealTests w U₁) :
    ∃ r x y D₀ D₁ J b Z, val u r x ∧ val v r y ∧ val p₄ r D₀ ∧ val p₅ r D₁ ∧
      Passes w U₀ r ∧ Passes w D r ∧ maps b w w ∧ Passes w U₁ b ∧
      D₀ ∈ X ∧ D₁ ∈ X ∧ Z ∈ X ∧ RawBelow D₀ D₁ k ∧ RawBelow D₀ Z k ∧ val B D₀ J ∧
      SimplePrefix E J k ∧ RichSide w a L W i j p₂ q₂ D₀ ∧ RichSide w a L W i j p₃ q₃ D₁ ∧
      GridTrials w a L W i j p₀ p₁ Z ∧ CoversBackground w a I z o X k p₄ p₅ D r ∧
      ∃ Y, val p b Y ∧ RawAfter a Y Z k := by
  have trees : AddressTrees w a L W := ⟨hw,ha,lad,data.spaced,data.words⟩
  obtain ⟨L',gl,trial₀⟩ := pat.out₀.richTests H ad num trees bank chart ki ij ia
  obtain ⟨R',gr,trial₁⟩ := pat.out₁.richTests H ad num trees bank chart ki ij ia
  obtain ⟨T',gt,grid⟩ := gridTrials H ad num trees bank chart ki ij ia pat.grid
  obtain ⟨r,x,y,D₀,D₁,J,rx,ry,rd,rt,px,py,pr,pd,dx,tx,pre,dj,sp,cov⟩ :=
    data.genericBackground H hw ha lad tw ad num bank chart mask ka pair' tests gl gr joint
  have prod := pair'.splice.product
  obtain ⟨x',rx',xd⟩ := (pair'.fst r D₀).mp rd
  cases unique prod.fst rx rx'
  obtain ⟨Y,yy⟩ := total chart.fn (typed prod.snd ry).2
  have tail' := ((pair'.evaluate H hw num bank chart mask (ha.1 k ka) rx ry xd yy).2 D₁ rt).2
  have rich₀ := trial₀ x D₀ D₀ xd px (fun _ _ _ _ => Iff.rfl)
  have rich₁ := trial₁ y Y D₁ yy py tail'
  obtain ⟨V',gv,get⟩ := intersectTests H hw gt back
  obtain ⟨b,gb,pb⟩ := passRealTests H hw ad gv
  obtain ⟨U,bu⟩ := total chart.fn gb
  obtain ⟨s,sx,sb⟩ := prod.pair x b (typed prod.fst rx).2 gb
  obtain ⟨Z,sz⟩ := total pair'.graphs.2 (typed prod.fst sx).1
  obtain ⟨head,post⟩ := (pair'.evaluate H hw num bank chart mask (ha.1 k ka) sx sb xd bu).2 Z sz
  have ik : i ∉ k := fun ik => noSelfMem H i ((ordMember ha ia).1 k (succMem ki) i ik)
  have jk : j ∉ k := by
    intro jk
    have ji := (ordMember ha ia).1 k (succMem ki) j jk
    exact noSelfMem H i ((ordMember ha ia).1 j ji i (succMem ij))
  obtain ⟨p₀',p₁'⟩ := (get b).mp pb
  exact ⟨r,x,y,D₀,D₁,J,b,Z,rx,ry,rd,rt,pr,pd,gb,p₁',dx,tx,(typed pair'.graphs.2 sz).2,pre,
    head,dj,sp,rich₀,rich₁,(grid b U bu p₀').after post ia ik jk,cov,U,bu,post⟩

end IU4102.Native
