import IU4102JointTripleReserve
import IU4102NativeScheduleSplit
import IU4102NativeRebaseCore
import IU4102NativeAnyReserveCell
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

variable {P' A₀ : V}

set_option maxHeartbeats 2300000 in
theorem PassingSupply.jointBaseAtSplit (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (data : FixedDiagram w a L C E Q W P A₀ G K M X B F' R Y q O) (lad : ladder w a L) (tw : tower w a L C E Q) (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ad : AD w)
    (supply : PassingSupply w a L W X O R B E I z o N θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D p priv₀ priv₁) (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃) (labels : TripleLabels w c₀ c₁ c₃ c₄ f₂ g₀ g₁ h₀ h₁)
    (tests : RealTests w D) (miss : MissesThroughout w t f p₄ p₅ D)
    (common : RealTests w A) :
    ∃ D₀ D₁ D₂ x, TripleCore w a L W X B E I z o N k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ ∧ MeetsByIndex w a L W p₄ p₅ D D₀ D₁ ∧
      PartTrials w a L W k i D₂ (Incident c₂) ∧ maps x w w ∧ Passes w A x ∧
      LabelRead w I z o k h₀ D₀ x ∧ LabelRead w I z o k h₁ D₁ x ∧
      LabelRead w I z o k f₂ D₂ x := by
  have hw := trees.nats
  have ka := trees.height.1 _ ia _ (succMem ki)
  have prod := pair'.splice.product
  obtain ⟨T,gt,fit⟩ := partTests H hw ad num bank chart ka ki ia (Incident c₂)
    (both (siblingsF 3 4 5 6 7 2 0) (incidentF 8 0)) (push a (push L (push W (push k fun _ => c₂))))
    (by intros; simp only [andS,siblingsS,incidentS,push]) pat.parts.reserve.common
  obtain ⟨N₀,ends⟩ := endMask H w I z o N k h₀ h₁
  obtain ⟨M,off⟩ := offRank H num bank k
  obtain ⟨_,mix⟩ := splicer H prod M
  obtain ⟨G,gg,rich⟩ := mix.goodSections H hw ad gt
  obtain ⟨D₀,D₁,Z,tri,outer,⟨r,x,y,b,Y₀,Y₁,rx,ry,rd,rt,eq₀,eq₁,gb,service,ax,ay⟩,src⟩ :=
    supply.scheduleEndpointsAtSplit H trees zz tr data lad tw ki ij ia num bank chart mask pair' ad pat
      labels tests miss common gg N₀
  obtain ⟨d,t',Y,cut,pt,raw,read,trial,links⟩ :=
    src.rebase H trees num bank chart ad ka ki ia labels.colours.first labels.colours.i₀
      off rich fit service gb
  obtain ⟨ax',ay'⟩ := ends.unchanged ax ay cut
  obtain ⟨x',rx',xd⟩ := (pair'.fst _ _).mp rd
  cases unique prod.fst rx rx'
  obtain ⟨T',yt⟩ := total chart.fn (typed prod.snd ry).2
  have teq : ∀ g, val T' k g ↔ val D₁ k g := fun g =>
    (pair'.actualRightAtSplit H hw num bank chart mask ka trees.height rx ry xd yt rt).trans (eq₁ g)
  have hd := ax'.onEndpoint H hw num bank chart labels.left.labels ka cut.1 tri.seed.in₀ xd eq₀
  have ht := ay'.onEndpoint H hw num bank chart labels.right.labels ka cut.1 tri.seed.in₁ yt teq
  obtain ⟨D₂,core,hm,elsewhere⟩ := tri.rebaseAtSplit H trees num bank chart mask pair' ki ij ia
    pat labels data lad tw cut.1 hd ht
  refine ⟨D₀,D₁,D₂,t',core,outer,?_,cut.1,pt,hd,ht,hm⟩
  have rm := (chart.space _).mp core.seed.in₂
  apply trial.transfer (fun _ _ mw mc => EndMask.cellAtAnySplit H hw num labels ends pat.parts.away₀
    pat.parts.away₁ ka rm read hm cut mw mc) _ H hw
  intro n m nw _ mc
  rw [links _ _ nw mc]
  have ik : i ≠ k := by intro eq; subst i; exact noSelfMem H k (succMem ki)
  simp only [LinkBit,rel,elsewhere i ik]

end IU4102.Native
