import IU4102MatchAtlas
import IU4102NativeTraceBlock
import IU4102LockedBanks
import IU4102NegativeVector
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o e N X p u v k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ D D₀ D₁
  C E Q P A G K M B F' R Y q O t F₀ J : V}

/-- The identity moves place the given pair itself in the joint code space.
All subsequent finite extensions are provided by the service. -/
theorem JointService.fuseBare (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (ad : AD w) (in₀ : D₀ ∈ X) (in₁ : D₁ ∈ X)
    (seed : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₁)
    (ch : FullTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (finite : JointService w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ D D₀ D₁) :
    MeetsByIndex w a L W V₀ V₁ D D₀ D₁ := by
  have hw := trees.nats
  have raw₀ := (chart.space _).mp in₀
  have raw₁ := (chart.space _).mp in₁
  obtain ⟨P,spec⟩ := codedWindow H w a L W N u v k V₀ V₁ D₀ D₁
  obtain ⟨P',subspec⟩ := jointSpaceCode H w N u v k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ a L W P
  obtain ⟨A,pull⟩ := pullComponents H w u D
  have dense := subspec.dense H trees num bank chart prod ch.graphs raw₀ raw₁ spec pull finite
  have nonempty : ∃ x, x ∈ P' := by
    obtain ⟨d,dw,_⟩ := hw.1.1
    obtain ⟨U,act,id'⟩ := identityAction H w a L W
    have same := Stationary.respects (U₀ := U) id'
    have joint : JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U U :=
      ⟨act,act,fun _ _ _ _ => Iff.rfl,same _ _,same _ _,same _ _,same _ _,same _ _,
        same _ _,same _ _,same _ _,same _ _,same _ _⟩
    have mv₀ := identityActualDiagram H trees act id' raw₀
    have mv₁ := identityActualDiagram H trees act id' raw₁
    obtain ⟨S₀,m₀,_,rec₀⟩ := mv₀.lockAll H trees num bank dw
    obtain ⟨S₁,m₁,_,rec₁⟩ := mv₁.lockAll H trees num bank dw
    obtain ⟨s,sd,st⟩ := (ch.exactRange D₀ D₁).mpr ⟨in₀,in₁,seed⟩
    have win : PairWindow w a L W I z o N k V₀ V₁ D₀ D₁ S₀ S₁ U U D₀ D₁ s d :=
      ⟨sd,st,mv₀,mv₁,joint.prefixBank,m₀.1,m₁.1,dw,rec₀,rec₁⟩
    obtain ⟨x,t,b,c,xp,_,xt,tb,tc,left,right'⟩ :=
      spec.pack num bank H prod win (typed ch.graphs.1 sd).1
    exact ⟨x,(subspec _).mpr ⟨xp,t,b,c,U,U,xt,tb,tc,left,right',joint⟩⟩
  have small : sub P' P := fun _ h => ((subspec _).mp h).1
  obtain ⟨r,gr,pass,limit⟩ := dense.branch H hw ad
    (fun y h => ((spec _).mp (small y h)).1.1) nonempty
  obtain ⟨s,rs⟩ := total prod.fst gr
  have gs := (typed prod.fst rs).2
  obtain ⟨Y,sy⟩ := total ch.graphs.1 gs
  obtain ⟨Z,sz⟩ := total ch.graphs.2 gs
  have realized := spec.continuousLimit H trees num bank chart prod ch.graphs ch.continuous raw₀ raw₁
    rs sy sz (by
      intro d dw
      obtain ⟨x,h,eq⟩ := limit d dw
      exact ⟨x,small x h,eq⟩)
  refine ⟨s,Y,Z,gs,?_,sy,sz,realized⟩
  intro n nw
  obtain ⟨s',rs',hit⟩ := (pull _ _ nw gr).mp (pass _ nw)
  exact unique prod.fst rs' rs ▸ hit

theorem TestsNegative.notObserved (H : ZF V) (trees : AddressTrees w a L W)
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O) (tw : tower w a L C E Q)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D)
    (neg : TestsNegative w F₀ t J k V₀ V₁ D)
    (hit : MeetsByIndex w a L W V₀ V₁ D D₀ D₁) :
    ∀ h f b, val F₀ h f → val J h b → k ∈ b → ¬ Observed t f D₀ D₁ := by
  obtain ⟨r,x,y,_,pass,rx,ry,one,two⟩ := hit
  intro h f b hf hb kb obs
  exact neg.2 r h f b x y pass hf hb kb rx ry
    ((data.observedReindexed H trees.nats trees.height trees.ladders tw gt rt one two).mp obs)

/-- Choose the negative tests before the pair and the observer. -/
theorem ResidualNegative.bareTest (H : ZF V) (trees : AddressTrees w a L W)
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O) (tw : tower w a L C E Q)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v) (ad : AD w)
    (ch : FullTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (neg : ResidualNegative w F₀ t J k V₀ V₁) :
    ∃ D, RealTests w D ∧ ∀ D₀ D₁, D₀ ∈ X → D₁ ∈ X →
      TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₁ →
      JointService w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ D D₀ D₁ →
      ∀ h f b, val F₀ h f → val J h b → k ∈ b → ¬ Observed t f D₀ D₁ := by
  obtain ⟨D,tests⟩ := neg
  refine ⟨D,tests.1,?_⟩
  intro D₀ D₁ in₀ in₁ seed finite
  exact tests.notObserved H trees data tw gt rt
    (finite.fuseBare H trees num bank chart prod ad in₀ in₁ seed ch)

theorem ResidualNegative.fuseBare (H : ZF V) (trees : AddressTrees w a L W)
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O) (tw : tower w a L C E Q)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v) (ad : AD w)
    (in₀ : D₀ ∈ X) (in₁ : D₁ ∈ X)
    (seed : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₁)
    (ch : FullTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (neg : ResidualNegative w F₀ t J k V₀ V₁)
    (finite : ∀ D, RealTests w D →
      JointService w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ D D₀ D₁) :
    ∀ h f b, val F₀ h f → val J h b → k ∈ b → ¬ Observed t f D₀ D₁ := by
  obtain ⟨D,td,no⟩ := neg.bareTest H trees data tw gt rt num bank chart prod ad ch
  exact no D₀ D₁ in₀ in₁ seed (finite D td)

#print axioms JointService.fuseBare
#print axioms TestsNegative.notObserved
#print axioms ResidualNegative.bareTest
#print axioms ResidualNegative.fuseBare
end IU4102.Native
