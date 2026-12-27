import IU4102MatchAtlas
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

set_option maxHeartbeats 950000 in
theorem JointService.fuse (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (ad : AD w) (raw₀ : RawAddressData w a D₀) (raw₁ : RawAddressData w a D₁)
    (init : TypedWindows w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀
      p₁ p₃ q₃ q₁ p₄ p₅ D₀ D₁)
    (ch : FullTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (finite : JointService w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ D D₀ D₁) :
    MeetsByIndex w a L W V₀ V₁ D D₀ D₁ := by
  have hw := trees.nats
  obtain ⟨P,spec⟩ := codedWindow H w a L W N u v k V₀ V₁ D₀ D₁
  obtain ⟨P',subspec⟩ := jointSpaceCode H w N u v k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ a L W P
  obtain ⟨A,pull⟩ := pullComponents H w u D
  have dense := subspec.dense H trees num bank chart prod ch.graphs raw₀ raw₁ spec pull finite
  have nonempty : ∃ x, x ∈ P' := by
    obtain ⟨d,dw,_⟩ := hw.1.1
    obtain ⟨S₀,S₁,U,Y,Z,_,_,_,win,_,joint,typed'⟩ := init.1 d dw
    obtain ⟨s,sy,sz⟩ := (ch.exactRange Y Z).mpr
      ⟨(chart.space _).mpr win.move₀.target,(chart.space _).mpr win.move₁.target,typed'⟩
    have seed : PairWindow w a L W I z o N k V₀ V₁ D₀ D₁ S₀ S₁ U U Y Z s d :=
      ⟨sy,sz,win.move₀,win.move₁,win.prefixEq,win.closed₀,win.closed₁,dw,win.win₀,win.win₁⟩
    obtain ⟨x,t,b,c,xp,_,xt,tb,tc,left,right'⟩ :=
      spec.pack num bank H prod seed (typed ch.graphs.1 sy).1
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

theorem TripleWindows.fuseBoth (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v) (ad : AD w)
    (tri : TripleWindows w a L W X B E I z o N k i j l c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂)
    (left : FullTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (right' : FullTypedChart w a I z o N X k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃)
    (first : JointService w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ U₀ D₀ D₂)
    (second : JointService w a L W I z o N k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃ U₁ D₁ D₂)
    (outer : MeetsByIndex w a L W p₄ p₅ D D₀ D₁) :
    ReachesThree w a L W V₀ V₁ V₂ V₃ p₄ p₅ U₀ U₁ D D₀ D₁ D₂ := by
  have m := (chart.space _).mp tri.seed.in₂
  exact ⟨first.fuse H trees num bank chart prod ad ((chart.space _).mp tri.seed.in₀)
      m tri.firstMiddle left,
    second.fuse H trees num bank chart prod ad ((chart.space _).mp tri.seed.in₁)
      m tri.secondMiddle right',outer⟩


end IU4102.Native
