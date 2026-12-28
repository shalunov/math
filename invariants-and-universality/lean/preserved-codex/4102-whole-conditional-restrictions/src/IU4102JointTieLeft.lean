import IU4102JointTieClosed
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

theorem TieDomain.cover (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (chart : PhysicalChart w a I z o N X p) (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) (ka : k ∈ a) (prod : StreamProduct w u v) (domain : TieDomain w I z o k h f V₀ V₁ u v P) (ki : succ k i) (ij : succ i j) (mid : SharedLabels w a L W k c₀ True)
    (gh : WingLabels w c₃ c₀ f g h) (gf : maps f w w) (x : V) (gx : maps x w w) :
    ∃ s, s ∈ P ∧ val u s x := by
  obtain ⟨D,xd⟩ := total full.graphs.1 gx
  obtain ⟨T,xt⟩ := total full.graphs.2 gx
  obtain ⟨dx,tx,typed'⟩ := (full.exactRange D T).mp ⟨x,xd,xt⟩
  obtain ⟨p₀',ch₀⟩ := splitChart H hw num chart.space dx k gh.labels
  obtain ⟨p₁',ch₁⟩ := splitChart H hw num chart.space tx k gf
  obtain ⟨Y,xy⟩ := total ch₀.chart gx
  obtain ⟨Z,xz⟩ := total ch₁.chart gx
  have good := ch₀.typedPair H ka ki ij ch₁ mid gh typed' xy xz
  obtain ⟨y,yy,yz⟩ := (full.exactRange _ _).mpr
    ⟨(typed ch₀.chart xy).2,(typed ch₁.chart xz).2,good⟩
  obtain ⟨s,sx,sy⟩ := prod.pair _ _ gx (typed full.graphs.1 yy).1
  exact ⟨s,(domain _).mpr ⟨(typed prod.fst sx).1,x,y,Y,Z,sx,sy,yy,yz,
    ch₀.produces ka xy,ch₁.produces ka xz⟩,sx⟩

theorem TieDomain.left (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) (ka : k ∈ a) (zk : void k) (prod : StreamProduct w u v) (domain : TieDomain w I z o k h f V₀ V₁ u v P) (ki : succ k i) (ij : succ i j) (mid : SharedLabels w a L W k c₀ True)
    (gh : WingLabels w c₃ c₀ f g h) (gf : maps f w w) (fi : inj f) : Spread w u P := by
  intro r x d rp rx dw
  obtain ⟨y,ry⟩ := total prod.snd (typed prod.fst rx).1
  obtain ⟨D,yd⟩ := total full.graphs.1 (typed prod.snd ry).2
  obtain ⟨T,yt⟩ := total full.graphs.2 (typed prod.snd ry).2
  obtain ⟨dx,tx,typed'⟩ := (full.exactRange D T).mp ⟨y,yd,yt⟩
  obtain ⟨hd,ft⟩ := domain.read prod full.graphs rp rx ry yd yt
  obtain ⟨_,ch₀⟩ := splitChart H hw num chart.space dx k gh.labels
  obtain ⟨_,ch₁⟩ := splitChart H hw num chart.space tx k gf
  obtain ⟨l,lw,bl⟩ := wireBounds H hw num bank gh.labels gh.inject k dw
  obtain ⟨m,mw,bm⟩ := wireBounds H hw num bank gf fi k dw
  obtain ⟨e',ew,le',me⟩ := jointLength H hw lw mw
  obtain ⟨b,bw,eb,db⟩ := jointLength H hw ew dw
  have lh : sub l b := fun _ a => eb _ (le' _ a)
  have mh : sub m b := fun _ a => eb _ (me _ a)
  refine ⟨b,bw,?_⟩
  intro x' gx' same
  obtain ⟨Y,xy⟩ := total ch₀.chart gx'
  obtain ⟨Z,xz⟩ := total ch₁.chart gx'
  have good := ch₀.typedPair H ka ki ij ch₁ mid gh typed' xy xz
  have nd := hd.near H hw num bank ka zk ch₀ xy (fun _ _ key => (bl _ _ key).1) (same.cut lh)
  have nt := ft.near H hw num bank ka zk ch₁ xz (fun _ _ key => (bm _ _ key).1) (same.cut mh)
  obtain ⟨y',gy,yy',yY,yZ⟩ := full.reopen _ _ _ _ _ _ yd yt
    (typed ch₀.chart xy).2 (typed ch₁.chart xz).2 good dw nd nt
  obtain ⟨s,sx,sy⟩ := prod.pair _ _ gx' gy
  have rs := (prod.prefixEq _ _ _ _ _ _ _ rx ry sx sy dw).mpr
  exact ⟨s,(domain _).mpr ⟨(typed prod.fst sx).1,x',y',Y,Z,sx,sy,yY,yZ,
    ch₀.produces ka xy,ch₁.produces ka xz⟩,sx,rs ⟨same.cut db,yy'⟩⟩

end IU4102.Native
