import IU4102JointTieLeft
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

theorem TieDomain.right (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) (ka : k ∈ a) (zk : void k) (prod : StreamProduct w u v) (domain : TieDomain w I z o k h f V₀ V₁ u v P) (gh : WingLabels w c₃ c₀ f g h) (gf : maps f w w) (fi : inj f) (fg : ApartRows f g) : Spread w v P := by
  intro r y d rp ry dw
  obtain ⟨x,rx⟩ := total prod.fst (typed prod.snd ry).1
  obtain ⟨D,yd⟩ := total full.graphs.1 (typed prod.snd ry).2
  obtain ⟨T,yt⟩ := total full.graphs.2 (typed prod.snd ry).2
  obtain ⟨dx,tx,_⟩ := (full.exactRange D T).mp ⟨y,yd,yt⟩
  obtain ⟨hd,ft⟩ := domain.read prod full.graphs rp rx ry yd yt
  obtain ⟨l,lw,bl⟩ := wireBounds H hw num bank gh.labels gh.inject k dw
  obtain ⟨m,mw,bm⟩ := wireBounds H hw num bank gf fi k dw
  obtain ⟨e',ew,le',me⟩ := jointLength H hw lw mw
  obtain ⟨b,bw,eb,db⟩ := jointLength H hw ew dw
  refine ⟨b,bw,?_⟩
  intro y' gy same
  obtain ⟨Y,yy'⟩ := total full.graphs.1 gy
  obtain ⟨Z,yz'⟩ := total full.graphs.2 gy
  obtain ⟨yx,zx,typed'⟩ := (full.exactRange Y Z).mp ⟨y',yy',yz'⟩
  obtain ⟨near,near'⟩ := full.keep _ _ _ _ _ _ _ yd yt yy' yz' bw same
  obtain ⟨x',gx,hd',ft'⟩ := gh.pairedStream H hw num gf fi fg
    ((chart.space _).mp yx) ((chart.space _).mp zx) typed'.2.1
  obtain ⟨q,gq,fix'⟩ := fixedHead H (typed prod.fst rx).2 d gx
  have fix := (fix' q).mpr rfl
  have one := (hd.seen H hw num gh.labels).mix H hw num bank ka gh.labels
    ((chart.space _).mp dx) (hd'.seen H hw num gh.labels)
    (fun _ _ key sd => eb _ (le' _ ((bl _ _ key).2 sd))) near fix
  have two := (ft.seen H hw num gf).mix H hw num bank ka gf ((chart.space _).mp tx)
    (ft'.seen H hw num gf) (fun _ _ key sd => eb _ (me _ ((bm _ _ key).2 sd))) near' fix
  obtain ⟨s,sq,sy⟩ := prod.pair _ _ gq gy
  exact ⟨s,(domain _).mpr ⟨(typed prod.fst sq).1,q,y',Y,Z,sq,sy,yy',yz',
    one.read H hw num chart ka zk gh.labels yx gq,two.read H hw num chart ka zk gf zx gq⟩,
    sy,(prod.prefixEq _ _ _ _ _ _ _ rx ry sq sy dw).mpr ⟨fix.head,same.cut db⟩⟩

theorem OpenTypedChart.labelTests (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (ad : AD w)
    (chart : PhysicalChart w a I z o N X p) (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) (ka : k ∈ a) (zk : void k) (prod : StreamProduct w u v)
    (ki : succ k i) (ij : succ i j) (mid : SharedLabels w a L W k c₀ True)
    (gh : WingLabels w c₃ c₀ f g h) (gf : maps f w w) (fi : inj f) (fg : ApartRows f g) (tests : RealTests w D) :
    ∃ A, RealTests w A ∧ ∀ x, maps x w w → Passes w A x →
      ∃ y Y Z, maps y w w ∧ Passes w D y ∧ val V₀ y Y ∧ val V₁ y Z ∧
        LabelRead w I z o k h Y x ∧ LabelRead w I z o k f Z x := by
  obtain ⟨P,dom⟩ := tieDomain H w I z o k h f V₀ V₁ u v
  have closed := dom.closed H hw num bank chart full ka zk prod gh.labels gf
  have cover := dom.cover H hw num chart full ka prod ki ij mid gh gf
  have left := dom.left H hw num bank chart full ka zk prod ki ij mid gh gf fi
  have right' := dom.right H hw num bank chart full ka zk prod gh gf fi fg
  obtain ⟨A,ga,get⟩ := prod.spreadTests H hw ad closed cover left right' tests
  refine ⟨A,ga,fun x gx px => ?_⟩
  obtain ⟨s,y,sp,sx,sy,py⟩ := get x gx px
  have gy := (typed prod.snd sy).2
  obtain ⟨Y,yy⟩ := total full.graphs.1 gy
  obtain ⟨Z,yz⟩ := total full.graphs.2 gy
  exact ⟨y,Y,Z,gy,py,yy,yz,dom.read prod full.graphs sp sx sy yy yz⟩

end IU4102.Native
