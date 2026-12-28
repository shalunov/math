import IU4102NativeProfileNear
import IU4102JointFibreTransfer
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

theorem TieDomain.closedAtSplit (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p) (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) (ka : k ∈ a)
    (prod : StreamProduct w u v) (domain : TieDomain w I z o k h f V₀ V₁ u v P) (gh : maps h w w) (gf : maps f w w) :
    ClosedCodes w P := by
  refine ⟨fun _ h => ((domain _).mp h).1,?_⟩
  intro r gr approx
  obtain ⟨x,rx⟩ := total prod.fst gr
  obtain ⟨y,ry⟩ := total prod.snd gr
  obtain ⟨D,yd⟩ := total full.graphs.1 (typed prod.snd ry).2
  obtain ⟨T,yt⟩ := total full.graphs.2 (typed prod.snd ry).2
  have hit : ∀ d, d ∈ w → ∃ x' Y Z, SameWord x' x d ∧
      RawAddressData w a Y ∧ RawAddressData w a Z ∧
      SeenProfile w I z o k h Y x' ∧ SeenProfile w I z o k f Z x' ∧
      Near w I z o N d Y D ∧ Near w I z o N d Z T := by
    intro d dw
    obtain ⟨s,sp,sr⟩ := approx d dw
    obtain ⟨x',sx⟩ := total prod.fst ((domain _).mp sp).1
    obtain ⟨y',sy⟩ := total prod.snd ((domain _).mp sp).1
    obtain ⟨Y,sY⟩ := total full.graphs.1 (typed prod.snd sy).2
    obtain ⟨Z,sZ⟩ := total full.graphs.2 (typed prod.snd sy).2
    obtain ⟨a₀,a₁⟩ := domain.read prod full.graphs sp sx sy sY sZ
    obtain ⟨xx,yy⟩ := (prod.prefixEq _ _ _ _ _ _ _ sx sy rx ry dw).mp sr
    exact ⟨x',Y,Z,xx,(chart.space _).mp (typed full.graphs.1 sY).2,
      (chart.space _).mp (typed full.graphs.2 sZ).2,a₀.seenProfile H hw num gh,a₁.seenProfile H hw num gf,
      full.keep _ _ _ _ _ _ _ sY sZ yd yt dw yy⟩
  have read : ∀ m b n l, m ∈ w → n ∈ w → FirstNumber w I z o b n l →
      (∀ v, val h m b → rel D k m v → ((ColumnZero k v n ↔ VacantDigit x l) ∧ (lim k → ∀ b, val v n b ↔ val x l b))) ∧
      (∀ v, val f m b → rel T k m v → ((ColumnZero k v n ↔ VacantDigit x l) ∧ (lim k → ∀ b, val v n b ↔ val x l b))) := by
    intro m b n l mw nw key
    obtain ⟨p',pos⟩ := bank.position H hw num ka mw nw
    obtain ⟨e',ew,pe⟩ := hw.1.2 _ (pos.extent bank).1
    obtain ⟨b',bw,lb⟩ := hw.1.2 _ key.1
    obtain ⟨d,dw,ed,bd⟩ := jointLength H hw ew bw
    obtain ⟨x',Y,Z,xx,rY,rZ,hs,fs,ny,nz⟩ := hit d dw
    have eq : VacantDigit x' l ↔ VacantDigit x l := by
      simp only [VacantDigit,xx l _ (bd _ (succMem lb))]
    constructor
    · intro v mb mv
      obtain ⟨t,mt⟩ := rY.cellAt ka mw
      have near := ny _ _ _ _ _ _ (ed _ (succMem pe)) pos mt mv
      have seen := hs _ _ _ _ _ mb mt nw key
      exact ⟨near.1.symm.trans (seen.1.trans eq),
        fun lk b => (near.2 lk b).symm.trans ((seen.2 lk b).trans (xx l b (bd _ (succMem lb))))⟩
    intro v mb mv
    obtain ⟨t,mt⟩ := rZ.cellAt ka mw
    have near := nz _ _ _ _ _ _ (ed _ (succMem pe)) pos mt mv
    have seen := fs _ _ _ _ _ mb mt nw key
    exact ⟨near.1.symm.trans (seen.1.trans eq),
      fun lk b => (near.2 lk b).symm.trans ((seen.2 lk b).trans (xx l b (bd _ (succMem lb))))⟩
  refine (domain _).mpr ⟨gr,x,y,D,T,rx,ry,yd,yt,?_,?_⟩
  · apply SeenProfile.read H hw num chart ka gh (typed full.graphs.1 yd).2 (typed prod.fst rx).2
    exact fun _ _ _ _ _ mb mv nw key => (read _ _ _ _ (typed gh mb).1 nw key).1 _ mb mv
  apply SeenProfile.read H hw num chart ka gf (typed full.graphs.2 yt).2 (typed prod.fst rx).2
  exact fun _ _ _ _ _ mb mv nw key => (read _ _ _ _ (typed gf mb).1 nw key).2 _ mb mv

theorem TieDomain.leftAtSplit (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) (ka : k ∈ a) (prod : StreamProduct w u v) (domain : TieDomain w I z o k h f V₀ V₁ u v P) (ki : succ k i) (ij : succ i j) (mid : SharedLabels w a L W k c₀ True)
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
  have nd := hd.nearAtSplit H hw num bank ka ch₀ xy (fun _ _ key => (bl _ _ key).1) (same.cut lh)
  have nt := ft.nearAtSplit H hw num bank ka ch₁ xz (fun _ _ key => (bm _ _ key).1) (same.cut mh)
  obtain ⟨y',gy,yy',yY,yZ⟩ := full.reopen _ _ _ _ _ _ yd yt
    (typed ch₀.chart xy).2 (typed ch₁.chart xz).2 good dw nd nt
  obtain ⟨s,sx,sy⟩ := prod.pair _ _ gx' gy
  have rs := (prod.prefixEq _ _ _ _ _ _ _ rx ry sx sy dw).mpr
  exact ⟨s,(domain _).mpr ⟨(typed prod.fst sx).1,x',y',Y,Z,sx,sy,yY,yZ,
    ch₀.produces ka xy,ch₁.produces ka xz⟩,sx,rs ⟨same.cut db,yy'⟩⟩

theorem TieDomain.rightAtSplit (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) (ka : k ∈ a) (prod : StreamProduct w u v) (domain : TieDomain w I z o k h f V₀ V₁ u v P) (gh : WingLabels w c₃ c₀ f g h) (gf : maps f w w) (fi : inj f) (fg : ApartRows f g) : Spread w v P := by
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
  have one := (hd.seenProfile H hw num gh.labels).mix H hw num bank ka gh.labels
    ((chart.space _).mp dx) (hd'.seenProfile H hw num gh.labels)
    (fun _ _ key sd => eb _ (le' _ ((bl _ _ key).2 sd))) near fix
  have two := (ft.seenProfile H hw num gf).mix H hw num bank ka gf ((chart.space _).mp tx)
    (ft'.seenProfile H hw num gf) (fun _ _ key sd => eb _ (me _ ((bm _ _ key).2 sd))) near' fix
  obtain ⟨s,sq,sy⟩ := prod.pair _ _ gq gy
  exact ⟨s,(domain _).mpr ⟨(typed prod.fst sq).1,q,y',Y,Z,sq,sy,yy',yz',
    one.read H hw num chart ka gh.labels yx gq,two.read H hw num chart ka gf zx gq⟩,
    sy,(prod.prefixEq _ _ _ _ _ _ _ rx ry sq sy dw).mpr ⟨fix.head,same.cut db⟩⟩

theorem OpenTypedChart.fullSectionsAtSplit (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (ad : AD w)
    (chart : PhysicalChart w a I z o N X p) (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) (ka : k ∈ a) (prod : StreamProduct w u v)
    (ki : succ k i) (ij : succ i j) (mid : SharedLabels w a L W k c₀ True)
    (gh : WingLabels w c₃ c₀ f g h) (gf : maps f w w) (fi : inj f) (fg : ApartRows f g) (tests : RealTests w D) :
    ∃ A, RealTests w A ∧ ∀ x, maps x w w → Passes w A x →
      FullSection w I z o k h f V₀ V₁ D x := by
  obtain ⟨P,dom⟩ := tieDomain H w I z o k h f V₀ V₁ u v
  have closed := dom.closedAtSplit H hw num bank chart full ka prod gh.labels gf
  have cover := dom.cover H hw num chart full ka prod ki ij mid gh gf
  have left := dom.leftAtSplit H hw num bank chart full ka prod ki ij mid gh gf fi
  have right' := dom.rightAtSplit H hw num bank chart full ka prod gh gf fi fg
  obtain ⟨q,gq,_⟩ := passRealTests H hw ad tests
  obtain ⟨a',ap,_⟩ := cover q gq
  obtain ⟨A,ga,get⟩ := prod.fibres H hw ad closed ⟨a',ap⟩ left right' tests
  refine ⟨A,ga,?_⟩
  intro x gx px r Y Z d ry rz wing middle dw
  obtain ⟨l,lx,lr⟩ := prod.pair x r gx (typed full.graphs.1 ry).1
  have lp := (dom l).mpr ⟨(typed prod.fst lx).1,x,r,Y,Z,lx,lr,ry,rz,wing,middle⟩
  obtain ⟨s,t,sp,sx,st,rt,pt⟩ := get _ px _ _ _ lp lx lr dw
  have gt := (typed prod.snd st).2
  obtain ⟨Y',ty⟩ := total full.graphs.1 gt
  obtain ⟨Z',tz⟩ := total full.graphs.2 gt
  exact ⟨t,Y',Z',gt,rt,pt,ty,tz,dom.read prod full.graphs sp sx st ty tz⟩

#print axioms OpenTypedChart.fullSectionsAtSplit
end IU4102.Native
