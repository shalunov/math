import IU4102TypedRange
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {priv₀ priv₁ local₀ local₁ : Prop}

theorem SharedLabels.privateWitness (hw : omega w) (ka : k ∈ a)
    (s : SharedLabels w a L W k c₀ priv₀) (raw : RawAddressData w a D)
    (coincide : ∀ m n x, rel D k m x → rel D' k n x → SharedIndex c₀ c₁ m n)
    (priv : priv₀) : PrivateDatum k D D' := by
  obtain ⟨z,zw,_⟩ := hw.1.1
  obtain ⟨f,gf,_⟩ := s.other priv z zw
  obtain ⟨m,zm⟩ := total gf zw
  obtain ⟨⟨mw,_⟩,no⟩ := (typed gf zm).2
  obtain ⟨x,mx⟩ := raw.cellAt ka mw
  refine ⟨m,x,mx,?_⟩
  intro n nx
  obtain ⟨r,rm,_⟩ := coincide m n x mx nx
  exact no ⟨r,rm⟩

theorem FixedDiagram.typedWitness (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ad : AD w) (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (left : PairSide w a L W k i j c₀ p₀ q₀ e₀ priv₀ local₀)
    (right : PairSide w a L W k i j c₁ p₁ q₁ e₁ priv₁ local₁)
    (split : priv₀ ∨ priv₁) :
    ∃ x y J J' S T, x ∈ X ∧ y ∈ X ∧ val B x J ∧ val B y J' ∧
      TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ x y ∧
      SimplePrefix E J k ∧ val x k S ∧ val y k T ∧ inj S ∧ inj T ∧
      (∀ m n, SameNode E J J' k m n ↔ SharedIndex c₀ c₁ m n) ∧
      FirstSplit X R k x y ∧
      (StrictAt X R B E k x y ↔ ¬ priv₀) ∧ (StrictAt X R B E k y x ↔ ¬ priv₁) ∧
      (ForkAt X R B E k x y ↔ priv₀ ∧ priv₁) := by
  obtain ⟨D₀,J₀,dx,dj,good⟩ := data.toFixedBank.goodPoint H hw ha lad tw
  have raw := (data.raw D₀).mp dx
  obtain ⟨f,g,h,gf,gg,gh,fi,gi,hi,fg,fh,gh'⟩ := payloadSupply H hw ad ka
  obtain ⟨x,y,S,T,rx,ry,pair',bx,_,xs,yt,s,t,_⟩ :=
    realizePayloads H hw ka ki ij left right raw raw
      (fun _ _ _ => Iff.rfl) gf gg gh
  have xx := (data.raw x).mpr rx
  have yx := (data.raw y).mpr ry
  obtain ⟨J,xj⟩ := total data.family xx
  obtain ⟨J',yj⟩ := total data.family yx
  have old : ReadDiagrams w a L W P A G K M C E Q X B D₀ x J₀ J :=
    ⟨data.toFixedBank,hw,ha,lad,tw,dj,xj⟩
  have dgm : ReadDiagrams w a L W P A G K M C E Q X B x y J J' :=
    ⟨data.toFixedBank,hw,ha,lad,tw,xj,yj⟩
  have simple : SimplePrefix E J k := fun b bk r br =>
    good b r ((old.commonRead H ka bx b bk r).mpr br)
  have coin (m n z : V) (mz : rel x k m z) (nz : rel y k n z) : SharedIndex c₀ c₁ m n :=
    (s.coincidence left.common right.common t fi fg fh gh' ((rx.readCell xs).mp mz)
      ((ry.readCell yt).mp nz)).mp rfl
  have coin' (n m z : V) (nz : rel y k n z) (mz : rel x k m z) : SharedIndex c₁ c₀ n m := by
    obtain ⟨r,rm,rn⟩ := coin m n z mz nz
    exact ⟨r,rn,rm⟩
  refine ⟨x,y,J,J',S,T,xx,yx,xj,yj,pair',simple,xs,yt,s.distinct left.common fi gi fg,
    t.distinct right.common fi hi fh,?_,dgm.splitTests H data ka left right split pair' simple
      (left.common.privateWitness hw ka rx coin) (right.common.privateWitness hw ka ry coin')⟩
  intro m n
  constructor
  · intro node
    obtain ⟨_,mw,nw⟩ := dgm.extent node
    obtain ⟨u,mu⟩ := rx.cellAt ka mw
    obtain ⟨v,nv⟩ := ry.cellAt ka nw
    exact coin m n u mu ((dgm.reflectCell H ka pair'.1 simple node mu nv).symm ▸ nv)
  · intro sh
    have mw : m ∈ w := by
      obtain ⟨_,rm,_⟩ := sh
      exact (typed left.common.labels rm).2
    obtain ⟨u,mu⟩ := rx.cellAt ka mw
    exact dgm.commonCell H ka pair'.1 (sh.sameParent left.common right.common) mu
      ((pair'.2.1 m n sh u).mp mu)


end IU4102.Native
