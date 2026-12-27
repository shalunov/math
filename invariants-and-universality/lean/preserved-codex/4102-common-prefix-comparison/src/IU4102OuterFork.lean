import IU4102CompareWing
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

def Separate (X R B E k x y : V) : Prop :=
  (∃ J J', val B x J ∧ val B y J' ∧ ∀ m n, ¬ SameNode E J J' k m n) ∧
  ForkAt X R B E k x y

theorem FixedDiagram.outerFork (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q) (num : PairNumbering w I z o) (ka : k ∈ a)
    (l : SplitChart w I z o a D₀ k h₀ X u₀) (r' : SplitChart w I z o a D₁ k h₁ X u₁)
    (apart : ApartRows h₀ h₁)
    (dj : val B D₀ J₀) (good : SimplePrefix E J₀ k) (seed : RawBelow D₀ D₁ k)
    (vx : val u₀ t x) (vy : val u₁ t y) (free : FreeColumns w I z o t) :
    Separate X R B E k x y := by
  have xx := (typed l.chart vx).2
  have yx := (typed r'.chart vy).2
  obtain ⟨J,xj⟩ := total data.family xx
  obtain ⟨J',yj⟩ := total data.family yx
  have old : ReadDiagrams w a L W P A G K M C E Q X B D₀ x J₀ J :=
    ⟨data.toFixedBank,hw,ha,lad,tw,dj,xj⟩
  have dgm : ReadDiagrams w a L W P A G K M C E Q X B x y J J' :=
    ⟨data.toFixedBank,hw,ha,lad,tw,xj,yj⟩
  have simple : SimplePrefix E J k := fun b bk r br =>
    good b bk r ((old.commonRead H ka (l.before H vx) b bk r).mpr br)
  have pre := (l.before H vx).symm.trans (seed.trans (r'.before H vy))
  have dis (m n : V) (node : SameNode E J J' k m n) : False := by
    obtain ⟨_,mw,nw⟩ := dgm.extent node
    obtain ⟨b,mb⟩ := total l.slots mw
    obtain ⟨d,nd⟩ := total r'.slots nw
    obtain ⟨u,mu⟩ := dgm.lraw.cellAt ka mw
    obtain ⟨v,nv⟩ := dgm.swap.lraw.cellAt ka nw
    have eq := (l.coincidence H hw num ka r' vx vy free mb nd mu nv).mp
      (dgm.reflectCell H ka pre simple node mu nv)
    exact apart m n b mb (eq.symm ▸ nd)
  obtain ⟨s,sw,_⟩ := hw.1.1
  have notL (cov : CoversSlots w E J J' k) : False := by
    obtain ⟨n,sn⟩ := cov s sw
    exact dis s n sn
  refine ⟨⟨J,J',xj,yj,dis⟩,⟨xx,yx,dgm.commonPrefix H data ka pre,
    fun eq => notL ((dgm.cuts data ka).mp eq).1⟩,fun inc => notL ((dgm.covers ka).mp inc),?_⟩
  intro inc
  obtain ⟨n,sn⟩ := (dgm.swap.covers ka).mp inc s sw
  exact dis n s (dgm.swap.symm H sn)


end IU4102.Native
