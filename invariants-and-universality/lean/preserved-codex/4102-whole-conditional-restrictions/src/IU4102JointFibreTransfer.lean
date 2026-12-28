import IU4102JointFibreBranch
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

def JointFibre (w u v P D x : V) : Prop :=
  ∀ r y d, r ∈ P → val u r x → val v r y → d ∈ w →
    ∃ s t, s ∈ P ∧ val u s x ∧ val v s t ∧ SameWord y t d ∧ Passes w D t

theorem StreamProduct.fibres (H : ZF V) (hw : omega w) (ad : AD w)
    (prod : StreamProduct w u v) (closed : ClosedCodes w P)
    (live : ∃ x, x ∈ P) (left : Spread w u P) (right' : Spread w v P)
    (tests : RealTests w D) :
    ∃ A, RealTests w A ∧ ∀ x, Passes w A x → JointFibre w u v P D x := by
  obtain ⟨g,glob,run,exact'⟩ := greedyMap H hw P
  obtain ⟨f,first,rf⟩ := left.project H hw closed live prod.openProjection glob run
  obtain ⟨h,last,rh⟩ := right'.project H hw closed live prod.swap.openProjection glob run
  obtain ⟨T,gt,check⟩ := doubleTests H hw tests last last
  obtain ⟨A,ga,get⟩ := first.fibreDense H hw ad gt
  refine ⟨A,ga,?_⟩
  intro x px r y d rp rx ry dw
  have eq := exact' r (closed.1 r rp) rp
  obtain ⟨b,bw,cont⟩ := last.continuous _ _ _ ((rh _ _).mpr ⟨r,eq,ry⟩) dw
  obtain ⟨l,lx,rl,pl⟩ := get x px _ _ ((rf _ _).mpr ⟨r,eq,rx⟩) bw
  obtain ⟨s,ls,sx⟩ := (rf _ _).mp lx
  obtain ⟨t,st⟩ := total prod.snd (typed glob ls).2
  have lt := (rh _ _).mpr ⟨s,ls,st⟩
  have sp := closed.2 s (typed glob ls).2 (((run _ _).mp ls).2.approx H hw closed.1 live)
  exact ⟨s,t,sp,sx,st,cont _ _ lt rl,(check _ _ _ lt lt pl).1⟩

def FullSection (w I z o k h f V₀ V₁ D x : V) : Prop :=
  ∀ r Y Z d, val V₀ r Y → val V₁ r Z → LabelRead w I z o k h Y x →
    LabelRead w I z o k f Z x → d ∈ w →
    ∃ s Y' Z', maps s w w ∧ SameWord r s d ∧ Passes w D s ∧ val V₀ s Y' ∧ val V₁ s Z' ∧
      LabelRead w I z o k h Y' x ∧ LabelRead w I z o k f Z' x

theorem OpenTypedChart.fullSections (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (ad : AD w)
    (chart : PhysicalChart w a I z o N X p) (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) (ka : k ∈ a) (zk : void k) (prod : StreamProduct w u v)
    (ki : succ k i) (ij : succ i j) (mid : SharedLabels w a L W k c₀ True)
    (gh : WingLabels w c₃ c₀ f g h) (gf : maps f w w) (fi : inj f) (fg : ApartRows f g) (tests : RealTests w D) :
    ∃ A, RealTests w A ∧ ∀ x, maps x w w → Passes w A x →
      FullSection w I z o k h f V₀ V₁ D x := by
  obtain ⟨P,dom⟩ := tieDomain H w I z o k h f V₀ V₁ u v
  have closed := dom.closed H hw num bank chart full ka zk prod gh.labels gf
  have cover := dom.cover H hw num chart full ka prod ki ij mid gh gf
  have left := dom.left H hw num bank chart full ka zk prod ki ij mid gh gf fi
  have right' := dom.right H hw num bank chart full ka zk prod gh gf fi fg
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

end IU4102.Native
