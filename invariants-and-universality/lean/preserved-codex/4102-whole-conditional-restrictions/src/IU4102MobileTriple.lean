import IU4102NewTriple
import IU4102CommonTransport
import IU4102OuterSections
import IU4102CommonActions
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W P A G K M C E Q X B F' R Y O I z o e N q p k i j u v S' g D
  c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ p₄ p₅ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ : V}
variable {priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop}

/-- One outer test list supports an arbitrary later demand on a common
prefix stream. The two moves agree below the split by simplicity, so
their transported prefixes splice into the original outer test space
without changing any of the three source suffixes. -/
theorem IndependentChart.mobileTriple (H : ZF V) (trees : AddressTrees w a L W)
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ad : AD w)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (tests : RealTests w D) :
    ∃ A', RealTests w A' ∧ ∀ D₀ D₁ D₂,
      TripleCore w a L W X B E I z o N k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ →
      MeetsByIndex w a L W p₄ p₅ A' D₀ D₁ → ∀ B', RealTests w B' →
      ∃ x Z Y₀ Y₁ Y₂, Passes w B' x ∧ val p x Z ∧
        TripleCore w a L W X B E I z o N k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ Y₀ Y₁ Y₂ ∧
        MeetsByIndex w a L W p₄ p₅ D Y₀ Y₁ ∧ RawBelow Z Y₀ k ∧ RawBelow Z Y₁ k ∧
        RawBelow Z Y₂ k ∧ RawAfter a D₀ Y₀ k ∧ RawAfter a D₁ Y₁ k ∧ RawAfter a D₂ Y₂ k := by
  have hw := trees.nats
  have ha := trees.height
  have ka := ha.1 _ ia _ (succMem ki)
  obtain ⟨A',ta,get⟩ := pair'.outerSections H hw ha ad num bank chart mask ka tests
  obtain ⟨F,tf,trial⟩ := trialTests H hw num
  refine ⟨A',ta,?_⟩
  rintro D₀ D₁ D₂ tri ⟨r,l,m,_,ok,rl,rm,⟨U₀,fl⟩,U₁,fm⟩ B' tb
  obtain ⟨pre,S,ts,replace⟩ := get r l m ok rl rm
  have agree := tri.seed.commonActions H data hw ha lad tw ka fl fm pre
  obtain ⟨Q',tq,both'⟩ := intersectTests H hw tb tf
  obtain ⟨x,y,Z,T,px,py,xz,yt,m₀,T',m₁,tt'⟩ :=
    commonTransport H trees num bank chart ad ka fl fm agree tq ts
  obtain ⟨bx,fx⟩ := (both' x).mp px
  have free := (trial x (typed chart.fn xz).1).mp fx
  obtain ⟨Y₀,Y₁,Y₂,core,h₀,h₁,h₂,t₀,t₁,t₂⟩ :=
    tri.reprefix H trees data lad tw num bank chart mask pair' ki ij ia pat xz free
  obtain ⟨s,l',m',pass,sl,sm,hl,hm,tl,tm⟩ := replace y T yt py
  have move₀ := m₀.splice fl ((chart.space _).mp core.seed.in₀)
    ((chart.space _).mp (typed pair'.graphs.1 sl).2) h₀ hl t₀ tl
  have move₁ := m₁.splice fm ((chart.space _).mp core.seed.in₁)
    ((chart.space _).mp (typed pair'.graphs.2 sm).2) h₁ (tt'.symm.trans hm) t₁ tm
  exact ⟨x,Z,Y₀,Y₁,Y₂,bx,xz,core,
    ⟨s,l',m',(typed pair'.graphs.1 sl).1,pass,sl,sm,⟨U₀,move₀⟩,U₁,move₁⟩,
    h₀,h₁,h₂,t₀,t₁,t₂⟩

#print axioms IndependentChart.mobileTriple
end IU4102.Native
