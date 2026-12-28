import IU4102SectionSpectrum
import IU4102JointGoodSection
import IU4102TaggedResidual
import IU4102ResidualVector
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W X O R B E I z o N θ F₀ t T S p u v J k p₀ p₁ C Q P A G K M F' Y q e : V}
variable {Z N₀ z₀ i₁ i₂ i₃ z₁ x y D₀ D₁ g : V}

theorem ResidualVector.sections (H : ZF V) (hw : omega w) (ad : AD w)
    (pair' : IndependentChart w X p u v S g p₀ p₁)
    (vector : ResidualVector w F₀ t J k p₀ p₁) :
    ∃ D, RealTests w D ∧ ∀ x, maps x w w → Passes w D x → SpectrumSection w S p t F₀ J k x := by
  obtain ⟨T,tt,read⟩ := vector
  have prod := pair'.splice.product
  obtain ⟨D,td,sect⟩ := prod.sections H hw ad tt
  refine ⟨D,td,?_⟩
  intro x gx pass
  obtain ⟨U,tu,fiber⟩ := sect x gx pass
  refine ⟨U,tu,?_⟩
  intro l y gl ok xy i f b D₀ D₁ fi ib xd yd
  obtain ⟨r,rx,rl⟩ := prod.pair x l gx gl
  exact read r i f b D₀ D₁ ((fiber r l rx rl).mp ok) fi ib
    ((pair'.fst _ _).mpr ⟨x,rx,xd⟩)
    ((pair'.snd _ _).mpr ⟨y,(pair'.splice.atPair rx rl).mpr xy,yd⟩)

/-- One residual domain of single tapes, with the full residual vector
on sections over each passing tape at *every* cut below a. -/
theorem ObserverDisagreement.rankedSections (H : ZF V) (hw : omega w)
    (ad : AD w) (ha : ord a) (cnt : emb (el a) (el w))
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (oθ : ord θ) (ls : MapList X R a θ F₀)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D)
    (obs : ObserverDisagreement w a L W X O R B E I z o N θ F₀ t T S p u v J) :
    ∃ D, RealTests w D ∧ ∀ x, maps x w w → Passes w D x →
      FreeColumns w I z o x ∧ ∀ k, k ∈ a → RankedSection w I z o N p t F₀ J k x := by
  obtain ⟨A',ta,all'⟩ := taggedResidual H hw ad cnt prod
    (RankedSection w I z o N p t F₀ J) (rankedSectionF 2 3 4 5 6 7 8 9 10 1 0)
    (push w (push I (push z (push o (push N (push p (push t (push F₀ fun _ => J))))))))
    (by intros; simp only [rankedSectionS,push]) (by
      intro k ka
      obtain ⟨S',g,l,r,mask,ind,vec⟩ :=
        obs.independentVector H hw ad ha data lad tw num bank chart oθ ls gt rt ka
      obtain ⟨D,td,sect⟩ := vec.sections H hw ad ind
      exact ⟨D,td,fun x gx px => ⟨S',mask,sect x gx px⟩⟩)
  obtain ⟨B',tb,free⟩ := trialTests H hw num
  obtain ⟨D,td,read⟩ := intersectTests H hw ta tb
  exact ⟨D,td,fun x gx px =>
    ⟨(free x gx).mp ((read x).mp px).2,all' x gx ((read x).mp px).1⟩⟩

/-- Two different section witnesses are allowed. Transport the two
residual tails over equivalent injective prefixes together. -/
theorem RankedSection.transport (H : ZF V) (hw : omega w) (ad : AD w) (ha : ord a)
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (raw : RawObservations w a X O Z N₀ z₀ i₁ i₂ i₃)
    (zz : void z₁) (tr : ∀ l n r, rel L l n r → TripleRank w a z₁ r)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (ka : k ∈ a) (xd : val p x D₀) (yd : val p y D₁)
    (fx : FreeColumns w I z o x) (fy : FreeColumns w I z o y)
    (sx : RankedSection w I z o N p t F₀ J k x)
    (sy : RankedSection w I z o N p t F₀ J k y)
    (same : meet R k D₀ D₁) :
    ∃ b d T₀ T₁, val p b T₀ ∧ val p d T₁ ∧
      TapeSpectrum p t F₀ J k x b ∧ TapeSpectrum p t F₀ J k y d ∧
      Reindexed w a L W T₀ T₁ ∧ meet R a T₀ T₁ := by
  obtain ⟨S₀,h₀,s₀⟩ := sx
  obtain ⟨S₁,h₁,s₁⟩ := sy
  have eq : S₀ = S₁ := ext H fun j => (h₀ j).trans (h₁ j).symm
  subst S₁
  obtain ⟨U,u₀,x₀⟩ := s₀.target H
  obtain ⟨V',v₀,y₀⟩ := s₁.target H
  obtain ⟨D,dx,dy,left,right⟩ := jointGoodSection H hw u₀ v₀
  obtain ⟨l,r,b,d,T₀,T₁,hb,hd,pb,pd,bt,dt,move,top⟩ :=
    data.goodCompletions H hw ha lad tw ad raw zz tr num bank chart h₀ ka xd yd fx fy dx dy same
  exact ⟨b,d,T₀,T₁,bt,dt,x₀ b (left l b hb pb),y₀ d (right r d hd pd),move,top⟩

def CommonAgreement (X R t F₀ J w D : V) : Prop :=
  ∀ x y, x ∈ X → y ∈ X → Passes w D x → Passes w D y →
    ∀ i f b, val F₀ i f → val J i b → meet R b x y → Observed t f x y

/-- Single-tower agreement on the original diagram carrier. One internal
domain works for every ordinal index and all cuts, including a itself. -/
theorem ObserverDisagreement.commonAgreement (H : ZF V) (hw : omega w)
    (ad : AD w) (ha : ord a) (cnt : emb (el a) (el w))
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (raw : RawObservations w a X O Z N₀ z₀ i₁ i₂ i₃)
    (zz : void z₁) (tr : ∀ l n r, rel L l n r → TripleRank w a z₁ r)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (oθ : ord θ) (ls : MapList X R a θ F₀)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D)
    (obs : ObserverDisagreement w a L W X O R B E I z o N θ F₀ t T S p u v J) :
    ∃ D, DiagramTests w I z o N X D ∧ CommonAgreement X R t F₀ J w D := by
  obtain ⟨U,tu,all'⟩ :=
    obs.rankedSections H hw ad ha cnt data lad tw num bank chart prod oθ ls gt rt
  obtain ⟨D,td,read⟩ := chart.residualDiagrams H hw num bank ad tu
  refine ⟨D,td,?_⟩
  intro D₀ D₁ dx dy pd pt i f b fi ib same
  have gf := ls.2 i f fi
  rcases (typed obs.ranks ib).2 with ba|rfl
  · obtain ⟨x,xd,px⟩ := read D₀ dx pd
    obtain ⟨y,yd,py⟩ := read D₁ dy pt
    obtain ⟨fx,sx⟩ := all' x (typed chart.fn xd).1 px
    obtain ⟨fy,sy⟩ := all' y (typed chart.fn yd).1 py
    obtain ⟨l,r,T₀,T₁,lt,rt',left,right,_,top⟩ :=
      (sx b ba).transport H hw ad ha data lad tw raw zz tr num bank chart ba xd yd fx fy (sy b ba) same
    have bridge := observedTop H data gt rt gf (typed chart.fn lt).2 (typed chart.fn rt').2 top
    exact observedJoin gt gf
      (observedChain gt gf ((left i f b D₀ T₀ fi ib xd lt).mpr (.inr rfl)) bridge)
      ((right i f b D₁ T₁ fi ib yd rt').mpr (.inr rfl))
  exact observedTop H data gt rt gf dx dy same

#print axioms ObserverDisagreement.rankedSections
#print axioms RankedSection.transport
#print axioms ObserverDisagreement.commonAgreement
end IU4102.Native
