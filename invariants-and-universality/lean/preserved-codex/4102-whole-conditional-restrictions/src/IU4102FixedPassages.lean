import IU4102VectorPassages
import IU4102AgreementInjection
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W X O R B E C Q P A G K M F' Y q z₁ Z N₀ z₀ i₁ i₂ i₃ θ F₀ : V}

structure PhysicalFamily (w a L W X O R B E θ F₀ t I z o e N h u v T S J U D : V) : Prop where
  classes : graph t (el X) (cls (el X) (meet R a))
  read : ∀ x Z, val t x Z → rawClass X R a x Z
  numbering : PairNumbering w I z o
  bank : ColumnBank w a I z o e N
  chart : PhysicalChart w a I z o N X h
  product : StreamProduct w u v
  disagreement : ObserverDisagreement w a L W X O R B E I z o N θ F₀ t T S h u v J
  tests : DiagramTests w I z o N X U
  agreement : CommonAgreement X R t F₀ J w U
  splices : UniformSplices w a I z o N h u v t F₀ J U D
  passages : VectorPassages w a L W X O R B E I z o N θ F₀ t T S h u v J U D

/-- Work over a prescribed raw plan, in particular the one used by
single-diagram fusion. The raw carrier, relations and basis stay fixed. -/
theorem FixedDiagram.physicalFamily (H : ZF V) (hw : omega w) (ad : AD w)
    (ha : ord a) (cnt : emb (el a) (el w))
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (raw : RawObservations w a X O Z N₀ z₀ i₁ i₂ i₃)
    (zz : void z₁) (tr : ∀ l n r, rel L l n r → TripleRank w a z₁ r)
    (ht : ord θ) (ls : MapList X R a θ F₀) :
    ∃ t I z o e N h u v T S J U D,
      PhysicalFamily w a L W X O R B E θ F₀ t I z o e N h u v T S J U D := by
  have eq := data.equivalence (u := a) (D := X) (fun _ h' => h') (fun _ h' => h')
  obtain ⟨t,gt,_,_,rt⟩ := classGraph H eq.1 eq.2.1 eq.2.2
  obtain ⟨I,z,o,num⟩ := pairNumberingExists H hw ad
  obtain ⟨S,ts,free⟩ := trialTests H hw num
  obtain ⟨e,N,bank⟩ := columnBank H hw num cnt
  obtain ⟨h,chart⟩ := physicalChart H hw num bank data.raw
  obtain ⟨u,v,prod⟩ := actualStreamProduct H hw ad
  obtain ⟨_,_,T,table⟩ := chartTable H w X θ F₀ t
  have full := data.fullComparison H hw ha lad tw num ad raw ls gt rt table ts free
  obtain ⟨J,dis⟩ :=
    data.observerDisagreement H hw ha lad tw ad raw zz tr num bank chart prod gt rt ls free T
  have trees : AddressTrees w a L W := ⟨hw,ha,lad,data.spaced,data.words⟩
  have inc := data.observerIncidence H hw ha lad tw ad num bank chart gt rt ls full dis
  have pass := (inc.windows H trees ad num bank chart).passing H trees ad num bank chart
  obtain ⟨U,tu,agree⟩ :=
    dis.commonAgreement H hw ad ha cnt data lad tw raw zz tr num bank chart prod ht ls gt rt
  obtain ⟨D,sp⟩ := dis.uniformSplices H hw ad ha cnt data lad tw num bank chart prod ht ls gt rt tu
  exact ⟨t,I,z,o,e,N,h,u,v,T,S,J,U,D,gt,rt,num,bank,chart,prod,dis,tu,agree,sp,
    pass.vectorPassages H trees zz tr num bank chart data lad tw ad gt rt ls sp⟩

#print axioms FixedDiagram.physicalFamily
end IU4102.Native
