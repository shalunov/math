import S4104Descent
import IU4103SimultaneousAttainment
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
namespace IU4104.Successive
open IU4102 IU4103 IU4103.Form IU4101 IU4102.Native
universe u
variable {V : Type u} [Membership V V]
variable {w a L C E Q θ K P X O R p F b D j m i t Y U A z o : V}

/-- A raw presentation over a possibly different, specially spaced ladder.
The E used for pair types belongs to that raw diagram. The transported
P and p below belong to the requested tower instead. -/
def Hardware (w a X O R B E : V) :=
  ∃ L C Q W P A G K M F' Y q z, ladder w a L ∧ tower w a L C E Q ∧
    z ∈ w ∧ void z ∧ (∀ i n r, rel L i n r → TripleRank w a z r) ∧
    FixedDiagram w a L C E Q W P A G K M X B F' R Y q O

theorem hardwareExists (H : ZF V) (hw : omega w) (ad : AD w) (ha : ord a)
    (pa : ¬void a) (cnt : emb (el a) (el w)) :
    ∃ X O R B E, Hardware w a X O R B E ∧
      (PairRecoding w a X O R B E ↔ Simultaneous w X O R a) ∧
      ∃ t, ClassMap X R a t ∧ (∀ x A, val t x A → rawClass X R a x A) ∧
        ∀ θ F, ord θ → MapList X R a θ F →
          ∀ l r, RawChart w X l r → JointReindexing w R a l r →
            ConstantWindow w X F t l r := by
  obtain ⟨L,C,E,Q,W,P,A,G,K,M,X,B,F',R,Y,q,O,z,I,N,z₀,i₁,i₂,i₃,t,b,p,S,
    lad,tw,zw,hz,tr,raw,_,_,_,_,_,_,pr,g,_,gt,rt,win,iff',_⟩ :=
    allHeightDiagram H hw ad ha pa cnt
  refine ⟨X,O,R,B,E,⟨L,C,Q,W,P,A,G,K,M,F',Y,q,z,lad,tw,zw,hz,tr,raw⟩,
    iff',t,⟨gt,?_⟩,rt,win⟩
  intro x y hx hy
  obtain ⟨A,xa⟩ := total gt hx
  obtain ⟨D,yd⟩ := total gt hy
  obtain ⟨u,xu⟩ := total pr.quotient hx
  obtain ⟨v,yv⟩ := total pr.quotient hy
  rw [kerEq gt xa yd]
  constructor
  · rintro rfl
    exact ((rt _ _ xa y).mp ((rt _ _ yd y).mpr ⟨hy,(topKernel g pr yv yv).mpr rfl⟩)).2
  intro e
  have eq := (topKernel g pr xu yv).mp e
  refine ext H fun h => (rt _ _ xa h).trans (Iff.trans (and_congr_right ?_) (rt _ _ yd h).symm)
  intro hh
  obtain ⟨k,hk⟩ := total pr.quotient hh
  rw [topKernel g pr xu hk,topKernel g pr yv hk,eq]

variable {B E₀ : V}
/-- The choice of P, p is made before θ or K. These are the genuine
all-height geometric witnesses, transported together on the same X. -/
structure Carrier (w a Q X O R B E₀ P p : V) : Prop where
  raw : Hardware w a X O R B E₀
  geometry : PrefixGeometry Q a P
  attained : Attained Q P a
  presentation : Presentation w X O R a Q P p

theorem Hardware.onLadder (H : ZF V) (hw : omega w) (ad : AD w) (ha : ord a)
    (pa : ¬void a) (cnt : emb (el a) (el w))
    (raw : Hardware w a X O R B E₀) (lad : ladder w a L) (tw : tower w a L C E Q) :
    ∃ P p, Carrier w a Q X O R B E₀ P p := by
  obtain ⟨L₀,C₀,Q₀,W,P₀,A,G,K,M,F',Y,q,z,l₀,t₀,zw,hz,tr,d⟩ := raw
  obtain ⟨b,u,S,_,_,pr,geo,att⟩ := d.allHeightGeometry H hw ad ha pa cnt l₀ t₀ zw hz tr
  obtain ⟨P,p,g,h,r⟩ := transportPrefixGeometry H hw ha l₀ lad t₀ tw cnt geo att pr
  exact ⟨P,p,⟨⟨L₀,C₀,Q₀,W,P₀,A,G,K,M,F',Y,q,z,l₀,t₀,zw,hz,tr,d⟩,g,h,r⟩⟩

theorem Carrier.assign (H : ZF V) (hw : omega w) (ha : ord a)
    (c : Carrier w a Q X O R B E₀ P p)
    (obs : Observations Q a θ K) :
    ∃ D b F T, Readers X R Q a θ K p D b F ∧ OnClasses θ K b T ∧
      (ClassPairs a X R B E₀ F → ∃ j m, CutPullback Q a P θ K j m ∧
        ∃ t, ClassMap X R a t ∧ Square X R a Q p t b m ∧
          ∀ i f k, val F i f → (val j i k ↔ SplitCut a X R t f k)) := by
  have dom : internal (row Q a) := by
    obtain ⟨Y,y⟩ := rangeSetExists H p
    exact ⟨Y,fun v => ((y Y).mpr rfl v).trans
      ⟨fun ⟨_,xv⟩ => (typed c.presentation.quotient xv).2,c.presentation.surj v⟩⟩
  obtain ⟨D,b,F,r⟩ := readersExist H c.geometry c.presentation dom θ K
  obtain ⟨T,g⟩ := r.lift H
  obtain ⟨L₀,C₀,Q₀,W,S,A,G,K₀,M,F',Y,q,z,l₀,t₀,_,_,_,d⟩ := c.raw
  exact ⟨D,b,F,T,r,g,r.pullbackOfPairs H hw ha l₀ t₀ d c.geometry c.presentation obs⟩

/-- A join site for an independently proved paired producer. This
implication is conditional. The input mentions neither the given K
nor θ, and needs no supplied geometry, intervals or cuts. -/
theorem joinPairedProducer
    (paired : ZF V → ∀ w a : V, omega w → AD w → ord a →
      ¬void a → emb (el a) (el w) → ∃ X O R B E, Hardware w a X O R B E ∧
        PairRecoding w a X O R B E) : Printed V := by
  apply conditionalOnReturnedCuts
  intro H w a L C E Q hw ad ha pa cnt lad tw θ K ot obs
  obtain ⟨X,O,R,B,E₀,d,h⟩ := paired H w a hw ad ha pa cnt
  obtain ⟨P,p,c⟩ := d.onLadder H hw ad ha pa cnt lad tw
  obtain ⟨D,b,F,T,r,_,pull⟩ := c.assign H hw ha obs
  obtain ⟨j,m,k,_⟩ := pull (classPairsFromRecoding r.list ot h)
  exact ⟨P,j,m,c.geometry,c.attained,k⟩

end IU4104.Successive
