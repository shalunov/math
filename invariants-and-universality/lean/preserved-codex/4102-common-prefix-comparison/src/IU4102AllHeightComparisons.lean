import IU4102PatternComparison
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]



/-- The numbering and the dense tests for distinct split data work across
all heights in the chosen diagram. The table for an observer family ranges
over all its charts. The final implication retains the canonization input. -/
theorem allHeightComparisons (H : ZF V) {w a : V} (hw : omega w) (ad : AD w)
    (ha : ord a) (pa : ¬ void a) (cnt : emb (el a) (el w)) :
    ∃ L C E Q W P A G K M X B F' R Y q O z I N z₀ i₁ i₂ i₃ t b p S J z' o D,
      ladder w a L ∧ tower w a L C E Q ∧ z ∈ w ∧ void z ∧
      (∀ i n r, rel L i n r → TripleRank w a z r) ∧
      FixedDiagram w a L C E Q W P A G K M X B F' R Y q O ∧
      CoordinatePlan w a I N z₀ i₁ i₂ i₃ ∧
      (∀ j U, val O j U ↔ j ∈ w ∧ IndexedRawCylinder X I N z₀ i₁ i₂ i₃ j U) ∧
      InfiniteUpper w a X R C E ∧ InfiniteLower w a X R C E ∧
      ModelBijection (el Y) (row Q a) b ∧
      (∀ x y, val p x y ↔ ∃ r, val q x r ∧ val b r y) ∧
      Presentation w X O R a Q S p ∧ PrefixGeometry Q a S ∧ Attained Q S a ∧
      graph t (el X) (cls (el X) (meet R a)) ∧
      (∀ x D, val t x D → rawClass X R a x D) ∧
      (∀ k, k ∈ a → ∀ p₀ p₁ l₀ l₁ : Prop, p₀ ∨ p₁ →
        PairSystem w a L W X O R B E k p₀ p₁ l₀ l₁) ∧
      (∀ θ F₀, ord θ → MapList X R a θ F₀ →
        ∀ l r, RawChart w X l r → IndexWindows w a L W l r →
          OrbitWindow w a L W X F₀ t l r) ∧
      PairNumbering w J z' o ∧ RealTests w D ∧
      (∀ x, maps x w w → (Passes w D x ↔ FreeColumns w J z' o x)) ∧
      (∀ θ F₀, ord θ → MapList X R a θ F₀ →
        ∃ Z U T, ChartTable w X θ F₀ t Z U T ∧
          FullComparison w a L W X O R B E J z' o θ F₀ t T D) ∧
      (PairRecoding w a X O R B E ↔ Simultaneous w X O R a) ∧
      (Simultaneous w X O R a →
        (∀ θ T N', ord θ → legal Q a θ T N' → ∃ j m, CutPullback Q a S θ N' j m) ∧
        (∃ L', ladder w a L') ∧
        ∀ L', ladder w a L' → (∃ C' E' Q', tower w a L' C' E' Q') ∧
          ∀ C' E' Q', tower w a L' C' E' Q' →
            ∀ θ T U, ord θ → rules T θ → sub U θ → bounds Q' a θ T U) := by
  obtain ⟨L,C,E,Q,W,P,A,G,K,M,X,B,F',R,Y,q,O,z,I,N,z₀,i₁,i₂,i₃,t,b,p,S,
      lad,tw,zw,zz,tr,data,plan,read,upper,lower,bij,bp,pres,geom,att,gt,rt,
      pairs,_,_,win,crit,down⟩ := allHeightPairSystems H hw ad ha pa cnt
  obtain ⟨J,z',o,num⟩ := pairNumberingExists H hw ad
  obtain ⟨D,tests,test⟩ := trialTests H hw num
  have obs : RawObservations w a X O I N z₀ i₁ i₂ i₃ := ⟨plan,data.basis,read⟩
  refine ⟨L,C,E,Q,W,P,A,G,K,M,X,B,F',R,Y,q,O,z,I,N,z₀,i₁,i₂,i₃,t,b,p,S,J,z',o,D,
    lad,tw,zw,zz,tr,data,plan,read,upper,lower,bij,bp,pres,geom,att,gt,rt,pairs,
    win,num,tests,test,?_,crit,down⟩
  intro θ F₀ _ ls
  obtain ⟨Z,U,T,table⟩ := chartTable H w X θ F₀ t
  exact ⟨Z,U,T,table,data.fullComparison H hw ha lad tw num ad obs ls gt rt table tests test⟩


end IU4102.Native
