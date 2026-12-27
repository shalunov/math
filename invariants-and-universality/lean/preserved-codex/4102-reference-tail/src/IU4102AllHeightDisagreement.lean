import IU4102ObserverDisagreement
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]



/-- The whole independent comparison is on the original diagram.
The other patterns have a three-test obstruction on every seed and
direct endpoint coverage on a suitable seed when the split is final.
The downstream consequences still require simultaneous canonization. -/
theorem allHeightDisagreement (H : ZF V) {w a : V} (hw : omega w) (ad : AD w)
    (ha : ord a) (pa : ¬ void a) (cnt : emb (el a) (el w)) :
    ∃ L C E Q W P A G K M X B F' R Y q O z I N z₀ i₁ i₂ i₃ t b p S J z' o D e N' h u v,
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
      ColumnBank w a J z' o e N' ∧ PhysicalChart w a J z' o N' X h ∧ StreamProduct w u v ∧
      (∀ θ F₀, ord θ → MapList X R a θ F₀ →
        ∃ Z U T j, ChartTable w X θ F₀ t Z U T ∧
          FullComparison w a L W X O R B E J z' o θ F₀ t T D ∧
          ObserverDisagreement w a L W X O R B E J z' o N' θ F₀ t T D h u v j) ∧
      (PairRecoding w a X O R B E ↔ Simultaneous w X O R a) ∧
      (Simultaneous w X O R a →
        (∀ θ T N', ord θ → legal Q a θ T N' → ∃ j m, CutPullback Q a S θ N' j m) ∧
        (∃ L', ladder w a L') ∧
        ∀ L', ladder w a L' → (∃ C' E' Q', tower w a L' C' E' Q') ∧
          ∀ C' E' Q', tower w a L' C' E' Q' →
            ∀ θ T U, ord θ → rules T θ → sub U θ → bounds Q' a θ T U) := by
  obtain ⟨L,C,E,Q,W,P,A,G,K,M,X,B,F',R,Y,q,O,z,I,N,z₀,i₁,i₂,i₃,t,b,p,S,J,z',o,D,
      lad,tw,zw,zz,tr,data,plan,read,upper,lower,bij,bp,pres,geom,att,gt,rt,pairs,
      win,num,tests,test,comp,crit,down⟩ := allHeightComparisons H hw ad ha pa cnt
  have obs : RawObservations w a X O I N z₀ i₁ i₂ i₃ := ⟨plan,data.basis,read⟩
  obtain ⟨e,N',bank⟩ := columnBank H hw num cnt
  obtain ⟨h,chart⟩ := physicalChart H hw num bank data.raw
  obtain ⟨u,v,prod⟩ := actualStreamProduct H hw ad
  refine ⟨L,C,E,Q,W,P,A,G,K,M,X,B,F',R,Y,q,O,z,I,N,z₀,i₁,i₂,i₃,t,b,p,S,J,z',o,D,e,N',h,u,v,
    lad,tw,zw,zz,tr,data,plan,read,upper,lower,bij,bp,pres,geom,att,gt,rt,pairs,
    win,num,tests,test,bank,chart,prod,?_,crit,down⟩
  intro θ F₀ ordθ ls
  obtain ⟨Z,U,T,table,full⟩ := comp θ F₀ ordθ ls
  obtain ⟨j,dis⟩ := data.observerDisagreement H hw ha lad tw ad obs zz tr num bank chart prod
    gt rt ls test T
  exact ⟨Z,U,T,j,table,full,dis⟩

end IU4102.Native
