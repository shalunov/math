import IU4102ObserverHomogeneity
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]



/-- A single carrier at each positive internally countable height.
All geometry and the local ordered-window theorem precede the final
implication. The hypothesis of that implication remains open. -/
theorem allHeightDiagram (H : ZF V) {w a : V} (hw : omega w) (ad : AD w)
    (ha : ord a) (pa : ¬ void a) (cnt : emb (el a) (el w)) :
    ∃ L C E Q W P A G K M X B F' R Y q O z I N z₀ i₁ i₂ i₃ t b p S,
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
      (∀ θ F₀, ord θ → MapList X R a θ F₀ →
        ∀ l r, RawChart w X l r → JointReindexing w R a l r →
          ConstantWindow w X F₀ t l r) ∧
      (PairRecoding w a X O R B E ↔ Simultaneous w X O R a) ∧
      (Simultaneous w X O R a →
        (∀ θ T N', ord θ → legal Q a θ T N' → ∃ j m, CutPullback Q a S θ N' j m) ∧
        (∃ L', ladder w a L') ∧
        ∀ L', ladder w a L' → (∃ C' E' Q', tower w a L' C' E' Q') ∧
          ∀ C' E' Q', tower w a L' C' E' Q' →
            ∀ θ T U, ord θ → rules T θ → sub U θ → bounds Q' a θ T U) := by
  obtain ⟨L,C,E,Q,W,P,A,G,K,M,X,B,F',R,Y,q,O₀,z,lad,tw,zw,zz,tr,h₀⟩ :=
    fixedDiagramExists H hw ad ha cnt
  obtain ⟨O,I,N,z₀,i₁,i₂,i₃,basic,plan,read⟩ := actualRawBasic H hw ad cnt h₀.raw
  let h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O := { h₀ with basis := basic }
  obtain ⟨b,p,S,bij,bp,pres,geom,att⟩ :=
    h.allHeightGeometry H hw ad ha pa cnt lad tw zw zz tr
  obtain ⟨t,gt,tc,windows⟩ := h.observerWindows H hw ad
  refine ⟨L,C,E,Q,W,P,A,G,K,M,X,B,F',R,Y,q,O,z,I,N,z₀,i₁,i₂,i₃,t,b,p,S,
    lad,tw,zw,zz,tr,h,plan,read,h.infiniteUpper H hw ad ha cnt lad tw,
    h.infiniteLower H hw ad ha cnt lad tw zw zz tr,bij,bp,pres,geom,att,gt,tc,windows,
    h.pairCriterion H hw ha lad tw,?_⟩
  intro sim
  exact ⟨fun _ _ _ oθ leg =>
      commonDescent H geom pres sim oθ leg (rowSet tw.2.2.1 (.inr rfl)),
    h.boundsFromCanonization H hw ad ha pa cnt lad tw zw zz tr sim⟩


end IU4102.Native
