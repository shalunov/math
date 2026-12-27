import IU4102PairSystem
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]



/-- The entire pair system, prefix transport and orbit result on the
same fixed carrier as the previously checked interval bounds. This
leaves the simultaneous canonization premise of the final implication
open. No selector or chart-existence theorem is assumed here. -/
theorem allHeightPairSystems (H : ZF V) {w a : V} (hw : omega w) (ad : AD w)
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
      (∀ k, k ∈ a → ∀ p₀ p₁ l₀ l₁ : Prop, p₀ ∨ p₁ →
        PairSystem w a L W X O R B E k p₀ p₁ l₀ l₁) ∧
      (∀ U i, TreeAction w a L W U → i ∈ a → lim i →
        ∃ r, OpenParam w r ∧ inj r ∧ onto r (RealStream w) ∧
          (∀ x y, maps x w w → maps y w w → (val r x y ↔ CarriesPath w L W U i x y)) ∧
          ∀ p q x y k, val r p q → val r x y → k ∈ w →
            (SameWord p x k ↔ SameWord q y k)) ∧
      (∀ u D D' J J', u ∈ a → val B D J → val B D' J' →
        SimplePrefix E J u → SimplePrefix E J' u → meet R u D D' →
        ∃ U r, TreeAction w a L W U ∧ BorelPermutation w X O r ∧
          (∀ i k l d, i ∉ u → rel U i k l → FreeSlot a L W i k d → FreeSlot a L W i l d) ∧
          (∀ x y, val r x y ↔ x ∈ X ∧ MovedDiagram w a L W U x y) ∧
          ∀ x y, val r x y → meet R a x y ∧ (RawBelow D x u ↔ RawBelow D' y u)) ∧
      (∀ θ F₀, ord θ → MapList X R a θ F₀ →
        ∀ l r, RawChart w X l r → IndexWindows w a L W l r →
          OrbitWindow w a L W X F₀ t l r) ∧
      (PairRecoding w a X O R B E ↔ Simultaneous w X O R a) ∧
      (Simultaneous w X O R a →
        (∀ θ T N', ord θ → legal Q a θ T N' → ∃ j m, CutPullback Q a S θ N' j m) ∧
        (∃ L', ladder w a L') ∧
        ∀ L', ladder w a L' → (∃ C' E' Q', tower w a L' C' E' Q') ∧
          ∀ C' E' Q', tower w a L' C' E' Q' →
            ∀ θ T U, ord θ → rules T θ → sub U θ → bounds Q' a θ T U) := by
  obtain ⟨L,C,E,Q,W,P,A,G,K,M,X,B,F',R,Y,q,O,z,I,N,z₀,i₁,i₂,i₃,_,b,p,S,
      lad,tw,zw,zz,tr,data,plan,read,upper,lower,bij,bp,pres,geom,att,_,_,_,crit,down⟩ :=
    allHeightDiagram H hw ad ha pa cnt
  have obs : RawObservations w a X O I N z₀ i₁ i₂ i₃ := ⟨plan,data.basis,read⟩
  have trees : AddressTrees w a L W := ⟨hw,ha,lad,data.spaced,data.words⟩
  obtain ⟨t,gt,rt,win⟩ := data.treeWindows H hw ha lad tw ad
  exact ⟨L,C,E,Q,W,P,A,G,K,M,X,B,F',R,Y,q,O,z,I,N,z₀,i₁,i₂,i₃,t,b,p,S,
    lad,tw,zw,zz,tr,data,plan,read,upper,lower,bij,bp,pres,geom,att,gt,rt,
    fun _ ka => data.pairSystem H hw ha lad tw ad obs ka,
    fun _ _ per ia li => per.pathHomeomorphism H trees ia li,
    fun _ _ _ _ _ ua dj dj' s t' m => data.borelTails H hw ha lad tw ad obs zz tr ua dj dj' s t' m,
    win,crit,down⟩


end IU4102.Native
