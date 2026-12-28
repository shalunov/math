import IU13BHullSupply

namespace IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short

open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}

open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}

variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}


theorem Packed.sparse (k : Packed V W j f p q) (s : Spine V A a d W t j)
    (h : Packet V A d p) : graphCS V q ∧ early V q t := by
  have old (x v) (l : V.atPair q x v) :
      ∃ i w, V.mem i W ∧ V.atPair p i w ∧ x = V.app j i ∧ v = V.app f w := by
    obtain ⟨i,w,n,m,e⟩ := k.1 _ l
    exact ⟨i,w,n,m,ordered_inj (M := V) e⟩
  have u : early V q t := by
    rintro x ⟨v,l⟩
    obtain ⟨i,_,n,_,rfl,_⟩ := old _ _ l
    exact (s.onto.1.2 _ n).1
  have o := V.laws.omegaTwo_spec
  refine ⟨⟨?_,?_,t,o.1.1.1 _ (o.1.1.1 _ o.2.1 _ s.short),below_one s.short,u⟩,u⟩
  · intro z v
    obtain ⟨_,_,_,_,e⟩ := k.1 _ v
    exact ⟨_,_,e⟩
  intro x v w l r
  obtain ⟨i,b₀,n,m,rfl,rfl⟩ := old _ _ l
  obtain ⟨z,g,c,e,y,rfl⟩ := old _ _ r
  obtain rfl := s.inj _ _ n c y
  exact congrArg (V.app f) (h.single _ _ _ m e)

variable (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (k : Cut V P d J) {B' : (s₀.world g).obj}
    (u : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) B')

theorem quotient (i : V.mem a d) (d₀ : V.mem d V.omegaTwo)
    {p : (s₀.world g).obj} (m : (s₀.world g).mem p B')
    (τ : (s₀.world g).obj) (l : List Formula) (params : List (s₀.world g).obj) :
    let e := checkInclusion s₀.site (s₀.before g)
    let K := s₀.world g
    let B := Cross.graph (tail_order e (cut_order s₀.it.orderOn k) u)
    ∃ H A U f b π s r v X Y Z₀ W t j,
      Source B (e.j a) (e.j d) p τ H A U f b π s r v X Y Z₀ W t j l ∧
      (∀ x ∈ params, K.mem x A) ∧ (∀ q, K.mem q B' → K.mem q A → Packet K A (e.j d) q) ∧
      ∃ q, Packed K W j f p q ∧ graphCS K q ∧ early K q t ∧
        (∀ z, K.mem z A → (K.atPair q K.empty (K.app f z) ↔ K.atPair p (e.j a) z)) ∧
        ∀ x, K.mem x W → ∃ r y, Bank13B2.Prefix K p x r ∧ Bank13B2.Prefix K q (K.app j x) y ∧
          K.mem r A ∧ Packed K W j f r y := by
  intro e K B
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,w,y⟩ := source B ((e.mem _ _).mpr i)
    (ordinal_up e (ord_mem V.laws.omegaTwo_spec.1.1 d₀)) p τ l params
  have z := entries s₀.it k u w.main.collapse.hull
  have b := z p m w.cond
  obtain ⟨q,c,e₀,r⟩ := w.restrictions b
  obtain ⟨f₀,p₀⟩ := c.sparse w.spine b
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,w,y,z,q,c,f₀,p₀,e₀,r⟩

end IU13B1.Hulls
