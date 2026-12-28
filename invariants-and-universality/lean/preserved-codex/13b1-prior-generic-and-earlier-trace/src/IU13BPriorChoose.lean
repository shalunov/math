import IU13BPriorGrant

namespace IU13B1.Prior
open IU13B1.Hulls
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
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


def Supplies (V : ZFCModel.{0}) (P L X Y R b : V.obj) :=
  ∃ D, V.Map b D Y ∧ ∀ i p, V.mem i X → V.mem p P →
    (∃ t, V.mem t Y ∧ Grants V L R i p t) →
      V.mem (V.ordered i p) D ∧ Grants V L R i p (V.app b (V.ordered i p))

theorem supply_table (V : ZFCModel.{0}) (P L X Y R : V.obj) :
    ∃ b, Supplies V P L X Y R b := by
  obtain ⟨K,k'⟩ := V.cartesian X P
  obtain ⟨D,u⟩ := V.cut K (push L (push R (V.env Y)))
    (fun s => ∃ i p t, s 0 = V.ordered i p ∧ V.mem t (s 3) ∧ Grants V (s 1) (s 2) i p t)
    (by unfold Grants; int16410)
  change ∀ z, V.mem z D ↔ V.mem z K ∧
    ∃ i p t, z = V.ordered i p ∧ V.mem t Y ∧ Grants V L R i p t at u
  obtain ⟨A,m⟩ := V.relate D Y (push L (V.env R))
    (fun s => ∃ i p, s 0 = V.ordered i p ∧ Grants V (s 2) (s 3) i p (s 1))
    (by unfold Grants; int16410)
  change V.Rel D Y A (fun z t => ∃ i p, z = V.ordered i p ∧ Grants V L R i p t) at m
  obtain ⟨b,s₀,l⟩ := select m (by
    intro z h
    obtain ⟨_,i,p,t,rfl,w,y⟩ := (u _).mp h
    exact ⟨_,w,_,_,rfl,y⟩)
  refine ⟨b,D,s₀,?_⟩
  rintro i p ii hp ⟨t,w,j⟩
  have c := (u _).mpr ⟨(product_entry k' _ _).mpr ⟨ii,hp⟩,_,_,_,rfl,w,j⟩
  obtain ⟨x,y,r,u'⟩ := l _ c
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) r
  exact ⟨c,u'⟩

theorem DecidesAt.received (M : Presentation Ω) (g : Generic Ω G)
    (a : DecidesAt V M.carrier M.edges Y R i D)
    (w : V.mem t Y) (u : Bank13B2.read V G R (V.ordered i t)) (l : p ∈ G) (j : V.mem p D) :
    ∃ v, V.mem v Y ∧ Grants V M.edges R i p v := by
  obtain ⟨r,g₀,e⟩ := u
  obtain ⟨q,_,y,z⟩ := g.directed _ l _ g₀
  exact ((a p).mp j).2.resolve_right fun h =>
    h _ ((M.edge _ _).mpr y) _ w ⟨_,_,rfl,(M.edge _ _).mpr z,e⟩

end IU13B1.Prior
