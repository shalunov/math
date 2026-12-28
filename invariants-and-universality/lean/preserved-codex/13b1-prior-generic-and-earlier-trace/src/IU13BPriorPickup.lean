import IU13BPriorDispatch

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


variable {h : V.obj}

theorem Dispatcher.pick (c : Dispatcher M X R l b) (g : Generic Ω G)
    (m : Managed V A V.omega S l b u h) (hit : Reading.Hits V M.carrier M.edges A G)
    (tn : V.mem τ X) (ta : V.mem τ A)
    (v' : V.mem r M.carrier) (read' : Bank13B2.read V G R (V.ordered τ r)) :
    ∃ x, V.mem x M.carrier ∧ V.mem x A ∧ Bank13B2.read V G R (V.ordered τ x) := by
  obtain ⟨_,_,pair,ul,ub,_⟩ := m
  obtain ⟨p,pg,pa,pl⟩ := hit _ (ul _ _ ta (c.list.2 _ tn).2) ((c.dense _ tn).dense M)
  have k := (c.dense _ tn).received M g v' read' pg pl
  obtain ⟨D,y,w⟩ := c.witness
  obtain ⟨i,q,z,rfl,le,zr⟩ := w τ p tn ((M.valid _).mpr (g.valid _ pg)) k
  exact ⟨_,(y.2 _ i).1,ub _ _ (pair _ _ ta pa) (y.2 _ i).2,
    q,g.weaker _ pg _ ((M.edge _ _).mp le),zr⟩

def LiftedNames (M : Presentation Ω) (g : Generic Ω G) (X A : V.obj)
    (B : (extension M g).obj) :=
  ∀ z, (extension M g).mem z B ↔ ∃ τ, V.mem τ X ∧ V.mem τ A ∧ g.name τ = z

theorem lifted_names (M : Presentation Ω) (g : Generic Ω G) (X : V.obj) (c : Count V A) :
    ∃ B, Count (extension M g) B ∧ LiftedNames M g X A B := by
  obtain ⟨D,u⟩ := V.cut A (V.env X) (fun e => V.mem (e 0) (e 1)) (by int16410)
  change ∀ x, V.mem x D ↔ V.mem x A ∧ V.mem x X at u
  have k : Count V D := ZFCModel.trans (sub_bound (fun _ i => ((u _).mp i).1)) c
  let e := checkInclusion M g
  have mk : Count (extension M g) (e.j D) := by
    obtain ⟨j,r,b⟩ := k
    unfold Count
    rw [←e.natural]
    exact ⟨_,lift_map e r,lift_inj e r b⟩
  obtain ⟨v,r,m,t'⟩ := evaluation_map M g D
  change (extension M g).Map v (e.j D) r at m
  obtain ⟨Y,h⟩ := image_graph m
  obtain ⟨_,cy,b⟩ := h mk
  refine ⟨Y,cy,?_⟩
  intro z
  rw [b]
  constructor
  · rintro ⟨x,i,rfl⟩
    obtain ⟨τ,j,rfl⟩ := (e.members _ _).mp i
    exact ⟨τ,((u _).mp j).2,((u _).mp j).1,(t' _ j).symm⟩
  rintro ⟨τ,h,n,rfl⟩
  have j := (u _).mpr ⟨n,h⟩
  exact ⟨_,(e.mem _ _).mpr j,t' _ j⟩

end IU13B1.Prior
