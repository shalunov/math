import IU13BGapTail

namespace IU13B1.Gap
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

open IU13B1.Prior


variable (ordr : OrderOn V P L) (proj : RetractAt V P L i) (ct : Cut V P i Q)
    (pull : Lifts V P L A)

include proj ct pull in
theorem dense_pull (a : V.mem D A) (d : DenseOn V Q L D) :
    ∃ B, V.mem B A ∧ DenseOn V P L B ∧
      ∀ u, V.mem u B → V.mem u A → ∃ z, V.mem z A ∧ V.mem z D ∧ V.atPair L u z := by
  obtain ⟨B,b,k,m⟩ := pull _ a (fun _ n => ((ct _).mp (d.1 _ n)).1)
  refine ⟨B,b,⟨fun _ t => ((k _).mp t).1,?_⟩,?_⟩
  · intro x h
    obtain ⟨q,e⟩ := prefix_exists V x i
    obtain ⟨z,t,u⟩ := d.2 q ((ct _).mpr ⟨(proj _ _ h e).1,prefix_early e⟩)
    obtain ⟨y,r,p,v⟩ := projects proj ct h e (d.1 _ t) u
    exact ⟨_,(k _).mpr ⟨r,z,t,v⟩,p⟩
  intro u h i
  obtain ⟨z,a',b',d'⟩ := m _ h i
  exact ⟨z,b',a',d'⟩

include proj ct pull ordr in
theorem prefix_master (h : Reading.Master V P L A p) (r : Bank13B2.Prefix V p i q) :
    Reading.Master V Q L A q := by
  refine ⟨(ct _).mpr ⟨(proj _ _ h.1 r).1,prefix_early r⟩,?_⟩
  intro D a d z m u
  obtain ⟨B,b,k,t⟩ := dense_pull proj ct pull a d
  obtain ⟨y,v,yp,yz⟩ := projects proj ct h.1 r m u
  obtain ⟨x,xa,xb,j,jp,jy,jx⟩ := h.2 _ b k _ v yp
  obtain ⟨e,ea,ed,xe⟩ := t _ xb xa
  obtain ⟨s,f⟩ := prefix_exists V j i
  obtain ⟨sp,_,all,_⟩ := proj _ _ jp f
  obtain ⟨ep,ei⟩ := (ct _).mp (d.1 _ ed)
  obtain ⟨zp,zi⟩ := (ct _).mp m
  exact ⟨_,ea,ed,s,(ct _).mpr ⟨sp,prefix_early f⟩,
    all _ zp zi (ordr.transitive _ _ _ jp v zp jy yz),
    all _ ep ei (ordr.transitive _ _ _ jp (k.1 _ xb) ep jx xe)⟩

end IU13B1.Gap
